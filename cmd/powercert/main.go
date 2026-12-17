// Command powercert proposes rounded curves. Independent Lean checks
// certify the requested distance or state.
package main

import (
	"bufio"
	"flag"
	"fmt"
	"io"
	"math/big"
	"os"
)

// Triangular coefficients indexed by total row j and log degree k.
type poly [][]big.Int
type series []poly

func zero(n int) poly {
	p := make(poly, n+1)
	for i := range p {
		p[i] = make([]big.Int, i+1)
	}
	return p
}

func (p poly) add(q poly) {
	for j := range q {
		for k := range q[j] {
			p[j][k].Add(&p[j][k], &q[j][k])
		}
	}
}

func (p poly) product(q, r poly, scale int64) {
	var a, z big.Int
	c := big.NewInt(scale)
	for i := range q {
		for k := range q[i] {
			if q[i][k].Sign() == 0 {
				continue
			}
			a.Mul(&q[i][k], c)
			for j := range r {
				dst := p[i+j][k:]
				for l := range r[j] {
					if r[j][l].Sign() != 0 {
						dst[l].Add(&dst[l], z.Mul(&a, &r[j][l]))
					}
				}
			}
		}
	}
}

func (p poly) div(d *big.Int) poly {
	for j := range p {
		for k := range p[j] {
			p[j][k].Quo(&p[j][k], d)
		}
	}
	return p
}

// q b' = alpha q' b, with a nonzero constant q0. Accumulate before dividing.
func power(q, b series, n, twiceAlpha int) poly {
	p := zero(n)
	for i := 1; i <= n; i++ {
		p.product(q[i], b[n-i], int64((2+twiceAlpha)*i-2*n))
	}
	return p.div(new(big.Int).Mul(big.NewInt(int64(2*n)), &q[0][0][0]))
}

// Integrate force row i twice into normalized position row i+1.
// Return the velocity row at log U = 0 before the second integration.
func integrate(b, row []big.Int) *big.Int {
	i := len(row) - 1
	var v big.Int
	for k := i; k >= 0; k-- {
		b[k].Mul(&b[k+1], big.NewInt(int64(k+1)))
		b[k].Sub(&b[k], v.Quo(&row[k], big.NewInt(25)))
		b[k].Quo(&b[k], big.NewInt(int64(i+1)))
	}
	first := new(big.Int).Set(&b[0])
	if i == 0 {
		b[0], b[1] = b[1], b[0]
	} else {
		for k := i; k >= 0; k-- {
			v.Mul(&b[k+1], big.NewInt(int64(k+1)))
			b[k].Sub(&v, &b[k])
			b[k].Quo(&b[k], big.NewInt(int64(i)))
		}
	}
	return first
}

func solve(g poly, launch int, unit *big.Int) poly {
	return solveScaled(g, new(big.Int).Mul(unit, big.NewInt(int64(launch))))
}

func solveScaled(g poly, launch *big.Int) poly {
	q := zero(len(g))
	q[0][0].Quo(launch, big.NewInt(5))
	for i, row := range g {
		q[0][0].Sub(&q[0][0], integrate(q[i+1], row))
	}
	for j := range q {
		if j != 1 {
			q[1][0].Sub(&q[1][0], &q[j][0])
		}
	}
	return q
}

func expand(n int, unit *big.Int) (poly, poly, poly, poly) {
	makeSeries := func() series { return make(series, n+1) }
	x, y, xx, rr := makeSeries(), makeSeries(), makeSeries(), makeSeries()
	a, b, inv := makeSeries(), makeSeries(), makeSeries()
	X, Y, B := zero(n), zero(n), zero(n)
	x[0], y[0], a[0], b[0], inv[0] = zero(0), zero(0), zero(0), zero(0), zero(0)
	x[0][0][0].Set(unit)
	y[0][0][0].Set(unit)
	a[0][0][0].Set(unit)
	r := &inv[0][0][0]
	r.Sqrt(r.Rsh(r.Mul(unit, unit), 1))
	b[0][0][0].Rsh(r, 1)
	for k := 0; k <= n; k++ {
		X.add(x[k])
		Y.add(y[k])
		xx[k], rr[k] = zero(k), zero(k)
		for i := 0; i <= k/2; i++ {
			w := int64(2)
			if i*2 == k {
				w = 1
			}
			xx[k].product(x[i], x[k-i], w)
			rr[k].product(y[i], y[k-i], w)
		}
		rr[k].add(xx[k])
		xx[k].div(unit)
		rr[k].div(unit)
		if k > 0 {
			inv[k] = power(rr, inv, k, -1)
		}
		B.add(inv[k])
		if k == n {
			break
		}
		split := 2
		if k > 0 {
			a[k], b[k] = power(xx, a, k, -2), power(rr, b, k, -3)
			split = 0
		}
		f, g := zero(k), zero(k)
		for i := 0; i <= k; i++ {
			f.product(x[i], b[k-i], -1)
			g.product(y[i], b[k-i], -3)
		}
		f.div(unit)
		g.div(unit)
		var z big.Int
		for j := range f {
			for l := range f[j] {
				f[j][l].Sub(&f[j][l], z.Quo(&a[k][j][l], big.NewInt(4)))
			}
		}
		x[k+1], y[k+1] = solve(f, -split, unit), solve(g, split, unit)
	}
	return X, Y, B, x[n]
}

// For positions write 2q/U = a + b*l + (1+h)H(h,l);
// for the reciprocal write B=1/(2*leg(q/U)). Here h=2/U-1,
// l=2 log(U)/U. Carry a common additional denominator 2^degree
// until the entire binomial shift is accumulated.
func translate(p poly, pos bool) poly {
	q := zero(len(p) - 1)
	var c, v big.Int
	for j := range p {
		for k := range p[j] {
			d := j - k
			if pos {
				d--
			}
			for i := 0; i <= d; i++ {
				c.Binomial(int64(d), int64(i))
				v.Mul(&c, &p[j][k])
				q[i+k][k].Add(&q[i+k][k], v.Lsh(&v, uint(len(p)-1-j)))
			}
		}
	}
	return q
}

func table(out io.Writer, p poly, den *big.Int) {
	p.div(den)
	// Omitted trailing zeros also reduce exact verifier work.
	width := make([]int, len(p))
	height := 1
	for j := range p {
		for k := range p[j] {
			if p[j][k].Sign() != 0 {
				width[j-k] = k + 1
				height = max(height, j-k+1)
			}
		}
	}
	fmt.Fprintln(out, height)
	for i := range height {
		for k := 0; k < max(1, width[i]); k++ {
			if k > 0 {
				fmt.Fprint(out, " ")
			}
			fmt.Fprint(out, &p[i+k][k])
		}
		fmt.Fprintln(out)
	}
}

func generate(out io.Writer, n, work int, method string) (poly, poly, *big.Int, error) {
	unit := new(big.Int).Lsh(big.NewInt(5), uint(work))
	// The deformation solver retains its original guard budget. For
	// shooting the shift and binomial weights are accumulated exactly
	// before division, so use a smaller empirical working margin.
	extra := 16
	if method == "deform" {
		extra = n + 2
	}
	guard := new(big.Int).Lsh(big.NewInt(1), uint(extra))
	internal := new(big.Int).Mul(unit, guard)
	var x, y, b, last poly
	switch method {
	case "deform":
		x, y, b, last = expand(n, internal)
	case "shoot", "raw":
		var err error
		x, y, b, err = fit(n, work, internal, method == "shoot")
		if err != nil {
			return nil, nil, nil, err
		}
	default:
		return nil, nil, nil, fmt.Errorf("unknown method %q", method)
	}
	fmt.Fprintln(out, unit)
	guard.Lsh(guard, uint(n))
	for _, p := range []poly{x, y} {
		table(out, translate(p, true), new(big.Int).Rsh(guard, 1))
	}
	table(out, translate(b, false), new(big.Int).Lsh(guard, 1))
	return x, last, internal, nil
}

func main() {
	degree := flag.Int("degree", 48, "highest deformation order or shooting row (spatial default 12)")
	work := flag.Int("work", 96, "fractional bits before additional guard bits (spatial default 144)")
	method := flag.String("method", "deform", "deform, shoot (averaged), or raw (unaveraged shooting)")
	time := flag.String("time", "", "optional natural time for unverified estimates on stderr")
	spatial := flag.String("spatial", "", "rational spatial launch file (deform only)")
	chain := flag.String("chain", "", "propose sequential Taylor steps through natural T for -spatial")
	arc := flag.String("arc", "", "one physical-time polynomial through signed rational T for -spatial")
	steps := flag.Int("steps", 0, "sequential Newton.walk comparison for -arc (0 = direct)")
	accuracy := flag.Int("accuracy", 96, "spatial residual target, or full state width for -arc, in bits")
	flag.Parse()
	if *spatial != "" {
		set := map[string]bool{}
		flag.Visit(func(f *flag.Flag) { set[f.Name] = true })
		if !set["degree"] {
			*degree = 12
			if *chain != "" {
				*degree = (*accuracy + 18) / 3
			} else if *arc != "" {
				*degree = 96
			}
		}
		if !set["work"] {
			*work = 144
			if *arc != "" {
				*work = 320
			}
		}
	}
	if *steps < 0 || *steps > 4096 || (*steps != 0 && *arc == "") {
		fmt.Fprintln(os.Stderr, "-steps requires -arc and a count in 0..4096")
		os.Exit(2)
	}
	if *arc != "" && (*spatial == "" || *time != "" || *chain != "") {
		fmt.Fprintln(os.Stderr, "-arc requires -spatial and excludes -time and -chain")
		os.Exit(2)
	}
	if *chain != "" && (*spatial == "" || *time != "") {
		fmt.Fprintln(os.Stderr, "-chain requires -spatial and no -time")
		os.Exit(2)
	}
	if flag.NArg() != 0 || *degree < 1 || *degree > 160 || *work < 1 || *work > 4096 {
		fmt.Fprintln(os.Stderr, "require degree 1..160 and work 1..4096")
		os.Exit(2)
	}
	t, ok := new(big.Int).SetString(*time, 10)
	if *time != "" && (!ok || t.Sign() < 0) {
		fmt.Fprintln(os.Stderr, "require a nonnegative integer time")
		os.Exit(2)
	}
	out := bufio.NewWriter(os.Stdout)
	if *spatial != "" {
		if *method != "deform" || *accuracy < 1 || *accuracy > 4096 {
			fmt.Fprintln(os.Stderr, "spatial requires deform and accuracy 1..4096")
			os.Exit(2)
		}
		if *time == "" {
			t = nil
		}
		var err error
		if *arc != "" {
			err = generateArc(*spatial, out, *degree, *work, *accuracy, *arc, *steps)
		} else if *chain != "" {
			err = generateChain(*spatial, out, *degree, *work, *accuracy, *chain)
		} else {
			err = generateSpatial(*spatial, out, os.Stderr, *degree, *work, *accuracy, t)
		}
		if err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(1)
		}
		if err := out.Flush(); err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(1)
		}
		return
	}
	x, last, unit, err := generate(out, *degree, *work, *method)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	if err := out.Flush(); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	if *time != "" {
		report(os.Stderr, x, last, unit, t)
	}
}
