// Command flight proposes integer polynomial cells for a unit-mass escape.
// The Lean checker verifies the residuals, chain, jump and displayed interval.
package main

import (
	"bufio"
	"flag"
	"fmt"
	"io"
	"math/big"
	"os"
	"time"
)

type z = big.Int
type poly []*z

func num(n int64) *z  { return big.NewInt(n) }
func pow(n uint) *z   { return new(z).Lsh(num(1), n) }
func mul(a, b *z) *z  { return new(z).Mul(a, b) }
func add(a, b *z) *z  { return new(z).Add(a, b) }
func sub(a, b *z) *z  { return new(z).Sub(a, b) }
func quo(a, b *z) *z  { return new(z).Quo(a, b) }
func neg(a *z) *z     { return new(z).Neg(a) }
func ceil(a, b *z) *z { return new(z).Neg(new(z).Div(neg(a), b)) }
func abs(a *z) *z     { return new(z).Abs(a) }

func largest(a, b *z) *z {
	if a.Cmp(b) > 0 {
		return a
	}
	return b
}

func coeff(a, b poly, n int) *z {
	var t, sum z
	for i := max(0, n+1-len(b)); i <= min(n, len(a)-1); i++ {
		sum.Add(&sum, t.Mul(a[i], b[n-i]))
	}
	return &sum
}

func plus(a, b poly) poly {
	if len(b) > len(a) {
		a, b = b, a
	}
	out := append(poly(nil), a...)
	for i := range b {
		out[i] = add(a[i], b[i])
	}
	return out
}

func scale(a poly, v *z) poly {
	out := make(poly, len(a))
	for i := range a {
		out[i] = mul(a[i], v)
	}
	return out
}

func derivative(p poly) poly {
	d := make(poly, len(p)-1)
	for i := range d {
		d[i] = mul(p[i+1], num(int64(i+1)))
	}
	return d
}

func sum(p poly) *z {
	s := new(z)
	for _, a := range p {
		s.Add(s, a)
	}
	return s
}

func size(p poly) *z {
	var v, s z
	for _, a := range p {
		s.Add(&s, v.Abs(a))
	}
	return &s
}

type node struct{ x, y, u, v, pos, vel *z }
type cell struct {
	s, p, w, V, d *z
	x, y, b       poly
}

// X=x/S and Y=y/S on t=t0+S*h/16, 0<=h<=1. All proposed series
// coefficients have denominator Q. A=1/X² and B=1/sqrt(X²+Y²).
// Use AX²=1 and 2 D B' + D' B=0 with D=X²+Y². Truncation here is
// heuristic: the full integer residual below pays for every lost digit.
func propose(n node, s, Q *z, bits uint) cell {
	x, y := poly{quo(n.x, s), n.u}, poly{quo(n.y, s), n.v}
	var xx, dd, a, b, bb, bbb poly
	q2 := mul(Q, Q)
	quiet := 0
	for i := 0; ; i++ {
		xx = append(xx, coeff(x, x, i))
		dd = append(dd, add(xx[i], coeff(y, y, i)))
		if i == 0 {
			a = append(a, quo(mul(q2, Q), xx[0]))
			b = append(b, new(z).Sqrt(quo(mul(q2, q2), dd[0])))
		} else {
			a = append(a, quo(neg(coeff(xx[1:], a, i-1)), xx[0]))
			var acc, term, weight z
			for j := 1; j <= i; j++ {
				term.Mul(dd[j], b[i-j])
				acc.Add(&acc, term.Mul(&term, weight.SetInt64(int64(2*i-j))))
			}
			b = append(b, quo(neg(&acc), mul(num(int64(2*i)), dd[0])))
		}
		bb = append(bb, quo(coeff(b, b, i), Q))
		bbb = append(bbb, quo(coeff(bb, b, i), Q))
		den := mul(s, num(int64(256*(i+1)*(i+2))))
		fx := add(quo(a[i], num(4)), quo(coeff(x, bbb, i), Q))
		fy := quo(mul(num(3), coeff(y, bbb, i)), Q)
		x = append(x, quo(neg(fx), den))
		y = append(y, quo(neg(fy), den))
		if x[i+2].Sign() == 0 && y[i+2].Sign() == 0 && a[i].Sign() == 0 && b[i].Sign() == 0 {
			quiet++
		} else {
			quiet = 0
		}
		if quiet == 4 || i >= int(bits)+8 {
			break
		}
	}
	return cell{s: s, x: x, y: y, b: b}
}

// The three cleared residuals have denominators Q^4, Q^6, Q^4.
func (c cell) defect(Q *z) (*z, uint64) {
	var products uint64
	product := func(a, b poly) poly {
		products += uint64(len(a)) * uint64(len(b))
		out := make(poly, len(a)+len(b)-1)
		for i := range out {
			out[i] = coeff(a, b, i)
		}
		return out
	}
	q2 := mul(Q, Q)
	q3, q4 := mul(q2, Q), mul(q2, q2)
	xx, yy := product(c.x, c.x), product(c.y, c.y)
	bb := product(c.b, c.b)
	bbb := product(bb, c.b)
	r := product(bb, plus(xx, yy))
	r[0] = sub(r[0], q4)
	second := func(p poly) poly {
		return scale(derivative(derivative(p)), mul(num(256), mul(c.s, q3)))
	}
	f := scale(product(xx, plus(second(c.x), product(c.x, bbb))), num(4))
	f[0] = add(f[0], mul(q3, q3))
	g := plus(second(c.y), scale(product(c.y, bbb), num(3)))
	return largest(ceil(largest(size(r), size(g)), q3), ceil(size(f), mul(q4, Q))), products
}

func (c *cell) advance(n node, Q *z) (node, uint64) {
	gap := largest(abs(sub(n.x, mul(c.s, c.x[0]))), abs(sub(n.y, mul(c.s, c.y[0]))))
	c.p = ceil(add(n.pos, gap), c.s)
	c.w = add(n.vel, largest(abs(sub(n.u, c.x[1])), abs(sub(n.v, c.y[1]))))
	var products uint64
	c.d, products = c.defect(Q)
	m := mul(num(256), c.s)
	c.V = ceil(add(mul(m, c.w), add(mul(num(32), c.p), mul(num(512), c.d))), sub(m, num(32)))
	return node{mul(c.s, sum(c.x)), mul(c.s, sum(c.y)), sum(derivative(c.x)),
		sum(derivative(c.y)), mul(c.s, add(c.p, c.V)), c.V}, products
}

func (c cell) write(w io.Writer) {
	fmt.Fprintln(w, c.s, c.p, c.w, c.V, c.d)
	for _, p := range []poly{c.x, c.y, c.b} {
		for i, v := range p {
			if i != 0 {
				fmt.Fprint(w, " ")
			}
			fmt.Fprint(w, v)
		}
		fmt.Fprintln(w)
	}
}

type result struct {
	lo, hi, Q *z
	cells     []cell
	samples   []node
	degree    int
	products  uint64
}

// The direct run uses k=0. A jump reuses one prefix for all three inputs.
func solve(j, k, bits uint) result {
	return generate(j, k, bits, 0)
}

func generate(j, k, bits, sweeps uint) result {
	var out result
	Q := pow(bits)
	out.Q = Q
	m := quo(Q, num(16))
	n := node{Q, Q, mul(num(3), m), mul(num(7), m), num(0), num(0)}
	var batch []cell
	if sweeps != 0 {
		batch = simultaneous(n, Q, bits, int(16*(j+2*k)), sweeps)
	}
	for e := uint(0); e < j+2*k; e++ {
		s := pow(e)
		for range 16 {
			var c cell
			if batch == nil {
				c = propose(n, s, Q, bits)
			} else {
				c = batch[len(out.cells)]
			}
			var products uint64
			n, products = c.advance(n, Q)
			out.products += products
			out.cells = append(out.cells, c)
			out.degree = max(out.degree, len(c.x)-1)
		}
		if e+1 == j || e+1 == j+k || e+1 == j+2*k {
			out.samples = append(out.samples, n)
		}
	}
	center, radius := mul(num(2), n.x), mul(num(2), n.pos)
	if k > 0 {
		x, y := out.samples[0], out.samples[1]
		r := pow(k)
		center = mul(num(2), add(mul(r, x.x), sub(mul(add(r, num(2)), n.x),
			mul(add(mul(num(2), r), num(1)), y.x))))
		err := mul(num(2), largest(x.pos, largest(y.pos, n.pos)))
		tail := mul(add(mul(num(4), r), num(4)), num(96*int64(j+2)))
		radius = add(ceil(mul(tail, Q), pow(j)), mul(add(mul(num(4), r), num(3)), err))
	}
	out.lo, out.hi = sub(center, radius), add(center, radius)
	return out
}

func (out result) write(w io.Writer, j, k, p, work uint) error {
	buf := bufio.NewWriter(w)
	fmt.Fprintln(buf, j, k, p, work, out.lo, out.hi)
	for _, c := range out.cells {
		c.write(buf)
	}
	return buf.Flush()
}

func run() error {
	j := flag.Uint("first", 20, "first observation at 2^first - 1 (positive exponent)")
	k := flag.Uint("stride", 0, "jump ratio 2^stride, or 0 to evaluate first directly")
	p := flag.Uint("bits", 0, "requested fractional bits of interval width")
	work := flag.Uint("work", 96, "fixed-point fractional bits (at least 4)")
	file := flag.String("cert", "", "write a certificate for CheckFlight.lean")
	sweeps := flag.Uint("sweeps", 0, "global Parareal fine passes (0: sequential baseline)")
	flag.Parse()
	if flag.NArg() != 0 || *j == 0 || *j > 10000 || *k > 10000 || *work < 4 || *work > 10000 || *p > 10000 || *sweeps > 10000 {
		return fmt.Errorf("expected 1 ≤ first, 4 ≤ work and all inputs ≤ 10000")
	}
	start := time.Now()
	out := generate(*j, *k, *work, *sweeps)
	elapsed := time.Since(start)
	width := sub(out.hi, out.lo)
	fmt.Printf("target=2^%d-1 cells=%d max_degree=%d work=%d defect_products=%d solve=%v\n",
		*j+3*(*k), len(out.cells), out.degree, *work, out.products, elapsed)
	if *sweeps != 0 {
		fmt.Printf("sweeps=%d proposals=%d\n", *sweeps, uint(len(out.cells))*(*sweeps))
	}
	for i, n := range out.samples {
		fmt.Printf("sample=2^%d-1 center=%s/%s radius=%s/%s\n",
			*j+uint(i)*(*k), mul(num(2), n.x), out.Q, mul(num(2), n.pos), out.Q)
	}
	if mul(width, pow(*p)).Cmp(out.Q) > 0 {
		return fmt.Errorf("width %s/%s exceeds 2^(-%d)", width, out.Q, *p)
	}
	fmt.Printf("candidate=[%s/%s, %s/%s] width=%s/%s\n", out.lo, out.Q, out.hi, out.Q, width, out.Q)
	if *file == "" {
		return nil
	}
	f, err := os.Create(*file)
	if err != nil {
		return err
	}
	if err := out.write(f, *j, *k, *p, *work); err != nil {
		f.Close()
		return err
	}
	return f.Close()
}

func main() {
	if err := run(); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
