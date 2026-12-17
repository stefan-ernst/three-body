package main

import (
	"fmt"
	"io"
	"math/big"
)

// Local, ordinary Taylor coefficients in a step coordinate z∈[0,1].
// All truncation and fixed-point errors are charged by checkChain.
type row []big.Int
type grid [3][3]row
type localPair struct {
	i, j int
	e    [3]row
	s, w row
}

func convolution(x, y row, n int) *big.Int {
	var p, s big.Int
	for j := 0; j <= n; j++ {
		s.Add(&s, p.Mul(&x[j], &y[n-j]))
	}
	return &s
}

func (b *localPair) update(y grid, n int, Q *big.Int) error {
	for k := range b.e {
		b.e[k][n].Sub(&y[b.j][k][n], &y[b.i][k][n])
		b.s[n].Add(&b.s[n], convolution(b.e[k], b.e[k], n))
	}
	b.s[n].Quo(&b.s[n], Q)
	if n == 0 {
		if b.s[0].Sign() <= 0 {
			return fmt.Errorf("unresolved separation")
		}
		w := &b.w[0]
		w.Exp(Q, big.NewInt(5), nil)
		w.Sqrt(w.Quo(w, new(big.Int).Exp(&b.s[0], big.NewInt(3), nil)))
		return nil
	}
	var v, c big.Int
	for i := 1; i <= n; i++ {
		v.Mul(&b.s[i], &b.w[n-i])
		b.w[n].Sub(&b.w[n], v.Mul(&v, c.SetInt64(int64(2*n+i))))
	}
	b.w[n].Quo(&b.w[n], v.Mul(&b.s[0], big.NewInt(int64(2*n))))
	return nil
}

func (r row) emit(out io.Writer) {
	for i := range r {
		if i != 0 {
			fmt.Fprint(out, " ")
		}
		fmt.Fprint(out, &r[i])
	}
	fmt.Fprintln(out)
}

func localPairs(degree int) []localPair {
	pairs := []localPair{{i: 0, j: 1}, {i: 0, j: 2}, {i: 1, j: 2}}
	for l := range pairs {
		p := &pairs[l]
		for k := range p.e {
			p.e[k] = make(row, degree)
		}
		p.s, p.w = make(row, degree), make(row, degree)
	}
	return pairs
}

// n-th coefficient, scaled by Q² times the common mass denominator.
func localForce(a *launch, y grid, pairs []localPair, Q *big.Int, n int) ([3][3]big.Int, error) {
	var f [3][3]big.Int
	var tmp big.Int
	for l := range pairs {
		p := &pairs[l]
		if err := p.update(y, n, Q); err != nil {
			return f, err
		}
		for k := range p.e {
			r := convolution(p.e[k], p.w, n)
			f[p.i][k].Add(&f[p.i][k], tmp.Mul(r, &a.m[p.j]))
			f[p.j][k].Sub(&f[p.j][k], tmp.Mul(r, &a.m[p.i]))
		}
	}
	return f, nil
}

// B=40+5*tick, C=5*span. Integrate
// (B+Cz)Y'=span*(V-5Y), (B+Cz)^2 V'=40*span*F(Y).
func localStep(a *launch, y, v grid, Q, B, span *big.Int, degree int, out io.Writer) error {
	pairs := localPairs(degree)
	C := new(big.Int).Mul(big.NewInt(5), span)
	bb := new(big.Int).Mul(B, B)
	bc := new(big.Int).Lsh(new(big.Int).Mul(B, C), 1)
	cc := new(big.Int).Mul(C, C)
	den := new(big.Int).Mul(Q, &a.den)
	num := new(big.Int).Mul(span, big.NewInt(40))
	for n := 0; n < degree; n++ {
		f, err := localForce(a, y, pairs, Q, n)
		if err != nil {
			return err
		}
		var tmp big.Int
		h := big.NewInt(int64(n + 1))
		dy := new(big.Int).Mul(h, B)
		dv := new(big.Int).Mul(h, bb)
		s := new(big.Int).Mul(h, C)
		l := new(big.Int).Mul(big.NewInt(int64(n)), bc)
		m := new(big.Int).Mul(big.NewInt(int64(n-1)), cc)
		for i := range y {
			for k := range y[i] {
				x, u := y[i][k], v[i][k]
				r := &x[n+1]
				r.Mul(span, &u[n])
				r.Quo(r.Sub(r, tmp.Mul(s, &x[n])), dy)
				r = &u[n+1]
				r.Quo(r.Mul(num, &f[i][k]), den)
				r.Sub(r, tmp.Mul(l, &u[n]))
				if n > 1 {
					r.Sub(r, tmp.Mul(m, &u[n-1]))
				}
				r.Quo(r, dv)
			}
		}
	}
	fmt.Fprintln(out, span)
	for _, grid := range []grid{y, v} {
		for i := range grid {
			for _, r := range grid[i] {
				r.emit(out)
				// Exact continuity on the lattice, including the velocity.
				for j := 1; j < len(r); j++ {
					r[0].Add(&r[0], &r[j])
				}
			}
		}
	}
	for _, p := range pairs {
		p.w.emit(out)
	}
	return nil
}

func generateChain(path string, out io.Writer, degree, work, accuracy int, time string) error {
	t, ok := new(big.Int).SetString(time, 10)
	if !ok || t.Sign() < 0 {
		return fmt.Errorf("expected natural horizon")
	}
	a, err := readLaunch(path)
	if err != nil {
		return err
	}
	g := new(big.Int).Lsh(big.NewInt(1), uint(work))
	Q := new(big.Int).Mul(&a.den, g)
	fmt.Fprintln(out, g, new(big.Int).Lsh(big.NewInt(1), uint(accuracy)))
	var y, v grid
	for i := range y {
		for k := range y[i] {
			y[i][k], v[i][k] = make(row, degree+1), make(row, degree+1)
			y[i][k][0].Mul(g, &a.p[i][k])
			v[i][k][0].Mul(g, &a.v[i][k])
		}
	}
	// Clip at every power of two, even in a cold query. All horizons
	// share the same mesh prefix; 5*span/B never exceeds 1/8.
	forty := big.NewInt(40)
	stop := new(big.Int).Mul(t, forty)
	next := new(big.Int).Set(forty)
	var tick, B, span, remaining big.Int
	for tick.Cmp(stop) < 0 {
		if next.Cmp(stop) > 0 {
			next.Set(stop)
		}
		B.Add(B.Mul(&tick, big.NewInt(5)), forty)
		span.Quo(&B, forty)
		if remaining.Sub(next, &tick).Cmp(&span) < 0 {
			span.Set(&remaining)
		}
		if err := localStep(a, y, v, Q, &B, &span, degree, out); err != nil {
			return err
		}
		tick.Add(&tick, &span)
		if tick.Cmp(next) == 0 {
			next.Lsh(next, 1)
		}
	}
	return nil
}
