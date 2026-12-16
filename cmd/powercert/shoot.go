package main

import (
	"fmt"
	"math/big"
)

// One row here is one total degree in (1/U, log(U)/U), not a
// deformation order. All products at degree n use just i+j=n.
func addProduct(dst, a, b []big.Int, scale int64) {
	var x, z big.Int
	for len(b) > 0 && b[len(b)-1].Sign() == 0 {
		b = b[:len(b)-1]
	}
	if len(b) == 0 {
		return
	}
	for i := range a {
		if a[i].Sign() == 0 {
			continue
		}
		x.Mul(&a[i], big.NewInt(scale))
		for j := range b {
			if b[j].Sign() != 0 {
				dst[i+j].Add(&dst[i+j], z.Mul(&x, &b[j]))
			}
		}
	}
}

func divide(row []big.Int, d *big.Int) {
	for i := range row {
		row[i].Quo(&row[i], d)
	}
}

// Solve q b' = alpha q' b in the degree variable, now with a
// non-unit leading coefficient set by the trial escape velocities.
func powerRow(q, b poly, n, twiceAlpha int) {
	for i := 1; i <= n; i++ {
		addProduct(b[n], q[i], b[n-i], int64((2+twiceAlpha)*i-2*n))
	}
	divide(b[n], new(big.Int).Mul(big.NewInt(int64(2*n)), &q[0][0]))
}

type vector [4]big.Int
type matrix [4]vector

// Trial parameters: the two coefficients of U and the two constants
// in physical position. The log coefficients are forced, not fitted.
func trial(n int, unit *big.Int, p *vector) (poly, poly, poly) {
	x, y, xx, rr := zero(n), zero(n), zero(n), zero(n)
	a, b := zero(n), zero(n)
	x[0][0].Set(&p[0])
	y[0][0].Set(&p[1])
	square := new(big.Int).Mul(unit, unit)
	for j := 0; j <= n; j++ {
		for i := 0; i <= j/2; i++ {
			w := int64(2)
			if 2*i == j {
				w = 1
			}
			addProduct(xx[j], x[i], x[j-i], w)
			addProduct(rr[j], y[i], y[j-i], w)
		}
		for k := range xx[j] {
			rr[j][k].Add(&rr[j][k], &xx[j][k])
		}
		divide(xx[j], unit)
		divide(rr[j], unit)
		if j == n {
			break
		}
		if j == 0 {
			a[0][0].Quo(square, &xx[0][0])
			r := new(big.Int).Sqrt(new(big.Int).Mul(&rr[0][0], unit))
			b[0][0].Mul(square, unit)
			b[0][0].Quo(&b[0][0], r.Mul(r, &rr[0][0]))
		} else {
			powerRow(xx, a, j, -2)
			powerRow(rr, b, j, -3)
		}
		f, g := make([]big.Int, j+1), make([]big.Int, j+1)
		for i := 0; i <= j; i++ {
			addProduct(f, x[i], b[j-i], -1)
			addProduct(g, y[i], b[j-i], -3)
		}
		divide(f, unit)
		divide(g, unit)
		var z big.Int
		for k := range f {
			f[k].Sub(&f[k], z.Quo(&a[j][k], big.NewInt(4)))
		}
		integrate(x[j+1], f)
		integrate(y[j+1], g)
		if j == 0 {
			x[1][0].Set(&p[2])
			y[1][0].Set(&p[3])
		}
	}
	return x, y, rr
}

// Average partial tables with cutoff 1+Binomial(n-1,3/4).
// Weight on row j is Pr(cutoff >= j), denominator 4^(n-1).
func average(n int, tables ...poly) {
	var sum, term big.Int
	den := new(big.Int).Lsh(big.NewInt(1), uint(2*(n-1)))
	three := big.NewInt(3)
	pow := new(big.Int).Exp(three, big.NewInt(int64(n-1)), nil)
	for j := n; j >= 2; j-- {
		term.Binomial(int64(n-1), int64(j-1))
		sum.Add(&sum, term.Mul(&term, pow))
		pow.Quo(pow, three)
		for _, p := range tables {
			for k := range p[j] {
				x := &p[j][k]
				x.Quo(x.Mul(x, &sum), den)
			}
		}
	}
}

// At U=1, q = sum c[j,0] and q'/5 = sum ((1-j)c[j,0]+c[j,1]).
// Subtract the velocity error from the position error so that the
// free-motion Jacobian in these four coordinates is the identity.
func mismatch(x, y poly, unit *big.Int) *vector {
	r := new(vector)
	for i, p := range []poly{x, y} {
		var z big.Int
		v, q := &r[i], &r[i+2]
		v.Quo(unit, big.NewInt(5))
		v.Mul(v, big.NewInt(int64(-3-4*i)))
		q.Neg(unit)
		for j, row := range p {
			q.Add(q, &row[0])
			v.Add(v, z.Mul(&row[0], big.NewInt(int64(1-j))))
			if j > 0 {
				v.Add(v, &row[1])
			}
		}
		q.Sub(q, v)
	}
	return r
}

func dot(a, b *vector) *big.Int {
	var z, s big.Int
	for i := range a {
		s.Add(&s, z.Mul(&a[i], &b[i]))
	}
	return &s
}

// Inverse Broyden update, H += (dx-H df) (dxᵀ H) / (dxᵀ H df).
// H, dx and df each carry one fixed-point scale.
func (h *matrix) update(dx, df *vector, unit *big.Int) error {
	var v vector
	var z big.Int
	for i := range h {
		for j := range h[i] {
			v[j].Add(&v[j], z.Mul(&dx[i], &h[i][j]))
		}
	}
	d := dot(&v, df)
	if d.Sign() == 0 {
		return fmt.Errorf("singular shooting update")
	}
	for i := range h {
		c := new(big.Int).Mul(&dx[i], unit)
		c.Sub(c, dot(&h[i], df))
		for j := range h[i] {
			h[i][j].Add(&h[i][j], z.Quo(z.Mul(c, &v[j]), d))
		}
	}
	return nil
}

// Start from straight lines. Use cheaper low degrees while far from
// the root; retain the inverse approximation but restart secant pairs
// when the finite system changes. Only the final trial needs 1/leg.
func fit(n, work int, unit *big.Int, smooth bool) (poly, poly, poly, error) {
	var p vector
	var h matrix
	for i, c := range []int64{3, 7, 2, -2} {
		p[i].Mul(unit, big.NewInt(c))
		p[i].Quo(&p[i], big.NewInt(5))
		h[i][i].Set(unit)
	}
	for m := min(12, n); ; m = min(2*m, n) {
		var prev *vector
		var dx vector
		for it := 0; ; it++ {
			if it == 32 || p[0].Cmp(new(big.Int).Rsh(unit, 2)) < 0 || p[1].Cmp(unit) < 0 {
				return nil, nil, nil, fmt.Errorf("shooting failed at degree %d", m)
			}
			x, y, rr := trial(m, unit, &p)
			if smooth {
				average(m, x, y)
			}
			f := mismatch(x, y, unit)
			bits := unit.BitLen()
			for i := range f {
				bits = min(bits, unit.BitLen()-f[i].BitLen())
			}
			if bits >= min(work, m+8) {
				if m < n {
					break
				}
				inv := zero(n)
				r := new(big.Int).Sqrt(new(big.Int).Mul(&rr[0][0], unit))
				inv[0][0].Mul(unit, unit)
				inv[0][0].Quo(&inv[0][0], r)
				for j := 1; j <= n; j++ {
					powerRow(rr, inv, j, -1)
				}
				if smooth {
					average(n, inv)
				}
				return x, y, inv, nil
			}
			if prev != nil {
				var df vector
				for i := range f {
					df[i].Sub(&f[i], &prev[i])
				}
				if err := h.update(&dx, &df, unit); err != nil {
					return nil, nil, nil, err
				}
			}
			prev = f
			for i := range p {
				dx[i].Quo(dot(&h[i], f), unit)
				dx[i].Neg(&dx[i])
				p[i].Add(&p[i], &dx[i])
			}
		}
	}
}
