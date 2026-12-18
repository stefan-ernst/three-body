package main

import "math/big"

const (
	degree     = 256
	bits       = 224
	iterations = 80
)

func power(n uint) *big.Int { return new(big.Int).Lsh(big.NewInt(1), n) }

var unit = power(bits)
var pairs = [3][2]int{{0, 1}, {1, 2}, {0, 2}}

type line []big.Int
type arc [21]line // x, v, reciprocal lengths in order 01,12,02
type launch struct {
	m     [3]big.Int
	state [18]big.Int
}

// Cosines of j*pi/N in units of 1/S, by half angles followed by
// the Chebyshev recurrence. Only the untrusted proposal needs these.
func cosines() line {
	c := make(line, 2*degree)
	c[0].Set(unit)
	for n := 4; n <= degree; n *= 2 {
		c[1].Add(&c[1], unit).Lsh(&c[1], bits-1).Sqrt(&c[1])
	}
	for j := 2; j < degree/2; j++ {
		c[j].Mul(&c[1], &c[j-1]).Rsh(&c[j], bits-1).Sub(&c[j], &c[j-2])
	}
	for j := 0; j < degree/2; j++ {
		c[degree-j].Neg(&c[j])
	}
	for j := 1; j < degree; j++ {
		c[2*degree-j].Set(&c[j])
	}
	return c
}

// A line stores ordinary coefficients (no implicit half weights).
// Forward DCT-I interpolates values; the inverse evaluates at all nodes.
func (cos line) transform(x line, interpolate bool) line {
	y := make(line, degree+1)
	var term, div big.Int
	for k := range y {
		for j := range x {
			term.Mul(&x[j], &cos[(k*j)%(2*degree)])
			if interpolate && j != 0 && j != degree {
				term.Lsh(&term, 1)
			}
			y[k].Add(&y[k], &term)
		}
		if interpolate {
			factor := int64(degree)
			if k == 0 || k == degree {
				factor *= 2
			}
			div.SetInt64(factor).Lsh(&div, bits)
			y[k].Div(&y[k], &div)
		} else {
			y[k].Rsh(&y[k], bits)
		}
	}
	return y
}

// Integrate in s=t/4-1, so dt/ds=4. Enforce the left boundary
// exactly after discarding degree N+1 and flooring each coefficient.
func integral(p line, initial *big.Int) line {
	out := make(line, len(p))
	out[0].Set(initial)
	for k := 1; k < len(p); k++ {
		z := &out[k]
		z.Set(&p[k-1])
		if k == 1 {
			z.Lsh(z, 1)
		}
		if k+1 < len(p) {
			z.Sub(z, &p[k+1])
		}
		z.Lsh(z, 1).Div(z, big.NewInt(int64(k)))
		if k%2 == 0 {
			out[0].Sub(&out[0], z)
		} else {
			out[0].Add(&out[0], z)
		}
	}
	return out
}

// All nodes use the previous polynomial. No node is an initial condition.
// Bound the trial force at small gaps; the checker uses unmodified gravity.
func forces(x [9]line, m *[3]big.Int) (a [9]line, w [3]line) {
	for i := range a {
		a[i] = make(line, degree+1)
	}
	floor := new(big.Int).Lsh(big.NewInt(9), 2*bits-4) // (3/4)^2
	numerator := power(4 * bits)
	var gap, z, cube big.Int
	var d [3]big.Int
	for e, ij := range pairs {
		i, j := ij[0], ij[1]
		w[e] = make(line, degree+1)
		for n := range w[e] {
			gap.SetInt64(0)
			for k := range 3 {
				d[k].Sub(&x[3*j+k][n], &x[3*i+k][n])
				gap.Add(&gap, z.Mul(&d[k], &d[k]))
			}
			if gap.Cmp(floor) < 0 {
				gap.Set(floor)
			}
			r := &w[e][n]
			r.Div(numerator, &gap).Sqrt(r)
			cube.Mul(r, r).Mul(&cube, r)
			for k := range 3 {
				b, c := &a[3*i+k][n], &a[3*j+k][n]
				d[k].Mul(&d[k], &cube)
				b.Add(b, z.Mul(&d[k], &m[j]))
				c.Sub(c, z.Mul(&d[k], &m[i]))
			}
		}
	}
	for _, p := range a {
		for i := range p {
			p[i].Rsh(&p[i], 4*bits)
		}
	}
	return
}

func propose(q *launch) arc {
	cos := cosines()
	var c arc
	var x [9]line
	for k := range x {
		x[k] = make(line, degree+1)
		for j := range x[k] {
			x[k][j].Set(&q.state[k])
		}
	}
	for range iterations {
		a, _ := forces(x, &q.m)
		for k := range x {
			c[9+k] = integral(cos.transform(a[k], true), &q.state[9+k])
			c[k] = integral(c[9+k], &q.state[k])
			x[k] = cos.transform(c[k], false)
		}
	}
	_, w := forces(x, &q.m)
	for e := range w {
		c[18+e] = cos.transform(w[e], true)
	}
	return c
}
