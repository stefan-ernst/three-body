// Package oneblock implements the single fixed trial in research/R16-block.md.
// All stored coefficients are integers in units of 1/S. Products are exact.
package oneblock

import (
	"context"
	"fmt"
	"math/big"
)

const (
	dim       = 21
	degree    = 96
	jacDegree = 48
	order     = 36
	bits      = 112
)

func pow2(n uint) *big.Int { return new(big.Int).Lsh(big.NewInt(1), n) }

var (
	unit  = pow2(bits)
	limit = pow2(bits + 3)
	edges = [3][2]int{{0, 1}, {1, 2}, {0, 2}}
)

type line []big.Int
type matrix [dim][dim]line
type candidate struct {
	y      [dim]line
	a      matrix
	k      [dim][order + 1][dim]line // row, target power, column, source power
	answer [18]big.Int
}

type query struct {
	mass  [3]big.Int
	state [18]big.Int
	gap   [3]big.Int // squared distances, denominator S²
	sign  *big.Int
	t     *big.Rat // absolute date
	p     uint
}

func prepare(m [3]*big.Rat, state [18]*big.Rat, t *big.Rat, p int) (*query, error) {
	if p < 0 || p > 42 || t == nil || t.Denom().BitLen() > 128 || t.Num().CmpAbs(t.Denom()) > 0 {
		return nil, fmt.Errorf("require |T| <= 1, denominator at most 128 bits, 0 <= p <= 42")
	}
	q := &query{sign: big.NewInt(1), t: new(big.Rat).Abs(t), p: uint(p)}
	if t.Sign() < 0 {
		q.sign.Neg(q.sign)
	}
	scaled := func(z *big.Int, x *big.Rat) bool {
		if x == nil || x.Denom().BitLen() > bits+1 || x.Num().BitLen() > bits+4 {
			return false
		}
		var rem big.Int
		z.Mul(x.Num(), unit).DivMod(z, x.Denom(), &rem)
		return rem.Sign() == 0 && z.CmpAbs(limit) <= 0
	}
	for i, x := range m {
		if !scaled(&q.mass[i], x) || x.Sign() <= 0 {
			return nil, fmt.Errorf("mass %d must be in (0,8] on the 2^-112 grid", i)
		}
	}
	for i, x := range state {
		if !scaled(&q.state[i], x) {
			return nil, fmt.Errorf("coordinate %d must be in [-8,8] on the 2^-112 grid", i)
		}
	}
	for e, ij := range edges {
		var d big.Int
		for k := range 3 {
			d.Sub(&q.state[3*ij[1]+k], &q.state[3*ij[0]+k])
			q.gap[e].Add(&q.gap[e], d.Mul(&d, &d))
		}
		if q.gap[e].Sign() == 0 {
			return nil, fmt.Errorf("coincident bodies %v", ij)
		}
	}
	return q, nil
}

// dot returns a single coefficient of the product of two prefixes.
func dot(a, b line, n int) *big.Int {
	sum := new(big.Int)
	var z big.Int
	for i := 0; i <= n; i++ {
		sum.Add(sum, z.Mul(&a[i], &b[n-i]))
	}
	return sum
}

type edgeCache struct {
	square, cube, radial [degree]big.Int
	dx, dv               [3][degree]big.Int
}

// Accumulate the two forces and the full ambient Jacobian before rounding.
// Force has denominator S^5; each derivative has denominator S^4.
func (c *candidate) edge(q *query, cache *edgeCache, e, n int, force *[9]big.Int, jac *[dim][dim]big.Int) {
	i, j := edges[e][0], edges[e][1]
	h := 18 + e
	w := c.y[h]
	square, cube, radial := cache.square[:], cache.cube[:], cache.radial[:]
	square[n].Set(dot(w, w, n))
	cube[n].Set(dot(square, w, n))
	for k := range 3 {
		b, d := 3*i+k, 3*j+k
		dx, dv := cache.dx[k][:], cache.dv[k][:]
		dx[n].Sub(&c.y[d][n], &c.y[b][n])
		dv[n].Sub(&c.y[9+d][n], &c.y[9+b][n])
		radial[n].Add(&radial[n], dot(dx, dv, n))
		pull := dot(dx, cube, n)
		var z big.Int
		force[b].Add(&force[b], z.Mul(&q.mass[j], pull))
		force[d].Sub(&force[d], z.Mul(&q.mass[i], pull))
		if n > jacDegree {
			continue
		}
		dw := dot(dx, square, n)
		dw.Mul(dw, big.NewInt(3))
		for _, r := range [...]int{b, d} {
			m := &q.mass[j]
			if r == d {
				m = new(big.Int).Neg(&q.mass[i])
			}
			z.Mul(m, &cube[n])
			jac[9+r][b].Sub(&jac[9+r][b], &z)
			jac[9+r][d].Add(&jac[9+r][d], &z)
			jac[9+r][h].Mul(m, dw)
		}
		slope := dot(dv, cube, n)
		jac[h][b].Set(slope)
		jac[h][d].Neg(slope)
		jac[h][9+b].Set(pull)
		jac[h][9+d].Neg(pull)
	}
	if n <= jacDegree {
		jac[h][h].Mul(big.NewInt(-3), dot(square, radial, n))
	}
	z := dot(cube, radial, n)
	z.Neg(z).Mul(z, q.sign)
	c.y[h][n+1].Div(z, new(big.Int).Lsh(big.NewInt(int64(n+1)), 4*bits))
}

func (c *candidate) expand(q *query) error {
	for l := range dim {
		c.y[l] = make(line, degree+1)
		for b := range dim {
			c.a[l][b] = make(line, jacDegree+1)
		}
		if l < 18 {
			c.y[l][0].Set(&q.state[l])
		} else {
			w := &c.y[l][0]
			w.Div(pow2(4*bits), &q.gap[l-18]).Sqrt(w)
			if w.CmpAbs(limit) > 0 {
				return fmt.Errorf("reciprocal cap")
			}
		}
		if l < 9 {
			c.a[l][9+l][0].Mul(unit, q.sign)
		}
	}
	var cache [3]edgeCache
	jacScale := pow2(3 * bits)
	for n := range degree {
		var force [9]big.Int
		var jac [dim][dim]big.Int
		for e := range edges {
			c.edge(q, &cache[e], e, n, &force, &jac)
		}
		next := big.NewInt(int64(n + 1))
		div := new(big.Int).Lsh(next, 4*bits)
		for l := range 9 {
			x, v := &c.y[l][n+1], &c.y[9+l][n+1]
			x.Mul(&c.y[9+l][n], q.sign).Div(x, next)
			v.Mul(&force[l], q.sign).Div(v, div)
		}
		for l := range dim {
			if c.y[l][n+1].CmpAbs(limit) > 0 {
				return fmt.Errorf("state cap at degree %d", n+1)
			}
			if n <= jacDegree && l >= 9 {
				for b := range dim {
					z := &c.a[l][b][n]
					z.Mul(&jac[l][b], q.sign).Div(z, jacScale)
					if z.CmpAbs(limit) > 0 {
						return fmt.Errorf("Jacobian cap at degree %d", n)
					}
				}
			}
		}
	}
	return nil
}

// Only skip arithmetic. The wire and residual support include all zero lines.
func (a *matrix) incoming() (rows [dim][]int) {
	for b := range dim {
		for r := range dim {
			for i := range a[r][b] {
				if a[r][b][i].Sign() != 0 {
					rows[b] = append(rows[b], r)
					break
				}
			}
		}
	}
	return
}

// Solve ∂v K = -K A strip by strip. Fix K(u,u)=I by choosing the
// constant of integration after all earlier strips have been rounded.
func (c *candidate) kernel(ctx context.Context) error {
	incoming := c.a.incoming()
	var sum, z, div big.Int
	for l := range dim {
		row := &c.k[l]
		for i := range row {
			if err := ctx.Err(); err != nil {
				return err
			}
			strip := &row[i]
			for b := range dim {
				strip[b] = make(line, order+1-i)
				x := &strip[b][0]
				if i == 0 && l == b {
					x.Set(unit)
				}
				for t := range i {
					x.Sub(x, &row[t][b][i-t])
				}
				if x.CmpAbs(limit) > 0 {
					return fmt.Errorf("kernel diagonal cap")
				}
			}
			for j := range order - i {
				div.SetInt64(int64(j+1)).Lsh(&div, bits)
				for b := range dim {
					sum.SetInt64(0)
					for _, r := range incoming[b] {
						for t := 0; t <= j; t++ {
							sum.Sub(&sum, z.Mul(&strip[r][t], &c.a[r][b][j-t]))
						}
					}
					x := &strip[b][j+1]
					x.Div(&sum, &div)
					if x.CmpAbs(limit) > 0 {
						return fmt.Errorf("kernel cap")
					}
				}
			}
		}
	}
	return nil
}

// Evaluate in grid units, with no rounding at intermediate powers.
func sample(y line, t *big.Rat) *big.Rat {
	var z big.Rat
	s := new(big.Rat)
	for i := len(y) - 1; i >= 0; i-- {
		s.Mul(s, t).Add(s, z.SetInt(&y[i]))
	}
	return s
}

func (c *candidate) readout(q *query) error {
	shift := bits - q.p - 4
	for l := range c.answer {
		s := sample(c.y[l], q.t)
		x := &c.answer[l]
		x.Div(s.Num(), s.Denom()).Rsh(x, shift).Lsh(x, shift)
		if x.CmpAbs(limit) > 0 {
			return fmt.Errorf("answer cap")
		}
	}
	return nil
}
