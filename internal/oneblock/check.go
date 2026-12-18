package oneblock

import (
	"context"
	"fmt"
	"math/big"
)

// At depth zero, order reads 1, next reads 0, and energy is the
// coefficient squared. The count in Poly.test is the syntactic support,
// including powers with zero coefficients. See R16-block §3.
type powers [dim]uint8 // exponents of the box variables, total degree <= 5
type poly map[powers]line

func variable(l int) (key powers) {
	key[l] = 1
	return
}

func (p poly) extend(key powers, n int) line {
	dst := p[key]
	if len(dst) < n {
		dst = append(dst, make(line, n-len(dst))...)
		p[key] = dst
	}
	return dst
}

func (p poly) add(key powers, src line, factor *big.Int) {
	dst := p.extend(key, len(src))
	var z big.Int
	for i := range src {
		dst[i].Add(&dst[i], z.Mul(&src[i], factor))
	}
}

func (p poly) addPoly(src poly, factor *big.Int) {
	for key, v := range src {
		p.add(key, v, factor)
	}
}

func convolve(out, x, y line) {
	var z big.Int
	for i := range x {
		if x[i].Sign() == 0 {
			continue
		}
		for j := range y {
			if y[j].Sign() != 0 {
				out[i+j].Add(&out[i+j], z.Mul(&x[i], &y[j]))
			}
		}
	}
}

func product(p, q poly) poly {
	out := poly{}
	for k, x := range p {
		for h, y := range q {
			key := k
			for i := range key {
				key[i] += h[i]
			}
			convolve(out.extend(key, len(x)+len(y)-1), x, y)
		}
	}
	return out
}

func difference(p, q poly) poly {
	out := poly{}
	out.addPoly(p, big.NewInt(1))
	out.addPoly(q, big.NewInt(-1))
	return out
}

func within(p line, bound *big.Int) bool {
	for i := range p {
		if p[i].CmpAbs(bound) > 0 {
			return false
		}
	}
	return true
}

// Compute the full signed field on Y+rX, without using the proposal's
// derivative formulas or truncating the products. Denominator S^5.
func (c *candidate) defect(q *query) error {
	var trial, rhs [dim]poly
	r := pow2(bits - 46)
	scale := pow2(4 * bits)
	for l := range dim {
		trial[l] = poly{powers{}: c.y[l], variable(l): {*r}}
		rhs[l] = poly{}
	}
	for l := range 9 {
		rhs[l].addPoly(trial[9+l], new(big.Int).Mul(scale, q.sign))
	}
	for e, ij := range edges {
		i, j := ij[0], ij[1]
		w := trial[18+e]
		cube := product(product(w, w), w)
		radial := poly{}
		for k := range 3 {
			b, d := 3*i+k, 3*j+k
			dx := difference(trial[d], trial[b])
			dv := difference(trial[9+d], trial[9+b])
			radial.addPoly(product(dx, dv), big.NewInt(1))
			pull := product(dx, cube)
			var m big.Int
			rhs[9+b].addPoly(pull, m.Mul(&q.mass[j], q.sign))
			m.Mul(&q.mass[i], q.sign)
			rhs[9+d].addPoly(pull, m.Neg(&m))
		}
		rhs[18+e].addPoly(product(cube, radial), new(big.Int).Neg(q.sign))
	}
	linear := new(big.Int).Neg(pow2(4*bits - 46)) // -r S^4
	for l, f := range rhs {
		dy := make(line, degree)
		for n := range dy {
			dy[n].Mul(&c.y[l][n+1], big.NewInt(int64(n+1)))
		}
		f.add(powers{}, dy, new(big.Int).Neg(scale))
		for b := range dim {
			f.add(variable(b), c.a[l][b], linear)
		}
		size := 0
		for _, p := range f {
			size += len(p)
		}
		want := 1126
		if l >= 18 {
			want = 20268
		} else if l >= 9 {
			want = 4358
		}
		if size != want {
			return fmt.Errorf("defect support %d at %d, want %d", size, l, want)
		}
		bound := new(big.Int).Div(pow2(5*bits-66), big.NewInt(int64(size)))
		for _, p := range f {
			if !within(p, bound) {
				return fmt.Errorf("defect at coordinate %d exceeds B", l)
			}
		}
	}
	return nil
}

func (c *candidate) checkKernel(ctx context.Context) error {
	const triangle = (order + 1) * (order + 2) / 2
	const backward = triangle + (order+1)*jacDegree
	norm := new(big.Int).Div(pow2(bits+17), big.NewInt(dim*triangle))
	diagonal := new(big.Int).Div(unit, big.NewInt(2*dim*(order+1)))
	bound := new(big.Int).Div(pow2(2*bits-3), big.NewInt(dim*backward))
	incoming := c.a.incoming()
	var z big.Int
	for l := range dim {
		for b := range dim {
			diag := make(line, order+1)
			if l == b {
				diag[0].Set(unit)
			}
			for i := range order + 1 {
				p := c.k[l][i][b]
				if !within(p, norm) {
					return fmt.Errorf("kernel norm at (%d,%d)", l, b)
				}
				for j := range p {
					diag[i+j].Sub(&diag[i+j], &p[j])
				}
			}
			if !within(diag, diagonal) {
				return fmt.Errorf("kernel diagonal at (%d,%d)", l, b)
			}
		}
		for i := range order + 1 {
			if err := ctx.Err(); err != nil {
				return err
			}
			strip := &c.k[l][i]
			for b := range dim {
				res := make(line, order-i+jacDegree+1)
				for _, r := range incoming[b] {
					convolve(res, strip[r], c.a[r][b])
				}
				for j := 1; j < len(strip[b]); j++ {
					z.SetInt64(int64(j)).Mul(&z, &strip[b][j]).Lsh(&z, bits)
					res[j-1].Add(&res[j-1], &z)
				}
				if !within(res, bound) {
					return fmt.Errorf("backward residual at (%d,%d), strip %d", l, b, i)
				}
			}
		}
	}
	return nil
}

// With the fixed budgets the strict ratio is 1/2 + 2^-48. prepare
// checks the horizon, p (so r <= tolerance), positive masses and gaps.
func (c *candidate) check(ctx context.Context, q *query) error {
	var z big.Int
	one := big.NewInt(1)
	for e := range edges {
		w := &c.y[18+e][0]
		z.Add(w, one)
		if z.Sign() < 0 || z.Mul(&z, &z).Mul(&z, &q.gap[e]).Cmp(pow2(4*bits)) < 0 {
			return fmt.Errorf("upper reciprocal bracket %d", e)
		}
		z.Sub(w, one)
		if z.Sign() > 0 && z.Mul(&z, &z).Mul(&z, &q.gap[e]).Cmp(pow2(4*bits)) > 0 {
			return fmt.Errorf("lower reciprocal bracket %d", e)
		}
	}
	for l := range c.answer {
		if z.Sub(&c.y[l][0], &q.state[l]).CmpAbs(one) > 0 {
			return fmt.Errorf("launch coordinate %d", l)
		}
	}
	if err := c.checkRounding(q); err != nil {
		return err
	}
	if err := c.defect(q); err != nil {
		return err
	}
	return c.checkKernel(ctx)
}

func (c *candidate) checkRounding(q *query) error {
	tol := new(big.Rat).SetFrac(unit, new(big.Int).Lsh(big.NewInt(10), q.p))
	for l := range c.answer {
		d := sample(c.y[l], q.t)
		d.Sub(d, new(big.Rat).SetInt(&c.answer[l]))
		if d.Abs(d).Cmp(tol) > 0 {
			return fmt.Errorf("rounding coordinate %d", l)
		}
	}
	return nil
}
