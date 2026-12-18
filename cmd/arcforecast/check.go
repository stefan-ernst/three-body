package main

import (
	"fmt"
	"math/big"
)

// Exact polynomial operations. No transform, node values, truncation or
// proposal convergence assumptions enter the check.
func twiceProduct(x, y line) line {
	out := make(line, len(x)+len(y)-1)
	var z big.Int
	for i := range x {
		for j := range y {
			z.Mul(&x[i], &y[j])
			d := i - j
			if d < 0 {
				d = -d
			}
			// 2 T_i T_j = T_(i+j) + T_|i-j|, including equal keys.
			out[i+j].Add(&out[i+j], &z)
			out[d].Add(&out[d], &z)
		}
	}
	return out
}

func (p line) add(q line, scale *big.Int) {
	var z big.Int
	for i := range q {
		p[i].Add(&p[i], z.Mul(&q[i], scale))
	}
}

func (p line) derivative() line {
	d := make(line, len(p))
	for i := len(p) - 1; i > 0; i-- {
		d[i-1].Mul(&p[i], big.NewInt(int64(2*i)))
		if i+1 < len(d) {
			d[i-1].Add(&d[i-1], &d[i+1])
		}
	}
	d[0].Rsh(&d[0], 1)
	return d
}

func (p line) norm() *big.Int {
	sum := new(big.Int)
	var z big.Int
	for i := range p {
		sum.Add(sum, z.Abs(&p[i]))
	}
	return sum
}

func (p line) endpoint(left bool) *big.Int {
	z := new(big.Int)
	for i := range p {
		if left && i%2 == 1 {
			z.Sub(z, &p[i])
		} else {
			z.Add(z, &p[i])
		}
	}
	return z
}

// For a residual with denominator 2^shift, charge the full coefficient
// one-norm and report a conservative upper bound on its magnitude.
func check(q *launch, c arc) (int, error) {
	worst := -bits
	residual := func(p line, shift int, kind string, k int) error {
		n := p.norm()
		if n.Sign() != 0 {
			worst = max(worst, n.BitLen()-shift)
		}
		if n.Cmp(power(uint(shift-88))) > 0 {
			return fmt.Errorf("%s %d residual exceeds 2^-88 (numerator %d bits over 2^%d)", kind, k, n.BitLen(), shift)
		}
		return nil
	}
	for i := range q.state {
		if c[i].endpoint(true).Cmp(&q.state[i]) != 0 {
			return 0, fmt.Errorf("launch coordinate %d", i)
		}
	}
	var force [9]line
	for k := range 9 {
		d := c[k].derivative()
		d.add(c[k+9], big.NewInt(-4))
		if err := residual(d, bits+2, "kinematic", k); err != nil {
			return 0, err
		}
		force[k] = make(line, 4*degree+1)
	}
	for e, ij := range pairs {
		w := c[18+e]
		if w.endpoint(true).Sign() <= 0 || w.norm().Cmp(new(big.Int).Lsh(big.NewInt(9), bits-3)) > 0 {
			return 0, fmt.Errorf("reciprocal sign or norm at edge %d", e)
		}
		square := twiceProduct(w, w)
		cube := twiceProduct(square, w)
		gap := make(line, 2*degree+1)
		i, j := ij[0], ij[1]
		for k := range 3 {
			b, d := 3*i+k, 3*j+k
			dx := make(line, degree+1)
			dx.add(c[d], big.NewInt(1))
			dx.add(c[b], big.NewInt(-1))
			gap.add(twiceProduct(dx, dx), big.NewInt(1))
			pull := twiceProduct(dx, cube)
			force[b].add(pull, &q.m[j])
			force[d].add(pull, new(big.Int).Neg(&q.m[i]))
		}
		// Three doubled products: 8 S^4 (w² |xj-xi|² - 1).
		test := twiceProduct(square, gap)
		test[0].Sub(&test[0], power(4*bits+3))
		if err := residual(test, 4*bits+3, "gap", e); err != nil {
			return 0, err
		}
	}
	for k, f := range force {
		// 8 S^5 (force - V_s/4).
		f.add(c[9+k].derivative(), new(big.Int).Neg(power(4*bits+1)))
		if err := residual(f, 5*bits+3, "acceleration", k); err != nil {
			return 0, err
		}
	}
	return worst, nil
}
