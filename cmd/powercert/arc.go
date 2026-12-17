package main

import (
	"fmt"
	"io"
	"math/big"
)

// Propose separate gap floors from the launch. These are guesses; the
// checker has to prove them on the entire interval, not just at zero.
func arcBounds(a *launch, pairs []localPair, Q *big.Int, h *big.Rat, bits int) ([]*big.Rat, int, *big.Rat, error) {
	var rates [3]big.Rat
	gaps := make([]*big.Rat, len(pairs))
	for j, p := range pairs {
		d := new(big.Int).Sqrt(new(big.Int).Mul(&p.s[0], Q))
		gaps[j] = new(big.Rat).Mul(new(big.Rat).SetFrac(d, Q), big.NewRat(7, 8))
		cube := new(big.Rat).Mul(gaps[j], gaps[j])
		cube.Mul(cube, gaps[j])
		for _, i := range []int{p.i, p.j} {
			m := new(big.Rat).SetFrac(&a.m[p.i+p.j-i], &a.den)
			rates[i].Add(&rates[i], m.Quo(m, cube))
		}
	}
	var c big.Rat
	for i := range rates {
		if c.Cmp(&rates[i]) < 0 {
			c.Set(&rates[i])
		}
	}
	// Choose n so (n+2)(n+1) >= 4(1 + 4h² max_i sum_j m_j/d_ij³).
	c.Mul(&c, h).Mul(&c, h).Mul(&c, big.NewRat(16, 1)).Add(&c, big.NewRat(4, 1))
	n := 0
	for big.NewRat(int64((n+2)*(n+1)), 1).Cmp(&c) < 0 {
		n++
		if n > 4096 {
			return nil, 0, nil, fmt.Errorf("barrier exceeds producer limit (4096)")
		}
	}
	// Meet both endpoint widths, including the conversion from u to time.
	scale := new(big.Int).Lsh(big.NewInt(1), uint(bits+n+3))
	base := new(big.Rat).SetFrac(big.NewInt(1), scale)
	ratio := new(big.Rat).Abs(h)
	ratio.Mul(ratio, big.NewRat(2, int64(n+2)))
	if ratio.Cmp(big.NewRat(1, 1)) < 0 {
		base.Mul(base, ratio)
	}
	return gaps, n, base, nil
}

// One launch series in u=t/h unless the sequential comparison is requested.
func generateArc(path string, out io.Writer, degree, work, bits int, time string, steps int) error {
	h, ok := new(big.Rat).SetString(time)
	if !ok || h.Sign() == 0 || h.RatString() != time || degree < 2 {
		return fmt.Errorf("require a reduced nonzero rational horizon and degree >= 2")
	}
	a, err := readLaunch(path)
	if err != nil {
		return err
	}
	if steps != 0 {
		h.Quo(h, big.NewRat(int64(steps), 1))
	}
	unit := new(big.Int).Lsh(new(big.Int).Set(h.Denom()), uint(work))
	Q := new(big.Int).Mul(&a.den, unit)
	hs := new(big.Int).Lsh(new(big.Int).Set(h.Num()), uint(work))
	var y grid
	for i := range y {
		if a.m[i].Sign() <= 0 {
			return fmt.Errorf("nonpositive mass")
		}
		for k := range y[i] {
			y[i][k] = make(row, degree+1)
			y[i][k][0].Mul(unit, &a.p[i][k])
			y[i][k][1].Mul(hs, &a.v[i][k])
		}
	}
	for j := 0; j < max(1, steps); j++ {
		pairs, err := physicalSeries(a, y, Q, h, degree)
		if err != nil {
			return err
		}
		if steps == 0 {
			gaps, n, base, err := arcBounds(a, pairs, Q, h, bits)
			if err != nil {
				return err
			}
			fmt.Fprintln(out, Q, n, base.RatString(), gaps[0].RatString(), gaps[2].RatString(), gaps[1].RatString())
		} else {
			// Simple box budget for the rotating benchmark. The upstream
			// verifier tests the actual residual and every join independently.
			q := new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Lsh(big.NewInt(1), uint(bits+steps-j+2)))
			v := new(big.Rat).Mul(q, big.NewRat(15, 32))
			v.Quo(v, new(big.Rat).Abs(h))
			fmt.Fprintln(out, Q, h.RatString(), "7/8", q.RatString(), v.RatString())
		}
		for i := range y {
			for _, r := range y[i] {
				r.emit(out)
				if j+1 < steps {
					// Equal spans: P'(1) is already scaled for the next step.
					var v, tmp big.Int
					for k := 1; k < len(r); k++ {
						r[0].Add(&r[0], &r[k])
						v.Add(&v, tmp.Mul(big.NewInt(int64(k)), &r[k]))
					}
					r[1].Set(&v)
				}
			}
		}
		// Newton.directed uses edges 01,12,02, unlike the chain's 01,02,12.
		for _, l := range []int{0, 2, 1} {
			pairs[l].w.emit(out)
		}
	}
	return nil
}

func physicalSeries(a *launch, y grid, Q *big.Int, h *big.Rat, degree int) ([]localPair, error) {
	num := new(big.Int).Mul(h.Num(), h.Num())
	den := new(big.Int).Mul(h.Denom(), h.Denom())
	den.Mul(den, Q).Mul(den, &a.den)
	pairs := localPairs(degree + 1)
	for n := 0; n <= degree; n++ {
		f, err := localForce(a, y, pairs, Q, n)
		if err != nil {
			return nil, err
		}
		if n+2 > degree {
			continue // retain the final inverse-cube coefficients
		}
		div := new(big.Int).Mul(den, big.NewInt(int64((n+1)*(n+2))))
		for i := range y {
			for k := range y[i] {
				r := &y[i][k][n+2]
				r.Quo(r.Mul(&f[i][k], num), div)
			}
		}
	}
	return pairs, nil
}
