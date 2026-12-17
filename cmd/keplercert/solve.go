package main

import (
	"fmt"
	"math/big"
)

// A trial represents u = 2π*turns + x/2^work. No iteration history,
// sign decisions or producer approximations are trusted by replay.
type trial struct{ turns, x *big.Int }

func (z problem) propose() (trial, error) {
	period := twoPi(z.reduction).mid()
	target := z.mean(z.reduction).mid()
	k := floor(add(div(target, period), rat(1, 2)), 0)
	m := sub(target, mul(new(big.Rat).SetInt(k), period))
	// Search for a correction to m in [-3/4,3/4]. Work directly in
	// reduced-angle coordinates, avoiding a rotated pair of coefficients.
	n := z.work
	x := floor(m, n)
	radius := new(big.Int).Mul(big.NewInt(3), pow2(n-2))
	lo, hi := new(big.Int).Sub(x, radius), new(big.Int).Add(x, radius)
	threshold := dyad(big.NewInt(1), n-12)
	for i := 0; i < 2*n+8; i++ {
		sin, cos := sincos(x, n)
		s, c := sin.mid(), cos.mid()
		f := sub(sub(dyad(x, n), m), add(mul(z.p, c), mul(z.q, s)))
		if new(big.Rat).Abs(f).Cmp(threshold) <= 0 {
			return trial{k, x}, nil
		}
		if f.Sign() > 0 {
			hi = x
		} else {
			lo = x
		}
		if new(big.Int).Sub(hi, lo).Cmp(big.NewInt(1)) <= 0 {
			return trial{k, x}, nil
		}
		// Safeguarded Newton. If rounding makes the proposal stick at a
		// bracket endpoint (or overshoot), take a bisection step instead.
		slope := add(rat(1, 1), sub(mul(z.p, s), mul(z.q, c)))
		if slope.Sign() > 0 {
			next := new(big.Int).Sub(x, floor(div(f, slope), n))
			if lo.Cmp(next) < 0 && next.Cmp(hi) < 0 {
				x = next
				continue
			}
		}
		x = new(big.Int).Add(lo, hi)
		x.Rsh(x, 1)
	}
	return trial{}, fmt.Errorf("Kepler iteration limit reached")
}
