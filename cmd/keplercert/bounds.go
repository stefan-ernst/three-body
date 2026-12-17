package main

import "math/big"

// Exact rational endpoints for the short expressions outside the series.
// All helpers leave their arguments alone.
func rat(n, d int64) *big.Rat         { return big.NewRat(n, d) }
func add(x, y *big.Rat) *big.Rat      { return new(big.Rat).Add(x, y) }
func sub(x, y *big.Rat) *big.Rat      { return new(big.Rat).Sub(x, y) }
func mul(x, y *big.Rat) *big.Rat      { return new(big.Rat).Mul(x, y) }
func div(x, y *big.Rat) *big.Rat      { return new(big.Rat).Quo(x, y) }
func sq(x *big.Rat) *big.Rat          { return mul(x, x) }
func pow2(n int) *big.Int             { return new(big.Int).Lsh(big.NewInt(1), uint(n)) }
func dyad(x *big.Int, n int) *big.Rat { return new(big.Rat).SetFrac(x, pow2(n)) }

func floor(x *big.Rat, n int) *big.Int {
	return new(big.Int).Div(new(big.Int).Lsh(x.Num(), uint(n)), x.Denom())
}

func ceil(x *big.Rat, n int) *big.Int {
	return new(big.Int).Neg(floor(new(big.Rat).Neg(x), n))
}

type interval struct{ lo, hi *big.Rat }

func point(x *big.Rat) interval { return interval{x, x} }
func (x interval) plus(y interval) interval {
	return interval{add(x.lo, y.lo), add(x.hi, y.hi)}
}
func (x interval) minus(y interval) interval {
	return interval{sub(x.lo, y.hi), sub(x.hi, y.lo)}
}
func (x interval) scale(a *big.Rat) interval {
	if a.Sign() < 0 {
		return interval{mul(x.hi, a), mul(x.lo, a)}
	}
	return interval{mul(x.lo, a), mul(x.hi, a)}
}
func (x interval) absMax() *big.Rat {
	a := new(big.Rat).Abs(x.lo)
	if a.Cmp(x.hi) < 0 {
		return x.hi
	}
	return a
}
func (x interval) mid() *big.Rat { return mul(add(x.lo, x.hi), rat(1, 2)) }

// Enclose sqrt(x) on the 2^-n grid for x >= 0.
func root(x *big.Rat, n int) interval {
	l := new(big.Int).Sqrt(floor(x, 2*n))
	lo := dyad(l, n)
	if sq(lo).Cmp(x) == 0 {
		return point(lo)
	}
	return interval{lo, dyad(l.Add(l, big.NewInt(1)), n)}
}

// atan(1/m), m > 1. Round every summand outwards. The alternating
// remainder from the first omitted term is at most one grid unit.
func atanInv(m int64, n int) interval {
	unit, power := pow2(n), big.NewInt(m)
	step := big.NewInt(m * m)
	var lo, hi, term, den big.Int
	for i := int64(1); ; i += 2 {
		den.Mul(power, big.NewInt(i))
		term.Quo(unit, &den)
		if i%4 == 1 {
			lo.Add(&lo, &term)
			hi.Add(&hi, &term).Add(&hi, big.NewInt(1))
		} else {
			lo.Sub(&lo, &term).Sub(&lo, big.NewInt(1))
			hi.Sub(&hi, &term)
		}
		if term.Sign() == 0 {
			return interval{dyad(&lo, n), dyad(&hi, n)}
		}
		power.Mul(power, step)
	}
}

func twoPi(n int) interval {
	return atanInv(5, n).scale(rat(32, 1)).minus(atanInv(239, n).scale(rat(8, 1)))
}

// sincos encloses both functions at the exact dyadic x / 2^n, |x| <= 4*2^n.
// At step j, [l,h] bounds 2^n |x/2^n|^j/j!. For the Taylor polynomial
// through j-1, either function has remainder bounded by h grid units
// since all its derivatives have absolute value at most one.
func sincos(x *big.Int, n int) (interval, interval) {
	mag := new(big.Int).Abs(x)
	l, h := pow2(n), pow2(n)
	var low, high [2]big.Int // cosine (even), sine (odd)
	var rem big.Int
	one := big.NewInt(1)
	for j := int64(0); ; j++ {
		if j > 0 {
			// Positive magnitudes: floor(floor(z/2^n)/j) = floor(z/(2^n*j)).
			l.Rsh(l.Mul(l, mag), uint(n)).Quo(l, big.NewInt(j))
			// ceil(z/d) = -floor(-z/d); Rsh and Div both round down.
			h.Mul(h, mag).Neg(h).Rsh(h, uint(n))
			h.Div(h, big.NewInt(j)).Neg(h)
			if h.Cmp(one) <= 0 {
				rem.Set(h)
				break
			}
		}
		i := j % 2
		if j%4 < 2 {
			low[i].Add(&low[i], l)
			high[i].Add(&high[i], h)
		} else {
			low[i].Sub(&low[i], h)
			high[i].Sub(&high[i], l)
		}
	}
	value := func(i int) interval {
		return interval{dyad(low[i].Sub(&low[i], &rem), n), dyad(high[i].Add(&high[i], &rem), n)}
	}
	s := value(1)
	if x.Sign() < 0 {
		s = s.scale(rat(-1, 1))
	}
	return s, value(0)
}
