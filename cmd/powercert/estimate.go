package main

import (
	"fmt"
	"io"
	"math/big"
)

// Diagnostics use the original series before recentering or restoring
// launch constants. The independent checker evaluates the emitted tables.
func logScaled(u, unit *big.Int) *big.Int {
	// -log(1-x), 0 <= x <= 1/2, in units of 1/unit.
	sum := func(x *big.Int) *big.Int {
		var s, term big.Int
		p := new(big.Int).Set(x)
		for i := int64(1); p.Sign() != 0; i++ {
			s.Add(&s, term.Quo(p, big.NewInt(i)))
			p.Quo(p.Mul(p, x), unit)
		}
		return &s
	}
	m := u.BitLen()
	x := new(big.Int).Mul(u, unit)
	x.Sub(unit, x.Rsh(x, uint(m)))
	s := sum(new(big.Int).Rsh(unit, 1))
	return s.Sub(s.Mul(s, big.NewInt(int64(m))), sum(x))
}

// Horner in log U, then 1/U. Set absolute to sum magnitudes instead.
func (p poly) eval(u, logU, unit *big.Int, absolute bool) *big.Int {
	var s, row, term big.Int
	for j := len(p) - 1; j >= 0; j-- {
		row.SetInt64(0)
		for k := j; k >= 0; k-- {
			term.Set(&p[j][k])
			if absolute {
				term.Abs(&term)
			}
			row.Quo(row.Mul(&row, logU), unit)
			row.Add(&row, &term)
		}
		s.Add(s.Quo(&s, u), &row)
	}
	return &s
}

func report(out io.Writer, x, last poly, unit, t *big.Int) {
	u := new(big.Int).Mul(t, big.NewInt(5))
	u.Add(u, big.NewInt(1))
	l := logScaled(u, unit)
	base := x.eval(u, l, unit, false)
	base.Mul(base, u).Lsh(base, 1)
	decimal := func(a *big.Int) string {
		return new(big.Rat).SetFrac(a, unit).FloatString(unit.BitLen() * 3 / 10)
	}
	fmt.Fprintf(out, "unverified T=%s base=%s\n", t, decimal(base))
	if last == nil {
		return
	}
	fmt.Fprintf(out, "normalized x order=%d signed=%s absolute_sum=%s\n", len(last)-1,
		decimal(last.eval(u, l, unit, false)), decimal(last.eval(u, l, unit, true)))
}
