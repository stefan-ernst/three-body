package main

import (
	"errors"
	"io"
	"math/big"
	"strings"

	"github.com/stefan-ernst/three-body/internal/blockrecord"
	"github.com/stefan-ernst/three-body/internal/exact"
)

// Physical (unscaled) reduced launch at unit clockwise angular momentum.
type motion struct{ x, y, z, v rat }

func splitForecast(m motion, t rat) (blockrecord.Forecast, error) {
	var f blockrecord.Forecast
	e := abs(m.x)
	for _, u := range []rat{m.y, m.z, m.v} {
		if e.Cmp(abs(u)) < 0 {
			e = abs(u)
		}
	}
	if e.Sign() == 0 || e.Cmp(new(big.Rat).SetFrac(big.NewInt(1), grid(80))) > 0 {
		return f, errors.New("require 0 < max absolute split entry <= 2^-80")
	}
	if mul(abs(t), mul(e, e)).Cmp(q(14, 1)) > 0 {
		return f, errors.New("require |time| * max absolute split entry squared <= 14")
	}
	n := new(big.Int).Quo(e.Denom(), e.Num()).BitLen() - 1
	f.Launch, f.Time, f.P = m.launch(), t, 2*n-62
	if t.Sign() == 0 {
		return finish(f, f.Launch, n), nil
	}

	// The raw launch actions suffice in the cubic mode terms. The
	// order-one longitude requires energy through one more degree.
	xx, zz := mul(m.x, m.x), mul(m.z, m.z)
	rad := add(xx, mul(m.y, m.y))
	ax := add(mul(q(6, 1), zz), mul(m.v, m.v))
	cubic := mul(m.x, add(mul(q(2, 1), xx), mul(q(6, 7), zz)))
	energy := sub(add(rad, mul(q(1, 21), ax)), cubic)
	date := func(shift rat) rat { return mul(t, sub(q(1, 1), shift)) }
	cr, sr := rotate(date(add(mul(q(3, 2), rad), mul(q(41, 644), ax))), 1, n)
	cz, sz := rotate(date(add(mul(q(861, 644), rad), mul(q(753, 5152), ax))), 6, n)
	x := add(mul(cr, m.x), mul(sr, m.y))
	y := sub(mul(cr, m.y), mul(sr, m.x))
	z := add(mul(cz, m.z), mul(sz, m.v))
	v := sub(mul(cz, m.v), mul(q(6, 1), mul(sz, m.z)))
	angle := add(date(mul(q(3, 2), energy)), mul(q(2, 1), sub(y, m.y)))
	c, s := rotate(angle, 1, n)
	return finish(f, cartesian(c, s, add(q(1, 1), x), y, z, v), n), nil
}

func runSplit(input, date string, check bool, in io.Reader, out io.Writer) error {
	parts := strings.Split(input, ",")
	if len(parts) != 4 {
		return errors.New("expected four comma-separated split entries")
	}
	var values [4]rat
	for i := range values {
		u, err := exact.Fraction(parts[i])
		if err != nil {
			return err
		}
		values[i] = u
	}
	t, err := exact.Fraction(date)
	if err != nil {
		return err
	}
	f, err := splitForecast(motion{values[0], values[1], values[2], values[3]}, t)
	if err != nil {
		return err
	}
	return replay(f.SplitString(), f.P, check, in, out)
}
