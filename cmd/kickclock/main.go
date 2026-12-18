// Command kickclock evaluates the three launch clocks of R20a-kick and R20a-split.
package main

import (
	"errors"
	"flag"
	"fmt"
	"io"
	"math/big"
	"os"
	"strings"

	"github.com/stefan-ernst/three-body/internal/blockrecord"
	"github.com/stefan-ernst/three-body/internal/exact"
)

type rat = *big.Rat

func q(n, d int64) rat    { return big.NewRat(n, d) }
func add(x, y rat) rat    { return new(big.Rat).Add(x, y) }
func sub(x, y rat) rat    { return new(big.Rat).Sub(x, y) }
func mul(x, y rat) rat    { return new(big.Rat).Mul(x, y) }
func neg(x rat) rat       { return new(big.Rat).Neg(x) }
func abs(x rat) rat       { return new(big.Rat).Abs(x) }
func grid(w int) *big.Int { return new(big.Int).Lsh(big.NewInt(1), uint(w)) }

// Return cos(sqrt(k)*t), sin(sqrt(k)*t)/sqrt(k). Arithmetic in the
// basis (1,i*sqrt(k)) needs no approximation of sqrt(6) or pi.
func rotate(t rat, k int64, n int) (rat, rat) {
	m := 24*n + 96
	w := uint(2 * m)
	scale := grid(2 * m)
	x := scale
	y := new(big.Int).Lsh(t.Num(), uint(m))
	y.Div(y, t.Denom())
	for range m {
		xx := new(big.Int).Mul(x, x)
		yy := new(big.Int).Mul(y, y)
		xy := new(big.Int).Mul(x, y)
		x = xx.Sub(xx, yy.Mul(yy, big.NewInt(k))).Rsh(xx, w)
		y = xy.Rsh(xy, w-1)
	}
	return new(big.Rat).SetFrac(x, scale), new(big.Rat).SetFrac(y, scale)
}

// Clockwise unit vector (c,-s); fixed spin gives tangential speed 1/r.
func cartesian(c, s, r, dr, z, v rat) blockrecord.Launch {
	px, py := mul(r, c), neg(mul(r, s))
	vx := sub(mul(dr, c), new(big.Rat).Quo(s, r))
	vy := neg(add(mul(dr, s), new(big.Rat).Quo(c, r)))
	outer, middle, zero := q(-1, 21), q(20, 21), q(0, 1)
	return blockrecord.Launch{
		Mass: [3]rat{q(20, 7), q(2, 7), q(20, 7)},
		X:    [9]rat{neg(px), neg(py), mul(outer, z), zero, zero, mul(middle, z), px, py, mul(outer, z)},
		V:    [9]rat{neg(vx), neg(vy), mul(outer, v), zero, zero, mul(middle, v), vx, vy, mul(outer, v)},
	}
}

func (m motion) launch() blockrecord.Launch {
	return cartesian(q(1, 1), q(0, 1), add(q(1, 1), m.x), m.y, m.z, m.v)
}

func finish(f blockrecord.Forecast, state blockrecord.Launch, n int) blockrecord.Forecast {
	copy(f.Answer[:9], state.X[:])
	copy(f.Answer[9:], state.V[:])
	if f.Time.Sign() != 0 {
		scale := grid(4*n + 16)
		for j, u := range f.Answer {
			num := new(big.Int).Mul(u.Num(), scale)
			f.Answer[j] = new(big.Rat).SetFrac(num.Quo(num, u.Denom()), scale)
		}
	}
	return f
}

func forecast(e, t rat) (blockrecord.Forecast, error) {
	var f blockrecord.Forecast
	if e.Sign() == 0 || abs(e).Cmp(q(1, 1<<20)) > 0 {
		return f, errors.New("require 0 < |kick| <= 2^-20")
	}
	d := mul(e, e)
	if mul(abs(t), d).Cmp(q(14, 1)) > 0 {
		return f, errors.New("require |time| * kick^2 <= 14")
	}
	n := new(big.Int).Quo(e.Denom(), e.Num()).BitLen() - 1
	f.Launch, f.Time, f.P = (motion{q(0, 1), q(0, 1), q(0, 1), e}).launch(), t, 2*n-9
	if t.Sign() == 0 {
		return finish(f, f.Launch, n), nil
	}
	clock := func(shift rat, k int64) (rat, rat) {
		return rotate(mul(t, sub(q(1, 1), mul(shift, d))), k, n)
	}
	c, s := clock(q(1, 14), 1)
	cr, sr := clock(q(41, 644), 1)
	v, z := clock(q(753, 5152), 6)
	// Undo the quadratic radial response.
	factor := q(6, 161)
	x := add(mul(q(33, 161), mul(z, z)), mul(factor, sub(mul(v, v), cr)))
	y := mul(factor, sub(sr, mul(z, v)))
	r, dr := add(q(1, 1), mul(d, x)), mul(d, y)
	return finish(f, cartesian(c, s, r, dr, mul(e, z), mul(e, v)), n), nil
}

func run(kick, date string, check bool, in io.Reader, out io.Writer) error {
	e, err := exact.Fraction(kick)
	if err != nil {
		return err
	}
	t, err := exact.Fraction(date)
	if err != nil {
		return err
	}
	f, err := forecast(e, t)
	if err != nil {
		return err
	}
	return replay(f.KickString(), f.P, check, in, out)
}

func replay(line string, p int, check bool, in io.Reader, out io.Writer) error {
	record := line + "\n"
	if check {
		got, err := io.ReadAll(io.LimitReader(in, int64(len(record)+1)))
		if err != nil {
			return err
		}
		if string(got) != record {
			return errors.New("forecast does not match replay")
		}
		_, err = fmt.Fprintf(out, "%s replay matched; joint radius 2^-%d\n", strings.Fields(line)[1], p)
		return err
	}
	_, err := io.WriteString(out, record)
	return err
}

func main() {
	kick := flag.String("kick", "", "signed rational relative vertical speed")
	split := flag.String("split", "", "radius offset,radial speed,relative height,relative vertical speed")
	date := flag.String("time", "", "signed rational physical time")
	check := flag.Bool("check", false, "compare stdin with exact replay")
	flag.Parse()
	var err error
	switch {
	case (*kick == "") == (*split == ""):
		err = errors.New("specify exactly one of -kick or -split")
	case *split != "":
		err = runSplit(*split, *date, *check, os.Stdin, os.Stdout)
	default:
		err = run(*kick, *date, *check, os.Stdin, os.Stdout)
	}
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
