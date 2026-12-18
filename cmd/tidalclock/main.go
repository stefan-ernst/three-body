// Command tidalclock evaluates a hierarchical clock at one signed rational date.
package main

import (
	"errors"
	"flag"
	"fmt"
	"io"
	"math/big"
	"os"

	"github.com/stefan-ernst/three-body/internal/blockrecord"
	"github.com/stefan-ernst/three-body/internal/exact"
)

type vec [3]number

func (a vec) plus(b vec) vec {
	return vec{add(a[0], b[0]), add(a[1], b[1]), add(a[2], b[2])}
}
func (a vec) scale(t number) vec { return vec{mul(a[0], t), mul(a[1], t), mul(a[2], t)} }
func (a vec) minus(b vec) vec    { return a.plus(b.scale(q(-1))) }
func (a vec) dot(b vec) number {
	return add(mul(a[0], b[0]), add(mul(a[1], b[1]), mul(a[2], b[2])))
}

var half = big.NewRat(1, 2)

func split(data [9]number) (inner, outer, center vec) {
	a, b, c := vec(data[:3]), vec(data[3:6]), vec(data[6:])
	mid := a.plus(b).scale(half)
	return a.minus(b), c.minus(mid), c.plus(mid).scale(half)
}

func join(inner, outer, center vec) [3]vec {
	mid := center.minus(outer.scale(half))
	return [3]vec{mid.plus(inner.scale(half)), mid.minus(inner.scale(half)), center.plus(outer.scale(half))}
}

func forecast(l blockrecord.Launch, date number, bound bool) (blockrecord.Forecast, error) {
	f := blockrecord.Forecast{Launch: l, Time: date}
	if l.Mass[0].Cmp(half) != 0 || l.Mass[1].Cmp(half) != 0 || l.Mass[2].Cmp(q(1)) != 0 {
		return f, errors.New("expected masses 1/2 1/2 1")
	}
	e, y, center := split(l.X)
	v, u, drift := split(l.V)
	sign := q(1)
	if date.Sign() < 0 {
		sign = q(-1)
	}
	t := mul(date, sign)
	v, u = v.scale(sign), u.scale(sign)
	if e.dot(e).Cmp(q(1)) != 0 || v.dot(v).Cmp(q(1)) != 0 || e.dot(v).Sign() != 0 {
		return f, errors.New("expected orthonormal inner position and velocity")
	}
	r2 := y.dot(y)
	r := new(big.Rat).SetFrac(new(big.Int).Sqrt(r2.Num()), new(big.Int).Sqrt(r2.Denom()))
	if sq(r).Cmp(r2) != 0 || r.Cmp(q(1<<20)) < 0 {
		return f, errors.New("outer radius must be rational and at least 2^20")
	}
	n := y.scale(div(q(1), r))
	r3 := mul(r, r2)
	if t.Cmp(r3) > 0 {
		return f, errors.New("date exceeds R^3")
	}
	bits := integer(r).BitLen()
	a, b := n.dot(e), n.dot(v)
	g := sub(sq(a), sq(b))
	shift := mul(big.NewRat(9, 4), g)
	var z, zd vec
	if bound {
		if bits < 102 {
			return f, errors.New("bound return requires R >= 2^101")
		}
		jn := v.scale(a).minus(e.scale(b))
		speed := u.dot(jn)
		if add(sq(a), sq(b)).Cmp(q(1)) != 0 || speed.Sign() <= 0 ||
			sq(speed).Cmp(div(q(2), r)) != 0 || u.dot(u).Cmp(sq(speed)) != 0 {
			return f, errors.New("expected a coplanar prograde circular outer launch")
		}
		f.P = bits - 93
		shift = sub(shift, q(1))
		outer := mul(div(mul(t, speed), r), add(q(1), div(big.NewRat(3, 8), r2)))
		c, s := rotate(outer, bits)
		z = n.scale(c).plus(jn.scale(s)).scale(r)
		zd = jn.scale(c).minus(n.scale(s)).scale(speed)
	} else {
		w := n.dot(u)
		if w.Cmp(q(1)) < 0 || w.Cmp(q(2)) > 0 || u.dot(u).Cmp(sq(w)) != 0 {
			return f, errors.New("expected radial departure at speed 1 to 2 in the query direction")
		}
		f.P = bits - 13
		z, zd = departure(e.scale(a).plus(v.scale(b)), n, r, r3, w, t, bits)
	}
	phi := add(t, mul(shift, div(t, r3)))
	c, s := rotate(phi, bits)
	x := e.scale(c).plus(v.scale(s))
	xd := v.scale(c).minus(e.scale(s))

	pos := join(x, z, center.plus(drift.scale(date)))
	vel := join(xd.scale(sign), zd.scale(sign), drift)
	for i := range 9 {
		f.Answer[i] = floorGrid(pos[i/3][i%3], bits+8)
		f.Answer[9+i] = floorGrid(vel[i/3][i%3], bits+8)
	}
	return f, nil
}

func departure(proj, n vec, r, r3, w, t number, bits int) (vec, vec) {
	coeff := sub(q(1), mul(big.NewRat(5, 2), proj.dot(proj)))
	impulse := proj.plus(n.scale(coeff)).scale(div(q(1), mul(q(4), mul(w, r3))))
	h := div(q(1), mul(sq(w), r))
	speed := mul(w, sub(q(1), mul(h, add(q(2), mul(h, add(q(2), mul(q(4), h)))))))
	zd := n.scale(speed).plus(impulse)
	log := logarithm(add(q(1), div(mul(speed, t), r)), bits)
	z := n.scale(add(r, div(mul(q(2), log), sq(speed)))).plus(zd.scale(t))
	return z, zd
}

func run(launch, date string, bound, check bool, in io.Reader, out io.Writer) error {
	l, err := blockrecord.ParseLaunch(launch)
	if err != nil {
		return err
	}
	t, err := exact.Fraction(date)
	if err != nil {
		return err
	}
	f, err := forecast(l, t, bound)
	if err != nil {
		return err
	}
	name, format := "Tide.1", f.TideString
	if bound {
		name, format = "Return.1", f.ReturnString
	}
	return replay(name, format()+"\n", f.P, check, in, out)
}

func replay(name, record string, p int, check bool, in io.Reader, out io.Writer) error {
	if check {
		got, err := io.ReadAll(io.LimitReader(in, int64(len(record)+1)))
		if err != nil {
			return err
		}
		if string(got) != record {
			return errors.New("forecast does not match replay")
		}
		_, err = fmt.Fprintf(out, "%s replay matched; joint radius 2^-%d\n", name, p)
		return err
	}
	_, err := io.WriteString(out, record)
	return err
}

func main() {
	launch := flag.String("launch", "", "exact TB1L launch record")
	date := flag.String("time", "", "signed rational physical date")
	check := flag.Bool("check", false, "compare stdin with exact replay")
	bound := flag.Bool("bound", false, "use the two returning clocks instead of radial departure")
	k := flag.Int64("spatial", 0, "positive k for the asymptotic spatial formula at R=2k²")
	order := flag.Int("order", 10, "degree of the spatial slow-time Taylor polynomial")
	lock := flag.String("lock", "", "R7-lock analytic launch tag: integer k >= 524288")
	p := flag.Int("p", 32, "joint fractional bits for -lock")
	flag.Parse()
	var err error
	switch {
	case *lock != "" && (*launch != "" || *bound || *k != 0):
		err = errors.New("-lock specifies the entire launch")
	case *lock != "":
		err = locked(*lock, *date, *p, *check, os.Stdin, os.Stdout)
	case *k != 0 && (*bound || *check):
		err = errors.New("spatial output is an asymptotic estimate, not a replay record")
	case *k != 0:
		err = spatial(*launch, *date, *k, *order, os.Stdout)
	default:
		err = run(*launch, *date, *bound, *check, os.Stdin, os.Stdout)
	}
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
