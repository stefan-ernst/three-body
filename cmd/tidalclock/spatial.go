package main

// R7-spatial: one Taylor polynomial of the lifted quadrupole field at
// launch. All operations through the slow readout are exact over Q.
// Coefficients are in increasing order, truncated after len(p)-1.

import (
	"errors"
	"fmt"
	"io"
	"math/big"

	"github.com/stefan-ernst/three-body/internal/blockrecord"
	"github.com/stefan-ernst/three-body/internal/exact"
)

type poly []number
type row [3]poly
type jet struct{ x, u, y, v row }

func (p poly) plus(b poly) poly {
	r := make(poly, len(p))
	for j := range r {
		r[j] = add(p[j], b[j])
	}
	return r
}

func (p poly) scale(c number) poly {
	r := make(poly, len(p))
	for j := range r {
		r[j] = mul(c, p[j])
	}
	return r
}

func (p poly) times(b poly) poly {
	r := make(poly, len(p))
	for j := range r {
		r[j] = q(0)
		for i := 0; i <= j; i++ {
			r[j].Add(r[j], mul(p[i], b[j-i]))
		}
	}
	return r
}

func constant(x vec) row { return row{{x[0]}, {x[1]}, {x[2]}} }
func (a row) plus(b row) row {
	return row{a[0].plus(b[0]), a[1].plus(b[1]), a[2].plus(b[2])}
}
func (a row) scale(c number) row { return row{a[0].scale(c), a[1].scale(c), a[2].scale(c)} }
func (a row) times(p poly) row   { return row{a[0].times(p), a[1].times(p), a[2].times(p)} }
func (a row) dot(b row) poly {
	return a[0].times(b[0]).plus(a[1].times(b[1])).plus(a[2].times(b[2]))
}
func (a row) cross(b row) row {
	var r row
	for i := range r {
		j, k := (i+1)%3, (i+2)%3
		r[i] = a[j].times(b[k]).plus(a[k].times(b[j]).scale(q(-1)))
	}
	return r
}

func (a row) at(t number) vec {
	var v vec
	for i, p := range a {
		v[i] = q(0)
		for j := len(p) - 1; j >= 0; j-- {
			v[i] = add(mul(t, v[i]), p[j])
		}
	}
	return v
}

// Vis-viva on the normalized L=P=1 shell. The Hamiltonian is
// differentiated before making this substitution.
func inverseRadius(u row) poly {
	p := u.dot(u).scale(half)
	p[0] = add(p[0], half)
	return p
}

type lift struct {
	g, weight, inner, outer, recoil number
}

func newLift(z jet, recoil number) (lift, error) {
	h, H := z.x.cross(z.u), z.y.cross(z.v)
	g2 := H.dot(H)[0]
	g := new(big.Rat).SetFrac(new(big.Int).Sqrt(g2.Num()), new(big.Int).Sqrt(g2.Denom()))
	if g.Sign() == 0 || sq(g).Cmp(g2) != 0 || h.dot(h)[0].Sign() == 0 {
		return lift{}, errors.New("require nonradial orbits and rational normalized outer momentum length")
	}
	r, rho := inverseRadius(z.u), inverseRadius(z.v)
	if mul(z.x.dot(z.x)[0], sq(r[0])).Cmp(q(1)) != 0 || mul(z.y.dot(z.y)[0], sq(rho[0])).Cmp(q(1)) != 0 {
		return lift{}, errors.New("require both normalized semimajor axes equal to one")
	}
	e := z.u.cross(h).plus(z.x.times(r).scale(q(-1)))
	n := z.y.times(rho)
	factor := mul(q(-1), mul(half, mul(sq(rho[0]), rho[0])))
	instant := mul(factor, sub(mul(q(3), sq(n.dot(z.x)[0])), z.x.dot(z.x)[0]))
	flat := sub(h.dot(h)[0], mul(q(3), sq(h.dot(n)[0])))
	elong := sub(mul(q(3), sq(e.dot(n)[0])), e.dot(e)[0])
	average := mul(mul(half, factor), add(flat, mul(q(5), elong)))
	return lift{g, div(big.NewRat(-1, 8), mul(g, g2)), mul(q(-3), sub(instant, average)),
		mul(q(-3), average), recoil}, nil
}

// Cartesian Hamiltonian gradient from R7-spatial §5. The outer
// angular momentum direction moves; only its length g is fixed.
func (l lift) field(z jet) jet {
	r, rho := inverseRadius(z.u), inverseRadius(z.v)
	h := z.x.cross(z.u)
	n := z.y.cross(z.v).scale(div(q(1), l.g))
	e := z.u.cross(h).plus(z.x.times(r).scale(q(-1)))
	a, b := n.dot(h), n.dot(e)
	aa, bb := a.times(a), b.times(b)
	j := aa.scale(q(3)).plus(h.dot(h).scale(q(-1)))
	f := e.dot(e).plus(bb.scale(q(-3)))
	d := j.plus(f.scale(q(5)))
	dL := j.scale(q(2)).plus(f.scale(q(20))).scale(l.weight)
	dL[0] = add(dL[0], l.inner)
	dh := n.times(a).scale(q(6)).plus(h.scale(q(-2))).scale(l.weight)
	de := e.plus(n.times(b).scale(q(-3))).scale(mul(q(10), l.weight))
	normal := aa.scale(q(-6)).plus(bb.scale(q(30))).plus(d.scale(q(-3)))
	dH := h.times(a).scale(q(6)).plus(e.times(b).scale(q(-30))).plus(n.times(normal)).scale(div(l.weight, l.g))
	axis := dh.plus(de.cross(z.u))
	dx := z.u.times(dL).plus(axis.cross(z.x)).plus(h.cross(de))
	radial := dL.plus(de.dot(z.x)).times(r.times(r).times(r))
	du := axis.cross(z.u).plus(de.times(r)).plus(z.x.times(radial).scale(q(-1)))
	dy := z.v.scale(l.outer).plus(dH.cross(z.y))
	dv := dH.cross(z.v).plus(z.y.times(rho.times(rho).times(rho)).scale(sub(q(0), l.outer)))
	return jet{dx, du, dy.scale(l.recoil), dv.scale(l.recoil)}
}

func (l lift) expand(z jet, order int) jet {
	for j := 1; j <= order; j++ {
		dz := l.field(z)
		next := func(a, b row) row {
			for i := range a {
				a[i] = append(a[i], div(b[i][j-1], q(int64(j))))
			}
			return a
		}
		z = jet{next(z.x, dz.x), next(z.u, dz.u), next(z.y, dz.y), next(z.v, dz.v)}
	}
	return z
}

// Solve for the increment in eccentric anomaly. No choice of periapsis
// is needed, even at zero eccentricity. Reject outside the contraction box.
func translate(x, u vec, mean number, bits int) (vec, vec, error) {
	r := div(q(2), add(q(1), u.dot(u)))
	a, b := sub(q(1), r), x.dot(u)
	if add(sq(a), sq(b)).Cmp(big.NewRat(16, 25)) > 0 {
		return vec{}, vec{}, errors.New("slow endpoint exceeds the Kepler contraction cap")
	}
	offset := q(0)
	for range 10 * bits {
		c, s := rotate(add(mean, offset), bits)
		offset = floorGrid(sub(mul(a, s), mul(b, sub(q(1), c))), 3*bits)
	}
	c, s := rotate(add(mean, offset), bits)
	h := sub(q(1), c)
	end := add(sub(q(1), mul(a, c)), mul(b, s))
	pos := x.scale(sub(q(1), div(h, r))).plus(u.scale(add(mul(r, s), mul(b, h))))
	vel := u.scale(sub(q(1), div(h, end))).minus(x.scale(div(s, mul(r, end))))
	return pos, vel, nil
}

func spatial(launch, date string, k int64, order int, out io.Writer) error {
	if k < 1 || order < 1 || order > 64 {
		return errors.New("require positive k and order 1..64")
	}
	l, err := blockrecord.ParseLaunch(launch)
	if err != nil {
		return err
	}
	t, err := exact.Fraction(date)
	if err != nil {
		return err
	}
	if l.Mass[0].Cmp(half) != 0 || l.Mass[1].Cmp(half) != 0 || l.Mass[2].Cmp(q(1)) != 0 {
		return errors.New("expected masses 1/2 1/2 1")
	}
	x, y, center := split(l.X)
	u, v, drift := split(l.V)
	r := mul(q(2), sq(q(k)))
	time := div(t, mul(r, sq(r)))
	if new(big.Rat).Abs(time).Cmp(q(1)) > 0 {
		return errors.New("require |T| <= R^3")
	}
	z := jet{constant(x), constant(u), constant(y.scale(div(q(1), r))), constant(v.scale(q(k)))}
	field, err := newLift(z, div(q(1), mul(q(4), q(k))))
	if err != nil {
		return err
	}
	p := field.expand(z, order)
	bits := integer(r).BitLen() + 16
	x, u, err = translate(p.x.at(time), p.u.at(time), t, bits)
	if err != nil {
		return err
	}
	y, v, err = translate(p.y.at(time), p.v.at(time), div(t, mul(r, q(k))), bits)
	if err != nil {
		return err
	}
	pos := join(x, y.scale(r), center.plus(drift.scale(t)))
	vel := join(u, v.scale(div(q(1), q(k))), drift)
	var answer [18]string
	for i := range 9 {
		answer[i] = floorGrid(pos[i/3][i%3], 2*bits).RatString()
		answer[9+i] = floorGrid(vel[i/3][i%3], 2*bits).RatString()
	}
	_, err = fmt.Fprintln(out, "R7-spatial estimate (no certified radius)", answer)
	return err
}
