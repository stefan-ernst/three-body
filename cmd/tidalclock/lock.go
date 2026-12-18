package main

// R7-lock §§2–5. The tag fixes the two conjunction distances.
// Neither frequency nor either launch speed is an input.

import (
	"errors"
	"fmt"
	"io"
	"math/big"

	"github.com/stefan-ernst/three-body/internal/exact"
)

// The outer index is the degree in 1/k, the signed inner index is
// the harmonic of the difference angle. Missing modes are exactly zero.
type wave map[int]number
type spectrum []wave

func (w wave) coeff(n int) number {
	if a := w[n]; a != nil {
		return a
	}
	return q(0)
}

func (w wave) accumulate(n int, x number) {
	if x.Sign() != 0 {
		w[n] = add(w.coeff(n), x)
	}
}

func (w wave) product(a, b wave, scale number) {
	for m, x := range a {
		for n, y := range b {
			w.accumulate(m+n, mul(scale, mul(x, y)))
		}
	}
}

// If G=H^a with H(0)=1, H G'=a H' G. The star on real
// Laurent coefficients simply reverses the mode index.
func (h spectrum) power(twiceA int, star bool) spectrum {
	g := make(spectrum, len(h))
	g[0] = wave{0: q(1)}
	for j := 1; j < len(g); j++ {
		g[j] = wave{}
		for i := 1; i <= j; i++ {
			g[j].product(h[i], g[j-i], big.NewRat(int64((2+twiceA)*i-2*j), int64(2*j)))
		}
	}
	if star {
		for j, w := range g {
			g[j] = wave{}
			for n, x := range w {
				g[j][-n] = x
			}
		}
	}
	return g
}

func (h spectrum) force(j int) wave {
	a, b := h[:j+1].power(-1, false), h[:j+1].power(-3, true)
	f := wave{}
	for i := 0; i <= j; i++ {
		f.product(a[i], b[j-i], q(1))
	}
	return f
}

// Multiply each mode by its physical rate. At the outer mean only,
// divide the rate by ν before taking coefficients, including at q=0.
func (h spectrum) rate(a, c poly, outer bool) spectrum {
	d := make(spectrum, len(h))
	for j := range d {
		d[j] = wave{}
		for i := 0; i <= j; i++ {
			b := q(0)
			if i >= 3 {
				b = mul(half, c[i-3])
			}
			for n, x := range h[j-i] {
				speed := a[i]
				if outer {
					speed = b
					if n == 0 {
						speed = c[i]
					}
				}
				d[j].accumulate(n, mul(x, add(speed, mul(q(int64(n)), sub(a[i], b)))))
			}
		}
	}
	return d
}

type branch struct {
	a, c poly     // a and b/ν, including their unit constant terms
	x, y spectrum // normalized shapes, including the constant one
}

func solveModes(f wave, j int, outer bool) (wave, number) {
	h := wave{}
	for n := 2; n <= j; n += 2 {
		m := q(int64(n))
		p, r := f.coeff(n), f.coeff(-n)
		if p.Sign() == 0 && r.Sign() == 0 {
			continue
		}
		if outer {
			h[n], h[-n] = div(p, sq(m)), div(r, sq(m))
		} else {
			d := mul(sq(m), sub(sq(m), q(1)))
			entry := func(i, p, r number) number {
				return div(sub(mul(add(sq(add(q(1), i)), half), p), mul(big.NewRat(3, 2), r)), d)
			}
			h[n], h[-n] = entry(q(int64(-n)), p, r), entry(m, r, p)
		}
		h.accumulate(0, sub(q(0), add(h[n], h[-n])))
	}
	return h, mul(half, sub(f.coeff(0), mul(q(3), h.coeff(0))))
}

func lockedSeries(degree int) branch {
	s := branch{poly{q(1)}, poly{q(1)}, spectrum{{0: q(1)}}, spectrum{{0: q(1)}}}
	separation := spectrum{{0: q(1)}}
	for j := 1; j <= degree; j++ {
		// Evaluate the residual with the current unknowns set to zero.
		s.a, s.c = append(s.a, q(0)), append(s.c, q(0))
		s.x, s.y = append(s.x, nil), append(s.y, nil)
		separation = append(separation, wave{})
		if j >= 2 {
			for n, x := range s.x[j-2] {
				separation[j].accumulate(n+1, div(x, q(4)))
			}
		}
		// The other separation is obtained by z -> -z. Only the
		// even force enters the outer equation, only the odd inside.
		f, g := s.x.force(j), wave{0: separation.force(j).coeff(0)}
		if j >= 4 {
			for n, x := range separation.force(j - 4) {
				if n%2 != 0 {
					f.accumulate(n-1, mul(half, x))
				}
			}
		}
		if j >= 6 {
			for n, x := range separation.force(j - 6) {
				if n != 0 && n%2 == 0 {
					g.accumulate(n, div(x, q(4)))
				}
			}
		}
		for n, x := range s.x.rate(s.a, s.c, false).rate(s.a, s.c, false)[j] {
			f.accumulate(n, sub(q(0), x))
		}
		for n, y := range s.y.rate(s.a, s.c, true).rate(s.a, s.c, true)[j] {
			g.accumulate(n, sub(q(0), y))
		}
		s.x[j], s.a[j] = solveModes(f, j, false)
		s.y[j], s.c[j] = solveModes(g, j, true)
		for n, y := range s.y[j] {
			separation[j].accumulate(n, y)
		}
	}
	return s
}

func (h spectrum) at(t number) wave {
	w := wave{}
	power := q(1)
	for _, row := range h {
		for n, x := range row {
			w.accumulate(n, mul(power, x))
		}
		power = mul(power, t)
	}
	return w
}

type planar struct{ x, y number }

func (a planar) times(b planar) planar {
	return planar{sub(mul(a.x, b.x), mul(a.y, b.y)), add(mul(a.x, b.y), mul(a.y, b.x))}
}

func (a planar) conjugate() planar { return planar{a.x, sub(q(0), a.y)} }

func lockedState(k, t number, p int) [18]number {
	r := mul(q(2), sq(k))
	w := p + r.Num().BitLen() + t.Num().BitLen() + 32
	gain := k.Num().BitLen() - 1 - 18
	degree := (w + gain - 1) / gain
	s := lockedSeries(degree)
	h := div(q(1), k)
	sample := func(a poly) number {
		x := q(0)
		for j := degree; j >= 0; j-- {
			x = add(a[j], mul(h, x))
		}
		return x
	}
	a, b := sample(s.a), div(sample(s.c), mul(k, r))
	root := func(rate number) planar {
		x, y := rotate(mul(rate, t), (w+1)/2)
		return planar{floorGrid(x, w+4), floorGrid(y, w+4)}
	}
	inner, outer := root(a), root(b)
	step := inner.times(outer.conjugate())
	turns := map[int]planar{0: {q(1), q(0)}}
	for n := 1; n <= degree; n++ {
		turns[n] = turns[n-1].times(step)
		turns[-n] = turns[n].conjugate()
	}
	read := func(shape spectrum, base planar, rate, scale number) (vec, vec) {
		x, v := vec{q(0), q(0), q(0)}, vec{q(0), q(0), q(0)}
		for n, c := range shape.at(h) {
			z := base.times(turns[n])
			weight := mul(c, scale)
			speed := add(rate, mul(q(int64(n)), sub(a, b)))
			x = x.plus(vec{z.x, z.y, q(0)}.scale(weight))
			v = v.plus(vec{sub(q(0), z.y), z.x, q(0)}.scale(mul(speed, weight)))
		}
		return x, v
	}
	x, u := read(s.x, inner, a, q(1))
	y, v := read(s.y, outer, b, r)
	center := vec{q(0), q(0), q(0)}
	pos, vel := join(x, y, center), join(u, v, center)
	var ans [18]number
	for i := range 9 {
		ans[i] = floorGrid(pos[i/3][i%3], p+8)
		ans[i+9] = floorGrid(vel[i/3][i%3], p+8)
	}
	return ans
}

func locked(tag, date string, p int, check bool, in io.Reader, out io.Writer) error {
	k, ok := new(big.Int).SetString(tag, 10)
	if !ok || k.Cmp(pow2(19)) < 0 || p < 0 || p > 1<<24 {
		return errors.New("require integer k >= 524288 and 0 <= p <= 2^24")
	}
	t, err := exact.Fraction(date)
	if err != nil {
		return err
	}
	ans := lockedState(new(big.Rat).SetInt(k), t, p)
	record := fmt.Sprintf("R7-lock.1 %s %s %d", k, t.RatString(), p)
	for _, x := range ans {
		record += " " + x.RatString()
	}
	return replay("R7-lock.1", record+"\n", p, check, in, out)
}
