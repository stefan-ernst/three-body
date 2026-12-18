package main

import (
	"fmt"
	"math/big"
)

// Immutable rational centers and absolute radii. Match the product
// order of foundation/WindowBoxes.lean, including repeated powers.
type ball struct{ c, r *big.Rat }
type vector [3]ball
type box [3]vector

func add(a, b *big.Rat) *big.Rat { return new(big.Rat).Add(a, b) }
func sub(a, b *big.Rat) *big.Rat { return new(big.Rat).Sub(a, b) }
func mul(a, b *big.Rat) *big.Rat { return new(big.Rat).Mul(a, b) }
func abs(a *big.Rat) *big.Rat    { return new(big.Rat).Abs(a) }
func fixed(a *big.Rat) ball      { return ball{a, new(big.Rat)} }
func num(n int64) ball           { return fixed(big.NewRat(n, 1)) }
func (a ball) plus(b ball) ball  { return ball{add(a.c, b.c), add(a.r, b.r)} }
func (a ball) minus(b ball) ball { return ball{sub(a.c, b.c), add(a.r, b.r)} }
func (a ball) below(b ball) bool { return add(a.c, a.r).Cmp(sub(b.c, b.r)) < 0 }
func (a ball) times(bs ...ball) ball {
	for _, b := range bs {
		a = ball{mul(a.c, b.c), add(mul(a.r, add(abs(b.c), b.r)), mul(abs(a.c), b.r))}
	}
	return a
}
func (a ball) pow(n int) ball {
	out := num(1)
	for range n {
		out = out.times(a)
	}
	return out
}

func enclose(xs []*big.Rat, radius *big.Rat) (b box) {
	for i := range b {
		for j := range b[i] {
			b[i][j] = ball{xs[3*i+j], radius}
		}
	}
	return
}
func (x vector) minus(y vector) vector {
	for j := range x {
		x[j] = x[j].minus(y[j])
	}
	return x
}
func (x vector) scale(a ball) vector {
	for j := range x {
		x[j] = a.times(x[j])
	}
	return x
}
func dot(x, y vector) ball {
	return x[0].times(y[0]).plus(x[1].times(y[1])).plus(x[2].times(y[2]))
}
func square(x vector) ball { return dot(x, x) }
func (b box) inside(r2 ball) bool {
	return square(b[0].minus(b[1])).below(r2) && square(b[0].minus(b[2])).below(r2) && square(b[2].minus(b[1])).below(r2)
}
func (b box) observer(m [3]*big.Rat) vector {
	return b[0].minus(b[1]).scale(fixed(add(m[1], m[2]))).minus(b[2].minus(b[1]).scale(fixed(m[2])))
}

// Require the strict barycentric cut and all six tidal inequalities.
func outside(m [3]*big.Rat, p, z box, r2 ball) error {
	k, g := fixed(add(m[1], m[2])), fixed(m[0])
	n := k.plus(g)
	x, w := p[2].minus(p[1]), z[2].minus(z[1])
	y := p.observer(m)
	v, d := square(y), dot(y, z.observer(m))
	r, s := square(x), square(w)
	h := num(4).times(k.pow(2)).minus(r.times(s.pow(2)))
	u := num(256).times(k.pow(4), r)
	j := r.times(s).minus(dot(x, w).pow(2))
	for _, test := range []struct {
		name        string
		left, right ball
	}{
		{"barycenter", k.pow(2).times(r2), v},
		{"binding", num(0), h},
		{"outward", num(0), d},
		{"distance", num(4).times(k.pow(2), u), v.times(h.pow(2))},
		{"radial", num(256).times(n.pow(2), k.pow(6), v), num(9).times(d.pow(4))},
		{"work", num(1024).times(g.pow(4), k.pow(12), u.pow(3)), k.pow(2).times(d.pow(4), v.pow(2), h.pow(6))},
		{"torque", num(36).times(g.pow(2), k.pow(6), u.pow(2)), j.times(d.pow(2), v, h.pow(4))},
	} {
		if !test.left.below(test.right) {
			return fmt.Errorf("%s inequality not certified", test.name)
		}
	}
	return nil
}
