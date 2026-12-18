package main

import (
	"bytes"
	"math/big"
	"strings"
	"testing"

	"github.com/stefan-ernst/three-body/internal/blockrecord"
)

const tilted = "TB1L G1 0 1/2 1/2 1 1/5 0 0 -1/5 0 0 8589934592/15 4294967296/15 -8589934592/15 0 1 0 0 -1 0 -1/24576 1/24576 -1/49152"

func TestSpatialCoefficients(t *testing.T) {
	l, err := blockrecord.ParseLaunch(tilted)
	if err != nil {
		t.Fatal(err)
	}
	x, y, _ := split(l.X)
	u, v, _ := split(l.V)
	z := jet{constant(x), constant(u), constant(y.scale(big.NewRat(1, 1<<31))), constant(v.scale(q(1 << 15)))}
	field, err := newLift(z, big.NewRat(1, 1<<17))
	if err != nil {
		t.Fatal(err)
	}
	p := field.expand(z, 4)
	h, H := p.x.cross(p.u), p.y.cross(p.v)
	e := p.u.cross(h).plus(p.x.times(inverseRadius(p.u)).scale(q(-1)))
	if e.dot(e)[1].Cmp(big.NewRat(15, 16)) != 0 || h[2][1].Cmp(big.NewRat(-75, 128)) != 0 {
		t.Fatal("incorrect eccentricity or inner momentum slope")
	}
	invariant := func(name string, s poly) {
		t.Helper()
		for i := 1; i < len(s); i++ {
			if s[i].Sign() != 0 {
				t.Fatalf("%s coefficient %d = %s", name, i, s[i])
			}
		}
	}
	for _, c := range H.plus(h.scale(field.recoil)) {
		invariant("total angular momentum", c)
	}
	invariant("outer momentum length", H.dot(H))
	invariant("inner action", e.dot(e).plus(h.dot(h)))
	for _, pair := range [][2]row{{p.x, p.u}, {p.y, p.v}} {
		w := inverseRadius(pair[1])
		invariant("Kepler energy", pair[0].dot(pair[0]).times(w.times(w)))
	}
}

func TestCircularClockLimit(t *testing.T) {
	i := constant(vec{q(1), q(0), q(0)})
	j := constant(vec{q(0), q(1), q(0)})
	z := jet{i, j, i, j}
	g, err := newLift(z, big.NewRat(1, 32))
	if err != nil {
		t.Fatal(err)
	}
	d := g.field(z)
	// R7-return at conjunction: 5/4 and (3/2) times the recoil.
	if d.x[1][0].Cmp(big.NewRat(5, 4)) != 0 || d.y[1][0].Cmp(big.NewRat(3, 64)) != 0 {
		t.Fatal("did not recover the two circular clocks")
	}
}

func TestSpatialReadout(t *testing.T) {
	for _, date := range []string{"0", "9671406556917033397649408", "-9671406556917033397649408"} {
		var buf bytes.Buffer
		if err := spatial(tilted, date, 32768, 10, &buf); err != nil {
			t.Fatal(err)
		}
		_, rest, ok := strings.Cut(buf.String(), "estimate (no certified radius) [")
		values := strings.Fields(strings.TrimSuffix(rest, "]\n"))
		if !ok || len(values) != 18 {
			t.Fatal("missing spatial state")
		}
		var position, velocity [9]number
		for i := range 9 {
			position[i], _ = new(big.Rat).SetString(values[i])
			velocity[i], _ = new(big.Rat).SetString(values[i+9])
		}
		x, y, _ := split(position)
		u, v, _ := split(velocity)
		if date == "0" {
			if new(big.Rat).Abs(sub(x[0], big.NewRat(2, 5))).Cmp(big.NewRat(1, 1e15)) > 0 ||
				u[1].Cmp(q(2)) != 0 {
				t.Fatal("failed to recover launch")
			}
		}
		y, v = y.scale(big.NewRat(1, 1<<31)), v.scale(q(1<<15))
		for _, pair := range [][2]vec{{x, u}, {y, v}} {
			r := div(q(2), add(q(1), pair[1].dot(pair[1])))
			if new(big.Rat).Abs(sub(pair[0].dot(pair[0]), sq(r))).Cmp(big.NewRat(1, 1e13)) > 0 {
				t.Fatal("signed Kepler translation lost the action")
			}
		}
	}
}
