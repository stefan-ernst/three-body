package main

import (
	"math/big"
	"testing"
)

func TestLaunch(t *testing.T) {
	q := newQuery(new(big.Rat), 40)
	a, err := q.verify(q.build())
	if err != nil {
		t.Fatal(err)
	}
	if a.Position != [3][3]string{{"-2/5", "0", "0"}, {"0", "0", "0"}, {"2/5", "0", "0"}} ||
		a.Velocity != [3][3]string{{"0", "-2", "0"}, {"0", "0", "0"}, {"0", "2", "0"}} {
		t.Fatal(a)
	}
}

func TestQuarterEllipse(t *testing.T) {
	// At E=π/2 the mean anomaly is π/2−3/5, not π/2.
	for _, sign := range []int64{-1, 1} {
		q := newQuery(big.NewRat(sign*970796326794896619, 1000000000000000000), 40)
		a, err := q.verify(q.build())
		if err != nil {
			t.Fatal(err)
		}
		check := func(text string, n, d int64) {
			t.Helper()
			v, ok := new(big.Rat).SetString(text)
			if !ok || v.Abs(v.Sub(v, big.NewRat(n, d))).Cmp(big.NewRat(1, 1<<40)) > 0 {
				t.Fatalf("got %s, expected near %d/%d", text, n, d)
			}
		}
		check(a.Position[2][0], -3, 5)
		check(a.Position[2][1], sign*4, 5)
		check(a.Velocity[2][0], -sign, 1)
		check(a.Velocity[2][1], 0, 1)
	}
}

func TestReplay(t *testing.T) {
	q := newQuery(new(big.Rat).SetFrac(grid(80), big.NewInt(7)), 24)
	c := q.build()
	if _, err := q.verify(c); err != nil {
		t.Fatal(err)
	}
	middle := &c.Rows[len(c.Rows)/2]
	r := *middle
	middle.Im = "1"
	if _, err := q.verify(c); err == nil {
		t.Fatal("accepted corrupted middle rotation")
	}
	*middle = r
	// At least one of the endpoints has a large fixed-point residual.
	s, _ := new(big.Int).SetString(c.Sine, 10)
	bad := grid(q.p + 32)
	if s.Sign() >= 0 {
		bad.Neg(bad)
	}
	c.Sine = bad.String()
	if _, err := q.verify(c); err == nil {
		t.Fatal("accepted corrupted inverse")
	}
}
