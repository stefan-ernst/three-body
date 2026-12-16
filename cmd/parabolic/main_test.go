package main

import (
	"bytes"
	"math/big"
	"strings"
	"testing"
)

func TestKnownAnomalies(t *testing.T) {
	// Total mass 2 gives scale 1. Generate exact times from s, independently
	// of the cubic comparison used to recover r. Include dyadic boundaries.
	m, err := newLaunch([]string{"1/2", "5/6", "2/3"})
	if err != nil {
		t.Fatal(err)
	}
	for _, s := range []*big.Rat{
		big.NewRat(0, 1), big.NewRat(-1, 2), big.NewRat(1, 1),
		big.NewRat(2, 3), big.NewRat(-7, 11), big.NewRat(1<<60, 3),
	} {
		sq := new(big.Rat).Mul(s, s)
		time := new(big.Rat).Mul(sq, s)
		time.Add(s, time.Quo(time, big.NewRat(3, 1)))
		for _, p := range []uint{0, 2, 64, 256} {
			want := new(big.Int).Lsh(sq.Num(), p)
			want.Quo(want, sq.Denom())
			k, _ := m.predict(time, p)
			if k.Cmp(want) != 0 {
				t.Errorf("s=%s p=%d: got offset %s, want %s", s, p, k, want)
			}
		}
	}
}

func TestDistantQuery(t *testing.T) {
	// Cross-checked by Parabolic.Query.verify on the emitted certificate.
	var out bytes.Buffer
	err := run(&out, []string{"1", "2", "5"}, "1267650600228229401496703205376", 64, false)
	if err != nil {
		t.Fatal(err)
	}
	const expected = "[7134336677672668707542676093590936409834/18446744073709551616, " +
		"7134336677672668707542676093590936409835/18446744073709551616)\n" +
		"width = 2^(-64); comparisons = 133\n"
	if out.String() != expected {
		t.Fatalf("unexpected enclosure: %s", out.String())
	}
}

func TestInvalidInputs(t *testing.T) {
	for _, arg := range []string{"", "-1", "0", "1/0", "1/-2", "1.5", "2e9"} {
		var out strings.Builder
		if err := run(&out, []string{"1", arg, "1"}, "1", 16, true); err == nil || out.Len() != 0 {
			t.Errorf("accepted invalid mass %q", arg)
		}
	}
}
