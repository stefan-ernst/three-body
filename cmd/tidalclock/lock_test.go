package main

import (
	"bytes"
	"io"
	"math/big"
	"strings"
	"testing"
)

func TestLockedResponse(t *testing.T) {
	s := lockedSeries(16)
	if s.a[6].Cmp(big.NewRat(-7, 32)) != 0 || s.c[4].Cmp(big.NewRat(3, 128)) != 0 ||
		s.x[6].coeff(2).Cmp(big.NewRat(3, 128)) != 0 ||
		s.x[6].coeff(-2).Cmp(big.NewRat(-19, 128)) != 0 {
		t.Fatal("wrong response to the leading tidal force")
	}
	// Independent expansion of H*(H H*)^(-3/2) for both separations.
	if s.a[16].Cmp(big.NewRat(-695959, 19660800)) != 0 ||
		s.c[16].Cmp(big.NewRat(-115949573, 6442450944)) != 0 {
		t.Fatal("coupled frequencies lost a higher-order term")
	}
	for _, shape := range []spectrum{s.x, s.y} {
		for j, row := range shape {
			sum := q(0)
			for n, x := range row {
				if n%2 != 0 || n < -j || n > j {
					t.Fatalf("degree %d leaked into mode %d", j, n)
				}
				sum.Add(sum, x)
			}
			if j > 0 && sum.Sign() != 0 {
				t.Fatalf("changed conjunction distance at degree %d", j)
			}
		}
	}
}

func TestLockedSameLaunch(t *testing.T) {
	k := new(big.Rat).SetInt(pow2(128))
	launch := lockedState(k, q(0), 800)
	x0, y0, _ := split([9]number(launch[:9]))
	u0, v0, _ := split([9]number(launch[9:]))
	// The tag is not the circular osculating launch. Resolve the two
	// tiny speed adjustments before checking their accumulated effect.
	inner := mul(sub(u0[1], q(1)), new(big.Rat).SetInt(pow2(768)))
	outer := mul(sub(mul(v0[1], k), q(1)), new(big.Rat).SetInt(pow2(512)))
	if x0[0].Cmp(q(1)) != 0 || y0[0].Cmp(mul(q(2), sq(k))) != 0 ||
		new(big.Rat).Abs(sub(inner, big.NewRat(1, 8))).Cmp(big.NewRat(1, 1e9)) > 0 ||
		new(big.Rat).Abs(sub(outer, big.NewRat(3, 128))).Cmp(big.NewRat(1, 1e9)) > 0 {
		t.Fatal("wrong conjunction launch")
	}
	// Decimal Machin reduction at 760 digits, using the independent
	// binomial expansion through degree 19. Check absolute positions.
	for _, tc := range []struct {
		power       int
		x, y, outer string
	}{
		{771, "-0.8439817632441867086331257", "-0.5363718703579015740567956",
			"231336867976486736638184940679616774623192691832386036910012990461713509096801.5001256478936989430561558"},
		{2048, "-0.3745001717199951314104376", "0.9272268446187772872729561",
			"-219521632051862892337646350956030215553358095649723585200588733743212673546032.8796810540874604437214214"},
	} {
		for _, sign := range []int64{1, -1} {
			date := mul(q(sign), new(big.Rat).SetInt(pow2(tc.power)))
			a := lockedState(k, date, 68)
			x, y, _ := split([9]number(a[:9]))
			u, _, _ := split([9]number(a[9:]))
			near := func(got number, decimal string) {
				t.Helper()
				want, ok := new(big.Rat).SetString(decimal)
				if !ok || new(big.Rat).Abs(sub(got, want)).Cmp(new(big.Rat).SetFrac(big.NewInt(1), pow2(68))) > 0 {
					t.Fatalf("at %d * 2^%d got %s, want %s", sign, tc.power, got.FloatString(24), decimal)
				}
			}
			near(x[0], tc.x)
			near(mul(q(sign), x[1]), tc.y)
			near(y[0], tc.outer)
			near(u[1], tc.x)
			near(mul(q(-sign), u[0]), tc.y)
		}
	}
}

func TestLockedReplay(t *testing.T) {
	k := pow2(128).String()
	var out bytes.Buffer
	if err := locked(k, "-9/7", 32, false, nil, &out); err != nil {
		t.Fatal(err)
	}
	if err := locked(k, "-9/7", 32, true, strings.NewReader(out.String()), io.Discard); err != nil {
		t.Fatal(err)
	}
	if err := locked(k, "9/7", 32, true, &out, io.Discard); err == nil {
		t.Fatal("accepted the other direction of time")
	}
	if err := locked("524287", "0", 32, false, nil, io.Discard); err == nil {
		t.Fatal("accepted a tag outside the proven disk")
	}
}
