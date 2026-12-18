package main

import (
	"bytes"
	"io"
	"math"
	"math/big"
	"strings"
	"testing"

	"github.com/stefan-ernst/three-body/internal/blockrecord"
)

const oblique = "TB1L G1 0 1/2 1/2 1 1/2 0 0 -1/2 0 0 4194304/5 0 3145728/5 0 1/2 0 0 -1/2 0 4/5 0 3/5"
const horizon = "1152921504606846976"

const aligned = "TB1L G1 0 1/2 1/2 1 1/2 0 0 -1/2 0 0 2535301200456458802993406410752 0 0 0 1/2 0 0 -1/2 0 0 1/1125899906842624 0"

func TestReturningClocks(t *testing.T) {
	l, err := blockrecord.ParseLaunch(aligned)
	if err != nil {
		t.Fatal(err)
	}
	// Independent reference: 170-digit decimal Machin reduction and Taylor
	// series at 2^303+5/4 and 2^152+3/2^53. Compare absolute errors even
	// after undoing the large center drift and the outer radius scaling.
	near := func(got number, decimal string) {
		t.Helper()
		want, ok := new(big.Rat).SetString(decimal)
		if !ok || new(big.Rat).Abs(sub(got, want)).Cmp(big.NewRat(1, 1e15)) > 0 {
			t.Fatalf("got %s, want %s", got.FloatString(22), decimal)
		}
	}
	date := new(big.Rat).SetInt(pow2(303))
	for _, sign := range []int64{1, -1} {
		f, err := forecast(l, mul(q(sign), date), true)
		if err != nil || f.P != 9 {
			t.Fatalf("precision %d, err %v", f.P, err)
		}
		x, y, _ := split([9]number(f.Answer[:9]))
		u, w, _ := split([9]number(f.Answer[9:]))
		near(x[0], "0.8963906150630060892654")
		near(mul(q(sign), x[1]), "-0.4432650056421842565406")
		near(y[0], "-2047762840975078730271001128533.22449983134424570191")
		near(mul(q(sign), y[1]), "1494797486001911739022816266355.04309604534834312481")
		near(add(u[0], x[1]), "0")
		near(sub(u[1], x[0]), "0")
		near(sub(mul(w[1], new(big.Rat).SetInt(pow2(50))), div(y[0], l.X[6])), "0")
	}
	var out bytes.Buffer
	if err := run(aligned, date.RatString(), true, false, nil, &out); err != nil {
		t.Fatal(err)
	}
	if !strings.HasPrefix(out.String(), "TB1S Return.1 ") {
		t.Fatal("wrong record tag")
	}
	if err := run(aligned, date.RatString(), true, true, strings.NewReader(out.String()), io.Discard); err != nil {
		t.Fatal(err)
	}
	if err := run(aligned, date.RatString(), true, true, strings.NewReader(out.String()+"0"), io.Discard); err == nil {
		t.Fatal("accepted trailing data")
	}
	for _, launch := range []string{oblique, strings.Replace(aligned, "1/112", "-1/112", 1),
		strings.Replace(aligned, "1/112", "3/112", 1)} {
		if err := run(launch, "1", true, false, nil, io.Discard); err == nil {
			t.Fatal("accepted invalid return geometry")
		}
	}
}

func TestObliqueEndpoint(t *testing.T) {
	l, err := blockrecord.ParseLaunch(oblique)
	if err != nil {
		t.Fatal(err)
	}
	const r = 1 << 20
	const date = r * r * r
	f, err := forecast(l, q(date), false)
	if err != nil {
		t.Fatal(err)
	}
	if f.P != 8 {
		t.Fatalf("precision = %d", f.P)
	}
	x, y, center := split([9]number(f.Answer[:9]))
	u, w, drift := split([9]number(f.Answer[9:]))
	near := func(got number, want float64) {
		t.Helper()
		value, _ := got.Float64()
		if math.Abs(value-want) > 1e-7 {
			t.Fatalf("got %.12g, want %.12g", value, want)
		}
	}
	// Adding the shift to the date in float64 would lose all of it.
	s, c := math.Sincos(date)
	b, a := math.Sincos(36.0 / 25)
	near(x[0], c*a-s*b)
	near(x[1], s*a+c*b)
	near(u[0], -s*a-c*b)
	near(u[1], c*a-s*b)
	n := vec{big.NewRat(4, 5), q(0), big.NewRat(3, 5)}
	near(y.dot(vec{n[2], q(0), big.NewRat(-4, 5)}), 3.0/25)
	speed := math.Sqrt(1 - 4.0/r)
	near(sub(y.dot(n), q(date-2*r*r-r-4)), 2*math.Log1p(speed*r*r)/(speed*speed)+0.01)
	near(w.dot(n), speed)
	near(sub(center.dot(n), q((r+date)/2)), 0)
	near(drift.dot(n), 0.5)

	for i := range l.V {
		l.V[i] = sub(q(0), l.V[i])
	}
	back, err := forecast(l, q(-date), false)
	if err != nil {
		t.Fatal(err)
	}
	for i := range 9 {
		if back.Answer[i].Cmp(f.Answer[i]) != 0 {
			t.Fatalf("position %d changed under reversal", i)
		}
		near(add(back.Answer[i+9], f.Answer[i+9]), 0)
	}
}

func TestReplay(t *testing.T) {
	var out bytes.Buffer
	if err := run(oblique, horizon, false, false, nil, &out); err != nil {
		t.Fatal(err)
	}
	record := out.String()
	if err := run(oblique, horizon, false, true, strings.NewReader(record), io.Discard); err != nil {
		t.Fatal(err)
	}
	fields := strings.Fields(record)
	fields[4] = "0"
	for _, tc := range []struct{ launch, time, record string }{
		{oblique, horizon, strings.Join(fields, " ") + "\n"},
		{oblique, "1", record},
		{oblique, "1152921504606846977", ""},
		{oblique, "-1", ""},
		{strings.Replace(oblique, "4/5 0 3/5", "4/5 1 3/5", 1), "1", ""},
	} {
		if err := run(tc.launch, tc.time, false, tc.record != "", strings.NewReader(tc.record), io.Discard); err == nil {
			t.Fatalf("accepted invalid query or replay at %s", tc.time)
		}
	}
}
