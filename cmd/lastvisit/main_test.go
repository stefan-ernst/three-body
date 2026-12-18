package main

import (
	"math/big"
	"os"
	"strings"
	"testing"

	"github.com/stefan-ernst/three-body/internal/blockrecord"
)

func record(t *testing.T, name string) string {
	t.Helper()
	data, err := os.ReadFile("testdata/return." + name)
	if err != nil {
		t.Fatal(err)
	}
	return strings.TrimSuffix(string(data), "\n")
}

func TestEventBinding(t *testing.T) {
	l, text := record(t, "launch"), record(t, "window")
	const r = "117129/8192"
	w, err := blockrecord.ParseWindow(l, r, text)
	if err != nil || w.String() != text {
		t.Fatal("window did not round-trip", err)
	}
	for _, bad := range [][3]string{
		{strings.Replace(l, "81/256", "79/256", 1), r, text},
		{l, "15", text},
		{l, r, strings.Replace(text, " 0 1/8", " 1 1/8", 1)},
		{l, r, strings.Replace(text, "1/8 7/8", "7/8 1/8", 1)},
		{l, r, strings.Replace(text, "7/8", "3/8", 1)},
		{l, r, strings.Replace(text, "7/8", "14/16", 1)},
	} {
		if _, err := blockrecord.ParseWindow(bad[0], bad[1], bad[2]); err == nil {
			t.Errorf("accepted %q", bad)
		}
	}
}

func TestTemporaryExit(t *testing.T) {
	// T=1/8 readout of the saved example, in units of 2^-36. The
	// predictor never consumes these data; Lean recomputes this row.
	raw := []int64{
		483753563037, -340, -5, -478742792844, -8297187765, -352094264, -497091061925, 58080314397, 2464659841,
		21732352621, -5314, -111, -3163941628, -751293049, -2813118267, 22148956303, 5259052004, 19691827879,
	}
	var row [18]*big.Rat
	for i, n := range raw {
		row[i] = big.NewRat(n, 1<<36)
	}
	w, err := blockrecord.ParseWindow(record(t, "launch"), "117129/8192", record(t, "window"))
	if err != nil {
		t.Fatal(err)
	}
	r2 := fixed(w.Radius).pow(2)
	p := enclose(row[:9], big.NewRat(1, 1<<32))
	v := enclose(row[9:], big.NewRat(1, 1<<32))
	if !r2.below(square(p[0].minus(p[2]))) {
		t.Fatal("control must really cross the diameter threshold")
	}
	if err := outside(w.Launch.Mass, p, v, r2); err == nil || !strings.Contains(err.Error(), "barycenter") {
		t.Fatal("first excursion must fail the no-return cut", err)
	}
}
