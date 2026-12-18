package main

import (
	"io"
	"math/big"
	"os"
	"strings"
	"testing"
)

func TestWrongMethodAtLongDate(t *testing.T) {
	read := func(path string) string {
		raw, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		return strings.TrimSpace(string(raw))
	}
	launch := read("../predict/testdata/turn.launch")
	record := read("../arcforecast/turn8.state")
	err := run(io.Discard, launch, strings.Replace(record, "Cheb.1", "R16.1", 1))
	if err == nil || !strings.Contains(err.Error(), "unit block") {
		t.Fatal("long forecast with a unit-block tag", err)
	}
}

func TestComparisonGuards(t *testing.T) {
	m := [3]*big.Rat{big.NewRat(1, 2), big.NewRat(1, 8), big.NewRat(1, 4)}
	var x [18]*big.Rat
	for i := range x {
		x[i] = new(big.Rat)
	}
	x[3].SetInt64(1)
	x[6].SetInt64(-1)
	if err := compare(io.Discard, m, x, x, big.NewRat(1, 3), 32); err == nil {
		t.Fatal("silently shifted date")
	}
	y := x
	y[17] = big.NewRat(1, 1<<31)
	if err := compare(io.Discard, m, x, y, new(big.Rat), 32); err == nil {
		t.Fatal("missed velocity error")
	}
	y[17] = big.NewRat(1, 1<<32)
	if err := compare(io.Discard, m, x, y, new(big.Rat), 32); err == nil {
		t.Fatal("ignored uncertainty at threshold")
	}
	if err := compare(io.Discard, m, x, x, new(big.Rat), 32); err != nil {
		t.Fatal(err)
	}
}
