package main

import "testing"

func TestDyadicOutward(t *testing.T) {
	// Truncation toward zero would lose both endpoints.
	if got := dyadic(interval{parse("-1/11"), parse("1/11")}, 2); got != "-6:6" {
		t.Fatal(got)
	}
}

func TestDyadicRejectsExcessWidth(t *testing.T) {
	// The rational width fits exactly; outward rounding needs 17 units.
	defer func() {
		if recover() == nil {
			t.Fatal("accepted an over-wide dyadic interval")
		}
	}()
	dyadic(interval{parse("1/3"), parse("7/12")}, 2)
}
