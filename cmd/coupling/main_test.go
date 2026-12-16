package main

import (
	"math"
	"testing"
)

func TestImpulse(t *testing.T) {
	// Coupling.first_impulse integrates the free flight exactly.
	v := expand(8192, 1)[1]
	c := -1.0/12 - 1.75/math.Sqrt(58) + .25/math.Sqrt2
	d := 2.25/math.Sqrt(58) - .75/math.Sqrt2
	if !(math.Abs(v.c-c) < 5e-9 && math.Abs(v.d-d) < 5e-9) {
		t.Fatalf("free impulse mismatch: %+v", v)
	}
}

func TestFullCoupling(t *testing.T) {
	// Rounded TB-22 certified values, independent of the jet calculation.
	ref := term{2.860691012496664, 6.760673051253341, .05237447636129653, 2.090613918609995}
	err := func(v term) float64 {
		return max(math.Abs(v.c-ref.c), math.Abs(v.d-ref.d),
			math.Abs(v.log2-ref.log2), math.Abs(v.offset-ref.offset))
	}
	a := expand(16384, 12)
	fine := err(evaluate(a, 1))
	coarse := err(evaluate(expand(4096, 12), 1))
	if !(fine < 2e-9 && fine < coarse/8 && fine < err(evaluate(a[:5], 1))/100) {
		t.Fatalf("refinement failed: fine=%g coarse=%g", fine, coarse)
	}
}
