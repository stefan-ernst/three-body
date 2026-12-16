package main

import (
	"math"
	"testing"
)

func TestFreeForce(t *testing.T) {
	// The first horizontal displacement includes both the launch shift
	// and the twice-integrated free acceleration -(1/4+2^-1.5)/U².
	x, _ := expand(1)
	for _, time := range []float64{0, .125, 1, 9} {
		want := 1 + 3*time - (.25+.5/math.Sqrt2)*(5*time-math.Log1p(5*time))/25
		if got := position(x, time); !(math.Abs(got-want) < 1e-14) {
			t.Errorf("t=%g: x=%g want %g", time, got, want)
		}
	}
}

func TestPhysicalEndpoint(t *testing.T) {
	// Rounded independent certificates: TB-22 for the asymptotic data,
	// TB-21 checkFlight (first=1, work=160, bits=80) for the base.
	x, y := expand(48)
	err := func(n int) float64 {
		d := scatter(x[:n+1], y[:n+1])
		return max(math.Abs(d.c-2.860691012496663718), math.Abs(d.d-6.760673051253340546),
			math.Abs(d.doubling-.052374476361296527), math.Abs(d.offset-2.090613918609995484))
	}
	if !(err(48) < 1e-14 && err(48) < err(24)/1e5) {
		t.Fatalf("scattering: errors at orders 24 and 48: %g, %g", err(24), err(48))
	}
	if base := 2 * position(x, 1); !(math.Abs(base-7.833699630149278643) < 5e-15) {
		t.Fatalf("base at t=1: %.17g", base)
	}
	// Separately inspect cancellation within single orders. At launch
	// every nonconstant order must vanish, irrespective of truncation.
	for _, n := range []int{12, 24, 36, 48} {
		p := x[n]
		abs := zero(n)
		for j, row := range p {
			for k, v := range row {
				abs[j][k] = math.Abs(v)
			}
		}
		if residual := p.eval(0, 1); !(math.Abs(residual) <= 5e-15*abs.eval(0, 1)) {
			t.Fatalf("order %d: nonzero launch residual %g", n, residual)
		}
		s := math.Log(6)
		t.Logf("order %d at t=1: sum(abs terms)=%g, signed=%g, ratio=%.3g",
			n, abs.eval(s, 6), p.eval(s, 6), abs.eval(s, 6)/math.Abs(p.eval(s, 6)))
	}
}
