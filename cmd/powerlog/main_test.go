package main

import (
	"fmt"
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
	for name, build := range map[string]func(int) (series, series){"direct": expand, "fft": expandFFT} {
		t.Run(name, func(t *testing.T) {
			x, y := build(48)
			checkEndpoint(t, x, y)
		})
	}
}

func checkEndpoint(t *testing.T, x, y series) {
	// Rounded independent certificates: TB-22 for the asymptotic data,
	// TB-21 checkFlight (first=1, work=160, bits=80) for the base.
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

func TestPackedProduct(t *testing.T) {
	// Both extreme digits hit m-1 at the last force order. Include
	// odd transform lengths and a requested degree needing padding.
	for _, degree := range []int{1, 2, 7, 9, 24} {
		g := newGrid(degree)
		for n := 0; n < degree; n++ {
			p, q := zero(n/2), zero(n-n/2)
			for _, a := range []poly{p, q} {
				for j, row := range a {
					for k := range row {
						row[k] = float64(1 + (3*j+7*k)%11)
					}
				}
			}
			want := zero(n)
			want.product(1, p, q)
			u, v := g.encode(p), g.encode(q)
			for i := range u {
				u[i] *= v[i]
			}
			for j, row := range g.decode(u, n) {
				for k, got := range row {
					if !(math.Abs(got-want[j][k]) < 1e-9) {
						t.Fatalf("degree=%d order=%d (%d,%d): %g want %g", degree, n, j, k, got, want[j][k])
					}
				}
			}
		}
	}
}

func TestFFTOrders(t *testing.T) {
	// Agreement of final sums can hide a complete loss of higher orders.
	x, y := expand(64)
	u, v := expandFFT(64)
	for n := range x {
		var diff, size float64
		for j, row := range x[n] {
			for k, a := range row {
				diff += math.Abs(a-u[n][j][k]) + math.Abs(y[n][j][k]-v[n][j][k])
				size += math.Abs(a) + math.Abs(y[n][j][k])
			}
		}
		if n%8 == 0 {
			t.Logf("order %d: relative L1 difference %.3g", n, diff/size)
		}
		if !(diff < 1e-8*size) {
			t.Fatalf("order %d: relative L1 difference %g", n, diff/size)
		}
	}
}

func BenchmarkExpand(b *testing.B) {
	for _, n := range []int{12, 24, 32, 48, 64} {
		b.Run(fmt.Sprintf("direct/%d", n), func(b *testing.B) {
			for b.Loop() {
				expand(n)
			}
		})
		b.Run(fmt.Sprintf("fft/%d", n), func(b *testing.B) {
			for b.Loop() {
				expandFFT(n)
			}
		})
	}
}
