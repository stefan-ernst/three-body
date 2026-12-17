// Command eulercheck compares a bounded-error vertical return with
// independent, floating-point Cartesian simulations. See README for limits.
package main

import (
	"fmt"
	"math"
	"math/big"
	"os"
)

const (
	ecc       = 0.8
	threshold = 0.001
	limit     = 512
)

type pair struct{ x, v float64 }

func (u pair) norm() float64 { return math.Hypot(u.x, u.v) }

func (u pair) add(h float64, v pair) pair {
	return pair{u.x + h*v.x, u.v + h*v.v}
}

// Screen only. Classification below is independent of this integration.
func trace(beta float64) float64 {
	const h = 2 * math.Pi / 1024
	advance := func(u pair) pair {
		for i := range 1024 {
			t := math.Pi/2 + float64(i)*h
			f := func(t float64, u pair) pair {
				return pair{u.v, -(1 + 7*beta/(1+ecc*math.Cos(t))) * u.x}
			}
			a := f(t, u)
			b := f(t+h/2, u.add(h/2, a))
			c := f(t+h/2, u.add(h/2, b))
			d := f(t+h, u.add(h, c))
			u = u.add(h/6, a.add(2, b).add(2, c).add(1, d))
		}
		return u
	}
	return advance(pair{x: 1}).x + advance(pair{v: 1}).v
}

type matrix [2][2]float64

func classify(b int64, hyperbolic bool) (m matrix) {
	a := verticalReturn(b)
	tr := new(big.Int).Add(&a.m[0][0], &a.m[1][1])
	r := new(big.Int).Lsh(&a.err, 1)
	lo, hi := new(big.Int).Sub(tr, r), new(big.Int).Add(tr, r)
	two := new(big.Int).Lsh(scale, 1)
	minusTwo := new(big.Int).Neg(two)
	ok := lo.Cmp(minusTwo) > 0 && hi.Cmp(two) < 0
	if hyperbolic {
		ok = hi.Cmp(minusTwo) < 0 && new(big.Int).Abs(&a.m[0][1]).Cmp(&a.err) > 0
	}
	fmt.Printf("b=%d trace=[%s,%s]/2^%d M12=(%s ± %s)/2^%d\n",
		b, lo, hi, bits, &a.m[0][1], &a.err, bits)
	if !ok {
		fmt.Fprintln(os.Stderr, "return classification failed")
		os.Exit(1)
	}
	for i := range m {
		for j := range m[i] {
			m[i][j], _ = new(big.Rat).SetFrac(&a.m[i][j], scale).Float64()
		}
	}
	fmt.Printf("b=%d trace_center=%.12f M12_center=%.12f\n", b, m[0][0]+m[1][1], m[0][1])
	return m
}

// Positions and time in units of k=1/β, speeds unchanged. At each
// reference period y=z/r=z/k and dy/dθ=ż-e*y.
func (m matrix) advance(u pair) pair {
	v := u.v - ecc*u.x
	x := m[0][0]*u.x + m[0][1]*v
	return pair{x, m[1][0]*u.x + m[1][1]*v + ecc*x}
}

type state [3][6]float64 // xyz, vx vy vz
type masses [3]float64

func (m masses) field(x state) (f state) {
	for i := range x {
		copy(f[i][:3], x[i][3:])
		for j := 0; j < i; j++ {
			var r2 float64
			for a := range 3 {
				d := x[j][a] - x[i][a]
				r2 += d * d
			}
			r3 := r2 * math.Sqrt(r2)
			for a := range 3 {
				d := (x[j][a] - x[i][a]) / r3
				// Round both contributions before addition. Fusing the
				// second multiply-add can break exact mirror cancellation.
				f[i][a+3] += float64(m[j] * d)
				f[j][a+3] -= float64(m[i] * d)
			}
		}
	}
	return f
}

func (x state) add(h float64, y state) state {
	for i := range x {
		for j := range x[i] {
			x[i][j] += h * y[i][j]
		}
	}
	return x
}

func (m masses) step(x *state, h float64) {
	a := m.field(*x)
	b := m.field(x.add(h/2, a))
	c := m.field(x.add(h/2, b))
	d := m.field(x.add(h, c))
	for i := range x {
		for j := range x[i] {
			x[i][j] += h / 6 * (a[i][j] + 2*(b[i][j]+c[i][j]) + d[i][j])
		}
	}
}

// Absolute deviations from the exact specific energy and spin vector.
func (m masses) drift(x state) (float64, float64) {
	var energy float64
	var spin [3]float64
	for i, p := range x {
		for a := range 3 {
			energy += m[i] * p[3+a] * p[3+a] / 2
			j, k := (a+1)%3, (a+2)%3
			spin[a] += m[i] * (p[j]*p[k+3] - p[k]*p[j+3])
		}
		for j := 0; j < i; j++ {
			var r2 float64
			for a := range 3 {
				d := p[a] - x[j][a]
				r2 += d * d
			}
			energy -= m[i] * m[j] / math.Sqrt(r2)
		}
	}
	base := m[0] + m[1]
	return math.Abs(energy/base + 0.18),
		math.Hypot(math.Hypot(spin[0], spin[1]), spin[2]-base) / base
}

type result struct {
	end                          pair
	periods                      int
	peak, mismatch, energy, spin float64
}

func launch(b int64, n int) (masses, state, pair) {
	beta := float64(b) / 1000
	mass := masses{4 * beta, 4 * beta, 1 - beta}
	mu := (1 - beta) / (1 + 7*beta)
	s := math.Ldexp(1, -n)
	v := ecc * (1 - mu*s*s) / (1 + mu*s*s)
	w := 2 * ecc * s / (1 + mu*s*s)
	x := state{{1, 0, 0, v, 1, mu * w}, {-1, 0, 0, -v, -1, mu * w}, {0, 0, 0, 0, 0, -(1 - mu) * w}}
	return mass, x, pair{v: w}
}

func simulate(b int64, n, stepsPerPeriod, horizon int, m matrix) result {
	mass, x, linear := launch(b, n)
	h := 2 * math.Pi / (0.216 * float64(stepsPerPeriod))
	var r result
	for r.periods < horizon {
		for range stepsPerPeriod {
			mass.step(&x, h)
			for a := range 6 {
				if a%3 == 2 {
					if x[0][a] != x[1][a] {
						panic("unequal base heights or vertical speeds")
					}
				} else if x[0][a] != -x[1][a] || x[2][a] != 0 {
					panic("broken in-plane symmetry")
				}
			}
		}
		r.periods++
		linear = m.advance(linear)
		r.end = pair{x[0][2] - x[2][2], x[0][5] - x[2][5]}
		r.peak = math.Max(r.peak, r.end.norm())
		r.mismatch = r.end.add(-1, linear).norm() / linear.norm()
		de, dl := mass.drift(x)
		r.energy, r.spin = math.Max(r.energy, de), math.Max(r.spin, dl)
		if r.end.norm() >= threshold {
			break
		}
	}
	return r
}

func compare(b int64, m matrix, n, horizon int, control bool) (int, bool) {
	_, _, u := launch(b, n)
	predicted := 0
	for predicted < horizon && u.norm() < threshold {
		predicted++
		u = m.advance(u)
	}
	ok := (u.norm() >= threshold) != control
	var coarse result
	for _, count := range []int{16384, 32768} {
		r := simulate(b, n, count, horizon, m)
		if count == 16384 {
			coarse = r
		}
		diff := r.end.add(-1, coarse.end).norm() / r.end.norm()
		fmt.Printf("%d,%d,%d,%d,%d,%.10g,%.10g,%.10g,%.5g,%.5g,%.5g,%.5g\n",
			b, n, count, predicted, r.periods, r.end.x, r.end.v, r.peak, r.mismatch, diff, r.energy, r.spin)
		ok = ok && (r.peak >= threshold) != control && coarse.periods == r.periods &&
			math.Abs(float64(r.periods-predicted)) <= 1 && r.mismatch <= .01 &&
			r.energy <= 1e-7 && r.spin <= 1e-7
	}
	return coarse.periods, ok
}

func main() {
	var unstable, control int64
	low, closest := math.Inf(1), math.Inf(1)
	for b := int64(40); b <= 320; b++ {
		t := trace(float64(b) / 1000)
		if t < low {
			unstable, low = b, t
		}
		if math.Abs(t) < closest {
			control, closest = b, math.Abs(t)
		}
	}
	m, c := classify(unstable, true), classify(control, false)
	t := m[0][0] + m[1][1]
	lambda := (t - math.Sqrt(t*t-4)) / 2
	fmt.Printf("multiplier=%.12f periods_per_bit=%.9f\n", lambda, 1/math.Log2(-lambda))
	fmt.Println("b,n,steps,linear_until,cartesian_until,z_over_k,zdot,peak_norm,relative_mismatch,relative_step_change,max_dE,max_dL")
	longest, pass := 0, true
	for n := 16; n <= 64; n += 8 {
		j, ok := compare(unstable, m, n, limit, false)
		longest, pass = max(longest, j), pass && ok
	}
	if _, ok := compare(control, c, 16, longest, true); !ok || !pass {
		fmt.Fprintln(os.Stderr, "comparison failed")
		os.Exit(1)
	}
}
