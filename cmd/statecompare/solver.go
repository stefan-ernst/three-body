package main

import "math"

// Independent numerical comparison: Newton's equations in physical
// Cartesian coordinates. No lifted variables, polynomial or certificate.
type state [18]float64

func field(m [3]float64, x state) (dx state) {
	copy(dx[:9], x[9:])
	for i := range 3 {
		for j := range 3 {
			if i == j {
				continue
			}
			var d [3]float64
			var r2 float64
			for k := range 3 {
				d[k] = x[3*j+k] - x[3*i+k]
				r2 += d[k] * d[k]
			}
			a := m[j] / (r2 * math.Sqrt(r2))
			for k := range 3 {
				dx[9+3*i+k] += a * d[k]
			}
		}
	}
	return
}

func offset(x, dx state, h float64) state {
	for i := range x {
		x[i] += h * dx[i]
	}
	return x
}

func solve(m [3]float64, x state, t float64, n int) state {
	h := t / float64(n)
	for range n {
		k1 := field(m, x)
		k2 := field(m, offset(x, k1, h/2))
		k3 := field(m, offset(x, k2, h/2))
		k4 := field(m, offset(x, k3, h))
		for i := range x {
			x[i] += h * (k1[i] + 2*k2[i] + 2*k3[i] + k4[i]) / 6
		}
	}
	return x
}

func distance(x, y state) float64 {
	var d float64
	for i := range x {
		d = math.Hypot(d, x[i]-y[i])
	}
	return d
}
