package main

import (
	"math"

	"gonum.org/v1/gonum/dsp/fourier"
)

// Pack exp(-js)s^k at (j-k)*m+k. The last required force has order
// degree-1, so neither digit can reach m in any product contributing
// to that order or earlier. Choose a smooth length for FFTPACK.
type grid struct {
	m    int
	fft  *fourier.FFT
	work []float64
}

func newGrid(degree int) grid {
	for m := degree; ; m++ {
		n := m
		for _, p := range []int{2, 3, 5} {
			for n%p == 0 {
				n /= p
			}
		}
		if n == 1 {
			return grid{m, fourier.NewFFT(m * m), make([]float64, m*m)}
		}
	}
}

func (g grid) encode(p poly) []complex128 {
	clear(g.work)
	for j, row := range p {
		for k, v := range row {
			g.work[(j-k)*g.m+k] = v
		}
	}
	return g.fft.Coefficients(nil, g.work)
}

func (g grid) decode(f []complex128, n int) poly {
	g.fft.Sequence(g.work, f)
	p := zero(n)
	for j, row := range p {
		for k := range row {
			row[k] = g.work[(j-k)*g.m+k] / float64(len(g.work))
		}
	}
	return p
}

// Keep the entire force calculation in frequency space. Only the
// triangular differential solves require individual power-log slots.
func expandFFT(degree int) (series, series) {
	grid := newGrid(degree)
	x, y := make(series, degree+1), make(series, degree+1)
	x[0], y[0] = poly{{1}}, poly{{1}}
	type order struct{ x, y, xx, rr, a, b []complex128 }
	history := make([]order, degree)
	f, g := make([]complex128, len(grid.work)/2+1), make([]complex128, len(grid.work)/2+1)
	for n := range history {
		h := &history[n]
		h.x, h.y = grid.encode(x[n]), grid.encode(y[n])
		h.xx, h.rr = make([]complex128, len(f)), make([]complex128, len(f))
		h.a, h.b = make([]complex128, len(f)), make([]complex128, len(f))
		for i := 0; i <= n; i++ {
			u, v := &history[i], &history[n-i]
			for k := range f {
				h.xx[k] += u.x[k] * v.x[k]
				h.rr[k] += u.y[k] * v.y[k]
			}
		}
		for k := range f {
			h.rr[k] += h.xx[k]
		}
		// q b' = alpha q' b, with (q0,alpha)=(1,-1),(2,-3/2).
		split := 0.0
		if n == 0 {
			split = 2
			for k := range f {
				h.a[k], h.b[k] = 1, .5/math.Sqrt2
			}
		}
		for i := 1; i <= n; i++ {
			u, v := &history[i], &history[n-i]
			scale := complex(-.5-.25*float64(i)/float64(n), 0)
			for k := range f {
				h.a[k] -= u.xx[k] * v.a[k]
				h.b[k] += scale * u.rr[k] * v.b[k]
			}
		}
		for k := range f {
			f[k], g[k] = -.25*h.a[k], 0
		}
		for i := 0; i <= n; i++ {
			u, v := &history[i], &history[n-i]
			for k := range f {
				f[k] -= u.x[k] * v.b[k]
				g[k] -= 3 * u.y[k] * v.b[k]
			}
		}
		x[n+1], y[n+1] = solve(grid.decode(f, n), -split), solve(grid.decode(g, n), split)
	}
	return x, y
}
