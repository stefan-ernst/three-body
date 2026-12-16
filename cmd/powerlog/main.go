// Command powerlog expands both gravity and the velocity split at the
// common free speed 5. No time steps or quadrature points are used.
package main

import (
	"flag"
	"fmt"
	"math"
	"os"
)

// In order n store exp(-j*s) s^k, 0 <= k <= j <= n, s=log(1+5t).
type poly [][]float64

func zero(n int) poly {
	p := make(poly, n+1)
	buf := make([]float64, (n+1)*(n+2)/2)
	for j := range p {
		p[j], buf = buf[:j+1], buf[j+1:]
	}
	return p
}

func (p poly) add(a float64, q poly) {
	for j, row := range q {
		for k, v := range row {
			p[j][k] += a * v
		}
	}
}

func (p poly) product(a float64, q, r poly) {
	for i, row := range q {
		for k, x := range row {
			if x == 0 {
				continue
			}
			for j, col := range r {
				dst := p[i+j][k:]
				for l, y := range col {
					dst[l] += (a * x) * y
				}
			}
		}
	}
}

type series []poly

func mul(x, y series, n int) poly {
	p := zero(n)
	for i := 0; i <= n; i++ {
		p.product(1, x[i], y[n-i])
	}
	return p
}

// Coefficient n of b=q^a from q b'=a q' b in the embedding variable.
func power(q, b series, a float64, n int) poly {
	p := zero(n)
	c := q[0][0][0]
	if n == 0 {
		p[0][0] = math.Pow(c, a)
		return p
	}
	for i := 1; i <= n; i++ {
		p.product(((a+1)*float64(i)-float64(n))/(float64(n)*c), q[i], b[n-i])
	}
	return p
}

// Solve B'=exp(-s)g/25, Q'+Q=B, B(0)=v/5, Q(0)=0.
// On row j these are triangular polynomial systems, except for the
// resonance j=1 in the second solve, which raises the log degree.
func solve(g poly, v float64) poly {
	q := zero(len(g))
	q[0][0] = v / 5
	for i, row := range g {
		j := i + 1
		b := q[j]
		for k := i; k >= 0; k-- {
			b[k] = (float64(k+1)*b[k+1] - row[k]/25) / float64(j)
		}
		q[0][0] -= b[0]
		if j == 1 {
			b[0], b[1] = 0, b[0]
		} else {
			for k := i; k >= 0; k-- {
				b[k] = (float64(k+1)*b[k+1] - b[k]) / float64(i)
			}
		}
	}
	for j, row := range q {
		if j != 1 {
			q[1][0] -= row[0]
		}
	}
	return q
}

func expand(degree int) (series, series) {
	newSeries := func() series { return make(series, degree+1) }
	x, y, xx, rr, a, b := newSeries(), newSeries(), newSeries(), newSeries(), newSeries(), newSeries()
	x[0], y[0] = poly{{1}}, poly{{1}}
	for n := 0; n < degree; n++ {
		xx[n], rr[n] = mul(x, x, n), mul(y, y, n)
		rr[n].add(1, xx[n])
		a[n], b[n] = power(xx, a, -1, n), power(rr, b, -1.5, n)
		f, g := zero(n), zero(n)
		f.add(-.25, a[n])
		f.add(-1, mul(x, b, n))
		g.add(-3, mul(y, b, n))
		split := 0.0
		if n == 0 {
			split = 2
		}
		x[n+1], y[n+1] = solve(f, -split), solve(g, split)
	}
	return x, y
}

type data struct{ c, d, doubling, offset float64 }

func scatter(x, y series) data {
	var u, v, h, l float64
	for n := len(x) - 1; n >= 0; n-- {
		u += x[n][0][0]
		v += y[n][0][0]
		if n > 0 {
			h += x[n][1][0]
			l += x[n][1][1]
		}
	}
	return data{5 * u, 5 * v, 2 * l * math.Ln2, 2 * (u + h + l*math.Log(5))}
}

func (p poly) eval(s, u float64) float64 {
	var q float64
	for j := len(p) - 1; j >= 0; j-- {
		var row float64
		for k := j; k >= 0; k-- {
			row = row*s + p[j][k]
		}
		q = q/u + row
	}
	return q
}

func position(x series, t float64) float64 {
	s, u := math.Log1p(5*t), 1+5*t
	var sum float64
	for n := len(x) - 1; n >= 0; n-- {
		sum += x[n].eval(s, u)
	}
	return u * sum
}

func main() {
	n := flag.Int("degree", 24, "highest embedding order (1..128)")
	method := flag.String("method", "direct", "coefficient products: direct or fft")
	t := flag.Float64("time", 1, "physical time")
	flag.Parse()
	if flag.NArg() != 0 || *n < 1 || *n > 128 || !(*t >= 0 && *t <= 1e300) ||
		(*method != "direct" && *method != "fft") {
		fmt.Fprintln(os.Stderr, "require degree 1..128, time 0..1e300, method direct or fft")
		os.Exit(2)
	}
	build := expand
	if *method == "fft" {
		build = expandFFT
	}
	x, y := build(*n)
	fmt.Println("float64 estimates (uncertified): degree c d D A base")
	for k := 1; k <= *n; k++ {
		d := scatter(x[:k+1], y[:k+1])
		fmt.Printf("%d %.17g %.17g %.17g %.17g %.17g\n", k, d.c, d.d, d.doubling, d.offset,
			2*position(x[:k+1], *t))
	}
}
