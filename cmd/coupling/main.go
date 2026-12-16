// Command coupling estimates the escape coefficients by order in gravity.
// Only the exact series has a proved tail bound; this float64 quadrature
// is for comparison, not certification.
package main

import (
	"flag"
	"fmt"
	"math"
	"os"
)

type term struct{ c, d, log2, offset float64 }

func product(x, y []float64, n int) float64 {
	var sum float64
	for i := 0; i <= n; i++ {
		sum += x[i] * y[n-i]
	}
	return sum
}

// From q b' = p q' b for b=q^p. Both free squared lengths are positive.
func power(q, b []float64, p float64, n int) float64 {
	if n == 0 {
		return math.Pow(q[0], p)
	}
	var sum float64
	for i := 1; i <= n; i++ {
		sum += ((p+1)*float64(i) - float64(n)) * q[i] * b[n-i]
	}
	return sum / (float64(n) * q[0])
}

// Taylor coefficients of X=x/(1+t), Y=y/(1+t), their squared lengths,
// and the two inverse powers in the force.
type jet struct{ x, y, xx, rr, invXX, invR3 []float64 }

func newJet(buf []float64, n int, r float64) jet {
	j := jet{buf[:n], buf[n : 2*n], buf[2*n : 3*n], buf[3*n : 4*n], buf[4*n : 5*n], buf[5*n:]}
	j.x[0], j.y[0] = 1+2*r, 1+6*r
	return j
}

func (j jet) force(n int) (float64, float64) {
	j.xx[n] = product(j.x, j.x, n)
	j.rr[n] = j.xx[n] + product(j.y, j.y, n)
	j.invXX[n] = power(j.xx, j.invXX, -1, n)
	j.invR3[n] = power(j.rr, j.invR3, -1.5, n)
	return -j.invXX[n]/4 - product(j.x, j.invR3, n), -3 * product(j.y, j.invR3, n)
}

type panel struct {
	jet
	width, logRatio, halfLog, gap float64
}

func mesh(count, n int) []panel {
	grid := make([]panel, count)
	buf := make([]float64, 6*n*count)
	// r=t/(1+t). Grade both ends, keeping the final midpoint off r=1.
	left := 0.0
	for i := range grid {
		u := float64(i+1) / float64(count)
		right := u * u * (3 - 2*u)
		mid := (left + right) / 2
		p := &grid[i]
		p.jet = newJet(buf[:6*n], n, mid)
		buf = buf[6*n:]
		p.width, p.gap = right-left, 1-mid
		p.halfLog = math.Log1p(p.width / (2 * p.gap))
		if i+1 < count {
			p.logRatio = math.Log1p(p.width / (1 - right))
		}
		left = right
	}
	return grid
}

func expand(count, degree int) []term {
	grid := mesh(count, degree+1)
	end := newJet(make([]float64, 6*(degree+1)), degree+1, 1)
	out := make([]term, degree+1)
	out[0] = term{3, 7, 0, 2}
	for n := 1; n <= degree; n++ {
		// The factor z makes the force for order n depend only on lower
		// orders. No evolving nonlinear state is passed between panels.
		pull, _ := end.force(n - 1)
		var c, d, jx, jy, bias float64
		for _, p := range grid {
			f, g := p.force(n - 1)
			// Integrate (r-s)/(1-s) = 1 - (1-r)/(1-s) exactly
			// for panelwise constant forces up to the midpoint.
			self := p.width/2 - p.gap*p.halfLog
			p.x[n] = c - p.gap*jx + self*f
			p.y[n] = d - p.gap*jy + self*g
			c += p.width * f
			d += p.width * g
			jx += p.logRatio * f
			jy += p.logRatio * g
			// Subtract the limiting force before dividing by the gap.
			bias -= p.width * (1 - p.gap) * (f - pull) / p.gap
		}
		end.x[n], end.y[n] = c, d
		out[n] = term{c, d, -2 * math.Ln2 * pull, 2 * bias}
	}
	return out
}

func evaluate(a []term, z float64) (v term) {
	for i := len(a) - 1; i >= 0; i-- {
		v = term{a[i].c + z*v.c, a[i].d + z*v.d, a[i].log2 + z*v.log2, a[i].offset + z*v.offset}
	}
	return v
}

func main() {
	count := flag.Int("panels", 16384, "graded quadrature panels")
	degree := flag.Int("degree", 12, "highest power of the coupling")
	z := flag.Float64("coupling", 1, "common mass in [0,1]")
	flag.Parse()
	if flag.NArg() != 0 || *degree < 1 || *degree > 128 || *count < 1 ||
		*count > 4000000/(*degree+1) || !(*z >= 0 && *z <= 1) {
		fmt.Fprintln(os.Stderr, "require degree 1..128, panels 1..4000000/(degree+1), coupling 0..1")
		os.Exit(2)
	}
	a := expand(*count, *degree)
	fmt.Println("float64 estimates (uncertified): power c d D A")
	for n, v := range a {
		fmt.Printf("%d %.15g %.15g %.15g %.15g\n", n, v.c, v.d, v.log2, v.offset)
	}
	v := evaluate(a, *z)
	fmt.Printf("sum(%g) %.15g %.15g %.15g %.15g\n", *z, v.c, v.d, v.log2, v.offset)
}
