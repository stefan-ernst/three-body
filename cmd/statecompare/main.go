// Command statecompare compares a saved forecast with independent Cartesian
// propagation. This empirical cross-check never reads the proof artifact.
package main

import (
	"flag"
	"fmt"
	"io"
	"math"
	"math/big"
	"os"
	"strings"
	"time"

	"github.com/stefan-ernst/three-body/internal/blockrecord"
)

func run(w io.Writer, launch, forecast string) error {
	long := strings.HasPrefix(forecast, "TB1S Cheb.1 ")
	parse := blockrecord.ParseForecast
	if long {
		parse = blockrecord.ParseArc
	}
	f, err := parse(launch, forecast)
	if err != nil {
		return err
	}
	if !long && f.Time.Num().CmpAbs(f.Time.Denom()) > 0 {
		return fmt.Errorf("R16.1 date outside the unit block")
	}
	var initial [18]*big.Rat
	copy(initial[:9], f.Launch.X[:])
	copy(initial[9:], f.Launch.V[:])
	return compare(w, f.Launch.Mass, initial, f.Answer, f.Time, f.P)
}

func compare(w io.Writer, mass [3]*big.Rat, initial, answer [18]*big.Rat, date *big.Rat, p int) error {
	var m [3]float64
	var x, pred state
	for i, v := range mass {
		f, exact := v.Float64()
		if !exact || !(f > 0 && f <= 8) {
			return fmt.Errorf("unsupported mass %d", i)
		}
		m[i] = f
	}
	for i := range x {
		a, ok1 := initial[i].Float64()
		b, ok2 := answer[i].Float64()
		if !ok1 || !ok2 || math.Abs(a) > 8 || math.Abs(b) > 8 {
			return fmt.Errorf("unsupported coordinate %d", i)
		}
		x[i], pred[i] = a, b
	}
	t, exact := date.Float64()
	n, floor := 64, 1e-13
	if t == 8 && p == 32 {
		n, floor = 2048, 1e-12
	} else if math.Abs(t) > 1 {
		return fmt.Errorf("unsupported comparison date")
	}
	if !exact || t/float64(8*n)*float64(8*n) != t || p < 0 || p > 42 {
		return fmt.Errorf("need exactly representable date and half steps, 0 <= p <= 42")
	}
	start := time.Now()
	coarse := solve(m, x, t, n)
	middle := solve(m, x, t, 2*n)
	fine := solve(m, x, t, 4*n)
	elapsed := time.Since(start)
	d1, d2 := distance(coarse, middle), distance(middle, fine)
	err := distance(fine, pred)
	u := d2 + floor
	tol := math.Ldexp(1, -p)
	fmt.Fprintf(w, "T=%s RK4 (%d+%d+%d steps) %s; differences %.9g %.9g\n", date.RatString(), n, 2*n, 4*n, elapsed, d1, d2)
	fmt.Fprintf(w, "Euclidean discrepancy %.9g + estimated uncertainty %.9g; tolerance %.9g\n", err, u, tol)
	if math.IsInf(d1, 0) || math.IsNaN(d1) || !(d2 <= floor || 4*d2 <= d1) || !(err+u <= tol) {
		return fmt.Errorf("numerical comparison failed or unresolved")
	}
	fmt.Fprintln(w, "numerical match (empirical, not proof replay)")
	return nil
}

func main() {
	launch := flag.String("launch", "", "pasted launch record")
	forecast := flag.String("forecast", "", "pasted forecast record")
	flag.Parse()
	if flag.NArg() != 0 || *launch == "" || *forecast == "" {
		flag.Usage()
		os.Exit(2)
	}
	if err := run(os.Stdout, *launch, *forecast); err != nil {
		fmt.Fprintln(os.Stderr, "inconclusive:", err)
		os.Exit(1)
	}
}
