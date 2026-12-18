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
	"time"

	"github.com/stefan-ernst/three-body/internal/blockrecord"
)

func run(w io.Writer, launch, forecast string) error {
	f, err := blockrecord.ParseForecast(launch, forecast)
	if err != nil {
		return err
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
	if !exact || math.Abs(t) > 1 || t/512*512 != t || p < 0 || p > 42 {
		return fmt.Errorf("need exactly representable date and half steps within one block, 0 <= p <= 42")
	}
	start := time.Now()
	coarse := solve(m, x, t, 64)
	middle := solve(m, x, t, 128)
	fine := solve(m, x, t, 256)
	elapsed := time.Since(start)
	d1, d2 := distance(coarse, middle), distance(middle, fine)
	const floor = 1e-13
	err := distance(fine, pred)
	u := d2 + floor
	tol := math.Ldexp(1, -p)
	fmt.Fprintf(w, "T=%s RK4 (64+128+256 steps) %s; differences %.9g %.9g\n", date.RatString(), elapsed, d1, d2)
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
