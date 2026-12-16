// Command parabolic encloses all three mutual distances on the unit-periapsis
// parabolic Lagrange launch. See ThreeBody/DistanceCertificate.lean.
package main

import (
	"flag"
	"fmt"
	"io"
	"math"
	"math/big"
	"os"
	"strings"
)

// Accept decimal integers and explicit fractions, without floating point,
// implicit bases, or compact exponent notation.
func fraction(s string) (*big.Rat, error) {
	a, b, found := strings.Cut(s, "/")
	if !found {
		b = "1"
	}
	n, okN := new(big.Int).SetString(a, 10)
	d, okD := new(big.Int).SetString(b, 10)
	if !okN || !okD || d.Sign() <= 0 {
		return nil, fmt.Errorf("expected an integer or n/d with d > 0, got %q", s)
	}
	return new(big.Rat).SetFrac(n, d), nil
}

// Store all masses over a common denominator, as in Parabolic.Query.
type launch struct {
	a, b, c, d *big.Int
}

func newLaunch(args []string) (launch, error) {
	if len(args) != 3 {
		return launch{}, fmt.Errorf("supply three positive masses after the flags")
	}
	var m [3]*big.Rat
	d := big.NewInt(1)
	for i, arg := range args {
		x, err := fraction(arg)
		if err != nil {
			return launch{}, fmt.Errorf("mass %d: %w", i, err)
		}
		if x.Sign() <= 0 {
			return launch{}, fmt.Errorf("mass %d must be positive", i)
		}
		m[i] = x
		gcd := new(big.Int).GCD(nil, nil, d, x.Denom())
		d.Mul(d.Quo(d, gcd), x.Denom())
	}
	num := func(x *big.Rat) *big.Int {
		v := new(big.Int).Quo(d, x.Denom())
		return v.Mul(v, x.Num())
	}
	return launch{num(m[0]), num(m[1]), num(m[2]), d}, nil
}

// Return floor((r-1)*2^p) and the number of cubic comparisons. The
// upper bound follows from lhs(k) >= k^3. No previous time is queried.
func (m launch) predict(t *big.Rat, p uint) (*big.Int, int) {
	sum := new(big.Int).Add(m.a, m.b)
	sum.Add(sum, m.c)
	rhs := new(big.Int).Mul(t.Num(), t.Num())
	rhs.Mul(rhs, sum).Mul(rhs, big.NewInt(9)).Lsh(rhs, 3*p)
	factor := new(big.Int).Mul(t.Denom(), t.Denom())
	factor.Mul(factor, m.d).Lsh(factor, 1)
	threeQ := new(big.Int).Lsh(big.NewInt(3), p)

	// Nat.log2 0 = 0 in Lean, so the zero-time case also tests one bit.
	steps := (max(1, rhs.BitLen())-1)/3 + 1
	k := new(big.Int)
	var lhs big.Int
	for i := steps - 1; i >= 0; i-- {
		k.SetBit(k, i, 1)
		lhs.Add(k, threeQ)
		lhs.Mul(&lhs, &lhs).Mul(&lhs, k).Mul(&lhs, factor)
		if lhs.Cmp(rhs) > 0 {
			k.SetBit(k, i, 0)
		}
	}
	return k, steps
}

func run(w io.Writer, args []string, time string, bits uint, lean bool) error {
	if bits > math.MaxInt/4 {
		return fmt.Errorf("precision too large for machine indices")
	}
	m, err := newLaunch(args)
	if err != nil {
		return err
	}
	t, err := fraction(time)
	if err != nil {
		return fmt.Errorf("time: %w", err)
	}
	k, steps := m.predict(t, bits)
	q := new(big.Int).Lsh(big.NewInt(1), bits)
	lo := new(big.Int).Add(q, k)
	hi := new(big.Int).Add(lo, big.NewInt(1))
	if !lean {
		_, err = fmt.Fprintf(w, "[%s/%s, %s/%s)\nwidth = 2^(-%d); comparisons = %d\n", lo, q, hi, q, bits, steps)
		return err
	}
	// Emit only canonical integer literals. The proof checks the actual
	// endpoints and agreement with Lean's search without rerunning it.
	_, err = fmt.Fprintf(w, `import ThreeBody.DistanceCertificate
open ThreeBody.Parabolic
def request : Query := ⟨%s, %s, %s, %s, %s, %s, %d⟩
def offset : Nat := %s
def lo : Nat := %s
def hi : Nat := %s
def den : Nat := %s
theorem verified :
    request.DistanceIn ((lo : ℝ) / den) ((hi : ℝ) / den) ∧ request.answer = offset :=
  request.verify offset lo hi den (by decide +kernel)
#print axioms verified
`, m.a, m.b, m.c, m.d, t.Num(), t.Denom(), bits, k, lo, hi, q)
	return err
}

func main() {
	time := flag.String("time", "", "physical time as an integer or fraction (required)")
	bits := flag.Uint("bits", 64, "fractional bits of absolute interval width")
	lean := flag.Bool("lean", false, "emit a Lean certificate instead of the interval")
	flag.Usage = func() {
		fmt.Fprintln(os.Stderr, "Usage: parabolic -time T [-bits p] [-lean] m0 m1 m2")
		flag.PrintDefaults()
	}
	flag.Parse()
	if err := run(os.Stdout, flag.Args(), *time, *bits, *lean); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
