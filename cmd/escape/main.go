// Command escape bounds the base of a changing isosceles triangle directly
// from its launch. It fails if the envelope cannot certify the requested width.
package main

import (
	"flag"
	"fmt"
	"io"
	"math"
	"math/big"
	"os"

	"github.com/stefan-ernst/three-body/internal/exact"
)

// Use two guard bits for outward rounding. Lean independently computes both
// endpoints from the integer inputs, using a common denominator.
func bound(m, t *big.Rat, bits uint) (lo, hi, scale *big.Int) {
	coast := new(big.Rat).Mul(big.NewRat(6, 1), t)
	coast.Add(coast, big.NewRat(2, 1))
	loss := new(big.Rat).Mul(t, t)
	loss.Mul(loss, m).Quo(loss, new(big.Rat).Add(big.NewRat(1, 1), t))
	lower := new(big.Rat).Sub(coast, new(big.Rat).Mul(loss, big.NewRat(4, 1)))
	upper := new(big.Rat).Sub(coast, new(big.Rat).Quo(loss, big.NewRat(36, 1)))

	scale = new(big.Int).Lsh(big.NewInt(4), bits)
	floor := func(x *big.Rat) *big.Int {
		n := new(big.Int).Mul(x.Num(), scale)
		return n.Div(n, x.Denom())
	}
	// big.Int.Div rounds toward minus infinity: ceil(x) = -floor(-x).
	hi = floor(upper.Neg(upper))
	return floor(lower), hi.Neg(hi), scale
}

func run(w io.Writer, args []string, time string, bits uint, lean bool) error {
	if len(args) != 1 || bits > math.MaxInt/4 {
		return fmt.Errorf("supply one common mass and a precision that fits machine indices")
	}
	m, err := exact.Fraction(args[0])
	if err != nil || m.Sign() <= 0 || m.Cmp(big.NewRat(1, 1)) > 0 {
		return fmt.Errorf("expected rational mass 0 < m ≤ 1")
	}
	t, err := exact.Fraction(time)
	if err != nil || t.Sign() < 0 {
		return fmt.Errorf("expected rational time ≥ 0")
	}
	lo, hi, scale := bound(m, t, bits)
	width := new(big.Int).Sub(hi, lo)
	if width.Cmp(big.NewInt(4)) > 0 {
		return fmt.Errorf("envelope too wide: %s/%s exceeds 2^(-%d)", width, scale, bits)
	}
	if !lean {
		_, err = fmt.Fprintf(w, "[%s/%s, %s/%s]\nwidth = %s/%s\n", lo, scale, hi, scale, width, scale)
		return err
	}
	_, err = fmt.Fprintf(w, `import ThreeBody.EscapeCertificate
open ThreeBody.Escape
def request : Query := ⟨%s, %s, %s, %s, %d⟩
def lo : Nat := %s
def hi : Nat := %s
def den : Nat := %s
theorem verified :
    request.Encloses ((lo : ℝ) / den) ((hi : ℝ) / den) ∧
    (hi : ℝ) / den - lo / den ≤ (2^request.p : ℝ)⁻¹ :=
  request.verify lo hi den (by decide +kernel)
#print axioms verified
`, m.Num(), m.Denom(), t.Num(), t.Denom(), bits, lo, hi, scale)
	return err
}

func main() {
	time := flag.String("time", "", "nonnegative physical time (integer or fraction)")
	bits := flag.Uint("bits", 64, "fractional bits of absolute interval width")
	lean := flag.Bool("lean", false, "emit a Lean certificate instead of the interval")
	flag.Usage = func() {
		fmt.Fprintln(os.Stderr, "Usage: escape -time T [-bits p] [-lean] common-mass")
		flag.PrintDefaults()
	}
	flag.Parse()
	if err := run(os.Stdout, flag.Args(), *time, *bits, *lean); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
