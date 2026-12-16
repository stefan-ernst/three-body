// Package exact parses rational inputs for the distance evaluators.
package exact

import (
	"fmt"
	"math/big"
	"strings"
)

// Fraction accepts decimal integers and explicit fractions, without floating
// point, implicit bases, or compact exponent notation.
func Fraction(s string) (*big.Rat, error) {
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
