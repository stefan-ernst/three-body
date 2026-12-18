package oneblock

import (
	"math/big"

	"github.com/stefan-ernst/three-body/internal/blockrecord"
)

// Header describes the fixed R16-block trial. Y and A count powers,
// including the constant; K is the total degree.
func Header() blockrecord.Header {
	inv := func(n uint) *big.Rat { return new(big.Rat).SetFrac(big.NewInt(1), pow2(n)) }
	return blockrecord.Header{
		Y: degree + 1, A: jacDegree + 1, K: order, Bits: bits,
		R: inv(46), Delta: inv(bits), M: big.NewRat(1<<17, 1), Eps: inv(3), B: inv(66),
	}
}
