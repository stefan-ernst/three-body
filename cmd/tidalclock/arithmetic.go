package main

import "math/big"

// Non-mutating rational operations. Only floorGrid and the complex
// squaring loop discard bits; see research/R7-tide.md §5.
type number = *big.Rat

func q(n int64) number       { return big.NewRat(n, 1) }
func add(x, y number) number { return new(big.Rat).Add(x, y) }
func sub(x, y number) number { return new(big.Rat).Sub(x, y) }
func mul(x, y number) number { return new(big.Rat).Mul(x, y) }
func div(x, y number) number { return new(big.Rat).Quo(x, y) }
func sq(x number) number     { return mul(x, x) }
func pow2(b int) *big.Int    { return new(big.Int).Lsh(big.NewInt(1), uint(b)) }
func integer(x number) *big.Int {
	return new(big.Int).Div(x.Num(), x.Denom())
}

func floorGrid(x number, b int) number {
	z := new(big.Int).Lsh(x.Num(), uint(b))
	return new(big.Rat).SetFrac(z.Div(z, x.Denom()), pow2(b))
}

// Start with 1+iφ/2^m. Repeated squaring works at the exact physical
// angle, including dates too large to preserve the shift in a float.
func rotate(phi number, bits int) (number, number) {
	m := 8*bits + 16
	w := uint(2 * m)
	x := pow2(2 * m)
	y := integer(mul(phi, new(big.Rat).SetInt(pow2(m))))
	for range m {
		xx := new(big.Int).Mul(x, x)
		yy := new(big.Int).Mul(y, y)
		xy := new(big.Int).Mul(x, y)
		x = xx.Sub(xx, yy).Rsh(xx, w)
		y = xy.Rsh(xy, w-1)
	}
	return new(big.Rat).SetFrac(x, pow2(2*m)), new(big.Rat).SetFrac(y, pow2(2*m))
}

// log(x) = k log 2 + 2 atanh((u-1)/(u+1)), 1 <= u=x/2^k < 2.
func logarithm(x number, bits int) number {
	k := integer(x).BitLen() - 1
	u := div(x, new(big.Rat).SetInt(pow2(k)))
	short := func(u number) number {
		z := div(sub(u, q(1)), add(u, q(1)))
		z2 := sq(z)
		sum := q(0)
		for j := range bits + 10 {
			sum = add(sum, floorGrid(div(z, q(int64(2*j+1))), 3*bits))
			z = floorGrid(mul(z, z2), 3*bits)
		}
		return mul(q(2), sum)
	}
	return add(short(u), mul(q(int64(k)), short(q(2))))
}
