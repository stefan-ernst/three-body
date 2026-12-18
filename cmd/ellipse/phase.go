package main

import (
	"fmt"
	"math/big"
)

// Components are integers in units of 2^-w. All quotients truncate
// towards zero, including for negative dates.
type pair struct{ x, y *big.Int }

func grid(w int) *big.Int        { return new(big.Int).Lsh(big.NewInt(1), uint(w)) }
func mul(a, b *big.Int) *big.Int { return new(big.Int).Mul(a, b) }

// exp(i*a/b) for |a| <= b. Backwards Horner keeps the word length
// bounded independently of the factorial in the exact polynomial.
func turn(a, b *big.Int, w int) pair {
	scale := grid(w)
	x, y := scale, new(big.Int)
	for k := w + 1; k > 0; k-- {
		d := mul(b, big.NewInt(int64(k)))
		u, v := mul(a, y), mul(a, x)
		x, y = new(big.Int).Sub(scale, u.Quo(u, d)), v.Quo(v, d)
	}
	return pair{x, y}
}

func (z pair) times(v pair, scale *big.Int) pair {
	x := new(big.Int).Sub(mul(z.x, v.x), mul(z.y, v.y))
	y := new(big.Int).Add(mul(z.x, v.y), mul(z.y, v.x))
	return pair{x.Quo(x, scale), y.Quo(y, scale)}
}

func (q query) ladder(visit func(int, row) error) (pair, error) {
	scale := grid(q.precision)
	z := turn(q.time.Num(), mul(q.time.Denom(), grid(q.depth)), q.precision)
	for j := 0; j <= q.depth; j++ {
		if j > 0 {
			z = z.times(z, scale)
		}
		if err := visit(j, row{z.x.String(), z.y.String()}); err != nil {
			return pair{}, err
		}
	}
	// Inversion only needs p+32 digits after the binary point.
	d := grid(q.precision - (q.p + 32))
	return pair{new(big.Int).Quo(z.x, d), new(big.Int).Quo(z.y, d)}, nil
}

// Given the mean phase u and a candidate sine s, evaluate u exp(i*3s/5).
func (q query) inverse(u pair, s *big.Int) pair {
	w := q.p + 32
	a, b := mul(big.NewInt(3), s), mul(big.NewInt(5), grid(w))
	return u.times(turn(a, b, w), grid(w))
}

func (q query) build() certificate {
	c := certificate{Time: q.time.RatString(), Bits: q.p, Rows: make([]row, q.depth+1)}
	u, _ := q.ladder(func(j int, r row) error {
		c.Rows[j] = r
		return nil
	})
	w := q.p + 32
	hi := grid(w)
	lo := new(big.Int).Neg(hi)
	s := new(big.Int)
	for range 2 * w {
		s = q.inverse(u, s).y
		if s.Cmp(hi) > 0 {
			s = hi
		} else if s.Cmp(lo) < 0 {
			s = lo
		}
	}
	c.Sine = s.String()
	return c
}

func (q query) verify(c certificate) (answer, error) {
	if c.Time != q.time.RatString() || c.Bits != q.p || len(c.Rows) != q.depth+1 {
		return answer{}, fmt.Errorf("query or depth mismatch")
	}
	u, err := q.ladder(func(j int, r row) error {
		if c.Rows[j] != r {
			return fmt.Errorf("incorrect rotation at level %d", j)
		}
		return nil
	})
	if err != nil {
		return answer{}, err
	}
	scale := grid(q.p + 32)
	s, ok := new(big.Int).SetString(c.Sine, 10)
	if !ok || s.String() != c.Sine || s.CmpAbs(scale) > 0 {
		return answer{}, fmt.Errorf("invalid sine")
	}
	z := q.inverse(u, s)
	if new(big.Int).Sub(s, z.y).CmpAbs(big.NewInt(4096)) > 0 {
		return answer{}, fmt.Errorf("inverse phase residual too large")
	}
	// Position (cos E - 3/5, 4 sin E/5); velocity (-sin E, 4 cos E/5)/r.
	five := mul(big.NewInt(5), scale)
	r := new(big.Int).Sub(five, mul(big.NewInt(3), z.x))
	if r.Sign() <= 0 {
		return answer{}, fmt.Errorf("nonpositive radius")
	}
	symmetric := func(x, y, d *big.Int) [3][3]string {
		a, b := new(big.Rat).SetFrac(x, d), new(big.Rat).SetFrac(y, d)
		return [3][3]string{
			{new(big.Rat).Neg(a).RatString(), new(big.Rat).Neg(b).RatString(), "0"},
			{"0", "0", "0"},
			{a.RatString(), b.RatString(), "0"},
		}
	}
	position := symmetric(new(big.Int).Sub(mul(big.NewInt(5), z.x), mul(big.NewInt(3), scale)),
		mul(big.NewInt(4), z.y), five)
	velocity := symmetric(mul(big.NewInt(-5), z.y), mul(big.NewInt(4), z.x), r)
	return answer{c.Time, c.Bits, position, velocity}, nil
}
