package oneblock

import (
	"context"
	"math/big"
)

const PayloadSize = 16 * (dim*(degree+1) + dim*dim*(jacDegree+1+(order+1)*(order+2)/2) + 18)

// Forecast returns the exact dyadic answer and R16-block §5 payload only
// after all tests pass. The caller supplies the portable record framing.
func Forecast(ctx context.Context, m [3]*big.Rat, state [18]*big.Rat, t *big.Rat, p int) ([18]*big.Rat, []byte, error) {
	var answer [18]*big.Rat
	q, err := prepare(m, state, t, p)
	if err != nil {
		return answer, nil, err
	}
	if err := ctx.Err(); err != nil {
		return answer, nil, err
	}
	c := new(candidate)
	if err := c.expand(q); err != nil {
		return answer, nil, err
	}
	if err := c.readout(q); err != nil {
		return answer, nil, err
	}
	if err := c.kernel(ctx); err != nil {
		return answer, nil, err
	}
	if err := c.check(ctx, q); err != nil {
		return answer, nil, err
	}
	payload := c.pack()
	if err := ctx.Err(); err != nil {
		return answer, nil, err
	}
	for l := range answer {
		answer[l] = new(big.Rat).SetFrac(&c.answer[l], unit)
	}
	return answer, payload, nil
}

func (c *candidate) pack() []byte {
	out := make([]byte, PayloadSize)
	offset := 0
	modulus := pow2(128)
	var z big.Int
	put := func(p line) {
		for n := range p {
			x := &p[n]
			if x.Sign() < 0 {
				x = z.Add(modulus, x)
			}
			x.FillBytes(out[offset : offset+16])
			offset += 16
		}
	}
	for l := range dim {
		put(c.y[l])
	}
	for l := range dim {
		for b := range dim {
			put(c.a[l][b])
		}
	}
	for l := range dim {
		for i := range order + 1 {
			for b := range dim {
				put(c.k[l][i][b])
			}
		}
	}
	put(c.answer[:])
	return out
}
