package oneblock

import (
	"context"
	"math/big"
)

const PayloadSize = 16 * (dim*(degree+1) + dim*dim*(jacDegree+1+(order+1)*(order+2)/2) + 18)

// Forecast returns the exact dyadic answer and R16-block §5 payload only
// after all tests pass. The caller supplies the portable record framing.
func Forecast(ctx context.Context, m [3]*big.Rat, state [18]*big.Rat, t *big.Rat, p int) ([18]*big.Rat, []byte, error) {
	c, err := checked(ctx, m, state, t, p)
	if err != nil {
		return [18]*big.Rat{}, nil, err
	}
	payload := c.pack()
	if err := ctx.Err(); err != nil {
		return [18]*big.Rat{}, nil, err
	}
	return c.values(), payload, nil
}

// Eighths addresses one checked positive-time block, retaining the payload
// for T=1. All other queries share its launch, sign, precision and budget.
func Eighths(ctx context.Context, m [3]*big.Rat, state [18]*big.Rat, p int) ([8][18]*big.Rat, []byte, error) {
	var rows [8][18]*big.Rat
	c, err := checked(ctx, m, state, big.NewRat(1, 1), p)
	if err != nil {
		return rows, nil, err
	}
	rows[7] = c.values()
	payload := c.pack()
	for j := range 7 {
		q := &query{t: big.NewRat(int64(j+1), 8), p: uint(p)}
		if err := c.readout(q); err != nil {
			return rows, nil, err
		}
		if err := c.checkRounding(q); err != nil {
			return rows, nil, err
		}
		rows[j] = c.values()
	}
	return rows, payload, ctx.Err()
}

func checked(ctx context.Context, m [3]*big.Rat, state [18]*big.Rat, t *big.Rat, p int) (*candidate, error) {
	q, err := prepare(m, state, t, p)
	if err != nil {
		return nil, err
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	c := new(candidate)
	if err := c.expand(q); err != nil {
		return nil, err
	}
	if err := c.readout(q); err != nil {
		return nil, err
	}
	if err := c.kernel(ctx); err != nil {
		return nil, err
	}
	if err := c.check(ctx, q); err != nil {
		return nil, err
	}
	return c, nil
}

func (c *candidate) values() [18]*big.Rat {
	var answer [18]*big.Rat
	for l := range answer {
		answer[l] = new(big.Rat).SetFrac(&c.answer[l], unit)
	}
	return answer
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
