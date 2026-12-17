package main

import (
	"fmt"
	"math/big"
)

type certificate struct {
	Query     request `json:"query"`
	Turns     string  `json:"turns"`
	Angle     string  `json:"angle"`
	AngleBits int     `json:"angle_bits"`
	PiBits    int     `json:"pi_bits"`
	Residual  string  `json:"residual_upper"`
	Tide      string  `json:"tidal_radius"`
	Lo        string  `json:"lo"`
	Hi        string  `json:"hi"`
	Bits      int     `json:"endpoint_bits"`
}

// certify only needs an arbitrary trial. Recompute the reduction, sine and
// cosine at extra precision, without calling the search or trusting its bracket.
func (z problem) certify(u trial) (certificate, error) {
	var c certificate
	if new(big.Int).Abs(u.x).Cmp(pow2(z.work+2)) > 0 {
		return c, fmt.Errorf("reduced trial outside [-4,4]")
	}
	const extra = 16
	piBits := z.reduction + extra
	m := z.mean(piBits).minus(twoPi(piBits).scale(new(big.Rat).SetInt(u.turns)))
	x := dyad(u.x, z.work)
	s, cos := sincos(new(big.Int).Lsh(u.x, extra), z.work+extra)
	f := point(x).minus(cos.scale(z.p)).minus(s.scale(z.q)).minus(m)
	// Round the absolute residual up before charging it to the radius.
	rho := dyad(ceil(f.absMax(), z.work), z.work)
	if rho.Cmp(dyad(big.NewInt(1), z.Bits+2)) > 0 {
		return c, fmt.Errorf("trial residual too large for phase tolerance")
	}
	err := add(z.tide, mul(z.residualFactor, rho))
	value := point(rat(1, 1)).plus(s.scale(z.p)).minus(cos.scale(z.q)).scale(z.a)
	l, h := floor(sub(value.lo, err), z.output), ceil(add(value.hi, err), z.output)
	if l.Cmp(h) > 0 || new(big.Int).Sub(h, l).Cmp(pow2(z.output-z.Bits)) > 0 {
		return c, fmt.Errorf("rounded width exceeds 2^(-%d): residual %s, tidal radius %s",
			z.Bits, rho.RatString(), z.tide.RatString())
	}
	return certificate{
		Query: z.request, Turns: u.turns.String(), Angle: u.x.String(),
		AngleBits: z.work, PiBits: piBits, Residual: rho.RatString(), Tide: z.tide.RatString(),
		Lo: l.String(), Hi: h.String(), Bits: z.output,
	}, nil
}

func (z problem) replay(c certificate) error {
	if c.Query != z.request || c.AngleBits != z.work {
		return fmt.Errorf("certificate for a different query or angle grid")
	}
	k, okK := new(big.Int).SetString(c.Turns, 10)
	x, okX := new(big.Int).SetString(c.Angle, 10)
	if !okK || !okX {
		return fmt.Errorf("invalid trial integers")
	}
	want, err := z.certify(trial{k, x})
	if err != nil {
		return err
	}
	if want != c {
		return fmt.Errorf("certificate differs from recomputed bounds")
	}
	return nil
}
