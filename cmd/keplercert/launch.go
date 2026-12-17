package main

import (
	"fmt"
	"math"
	"math/big"
	"math/bits"

	"github.com/stefan-ernst/three-body/internal/exact"
)

// Replay takes the request from the caller, never from the candidate.
type request struct {
	Mode  string `json:"mode"`
	Time  string `json:"time"`
	Bits  int    `json:"bits"`
	Gap   string `json:"gap,omitempty"`
	Speed string `json:"speed,omitempty"`
	P     string `json:"p,omitempty"`
	Q     string `json:"q,omitempty"`
	A     string `json:"a,omitempty"`
	Nu    string `json:"nu,omitempty"`
}

type problem struct {
	request
	p, q, a *big.Rat
	// The scalar target is exact. In the launch family p=0, t>=0 and
	// M² is exact even when the frequency is irrational.
	target, targetSq        *big.Rat
	tide, residualFactor    *big.Rat
	work, reduction, output int
}

// From SpatialTidalExample.sites(d+2), velocities(s), and
// SpatialTidalWitness.sample: L=2, w=1, v=4, j=3/8, minimum=9/256.
func (z *problem) launch(t, d, s *big.Rat) error {
	if t.Sign() < 0 || d.Cmp(rat(1, 1)) < 0 {
		return fmt.Errorf("launch requires time >= 0 and gap >= 1")
	}
	// Outward speed 5, surplus 25-6/d >= 19 > 4².
	// Spin s >= j + 6/(8d²). Binding requires
	// 1 - s²/2 > sqrt(2)/(4d²); check the positive sides squared.
	d2 := sq(d)
	if s.Cmp(add(rat(3, 8), div(rat(3, 4), d2))) < 0 {
		return fmt.Errorf("launch fails spin margin")
	}
	margin := mul(sub(rat(2, 1), sq(s)), d2)
	if margin.Sign() <= 0 || sq(margin).Cmp(rat(1, 2)) <= 0 {
		return fmt.Errorf("launch fails binding margin")
	}
	k2 := sub(rat(4, 1), sq(s))
	z.p = rat(0, 1)
	z.q = sub(rat(1, 1), mul(k2, rat(1, 2)))
	z.a = div(rat(2, 1), k2)
	z.targetSq = mul(k2, sq(mul(mul(k2, rat(1, 2)), t)))
	if z.Mode == "cubic" {
		// Cubic.certify and Cubic.replay_budget, with gm=2.
		if d.Cmp(rat(8, 1)) < 0 {
			return fmt.Errorf("cubic budget requires gap >= 8")
		}
		z.tide = div(add(rat(256, 1), mul(rat(117504, 1), t)), mul(d2, d))
	} else {
		// Survivor.Launch.certify, using the actual trial angle.
		z.tide = div(add(rat(8, 1), mul(rat(55296, 1), t)), d2)
	}
	z.residualFactor = rat(16, 1)
	return nil
}

func prepare(r request) (problem, error) {
	var z problem
	if r.Bits < 0 || r.Bits > math.MaxInt/8 {
		return z, fmt.Errorf("invalid precision")
	}
	fields := []*string{&r.Time}
	switch r.Mode {
	case "survivor", "cubic":
		if r.P != "" || r.Q != "" || r.A != "" || r.Nu != "" {
			return z, fmt.Errorf("use -scalar for prescribed ellipse parameters")
		}
		if r.Gap == "" {
			r.Gap = "4294967296"
		}
		if r.Speed == "" {
			r.Speed = "6/5"
		}
		fields = append(fields, &r.Gap, &r.Speed)
	case "scalar":
		if r.Gap != "" || r.Speed != "" {
			return z, fmt.Errorf("scalar mode has no gap or speed")
		}
		fields = append(fields, &r.P, &r.Q, &r.A, &r.Nu)
	default:
		return z, fmt.Errorf("unknown mode")
	}
	values := make([]*big.Rat, len(fields))
	for i, f := range fields {
		x, err := exact.Fraction(*f)
		if err != nil {
			return z, err
		}
		*f, values[i] = x.RatString(), x
	}
	z.request = r
	t := values[0]
	if r.Mode != "scalar" {
		if err := z.launch(t, values[1], values[2]); err != nil {
			return z, err
		}
	} else {
		z.p, z.q, z.a = values[1], values[2], values[3]
		nu := values[4]
		if z.a.Sign() <= 0 || nu.Sign() <= 0 {
			return z, fmt.Errorf("scalar a and nu must be positive")
		}
		z.target = sub(mul(nu, t), z.p)
		z.tide = rat(0, 1)
		// mean' >= 1/4; |radius'| <= 3a/4.
		z.residualFactor = mul(rat(3, 1), z.a)
	}
	if add(sq(z.p), sq(z.q)).Cmp(rat(9, 16)) > 0 {
		return z, fmt.Errorf("eccentricity exceeds 3/4")
	}
	// Reject impossible precision before allocating the requested grid.
	tidalWidth := mul(rat(2, 1), z.tide)
	if tidalWidth.Sign() > 0 && (tidalWidth.Num().BitLen()+r.Bits > tidalWidth.Denom().BitLen() ||
		new(big.Int).Lsh(tidalWidth.Num(), uint(r.Bits)).Cmp(tidalWidth.Denom()) > 0) {
		return z, fmt.Errorf("tidal width exceeds tolerance at %d bits", r.Bits)
	}
	// Use the remaining width, not just the requested tolerance, to
	// choose the grids. The checker still tests the final rounded width.
	slack := sub(dyad(big.NewInt(1), r.Bits), tidalWidth)
	widthBits := r.Bits // At equality only an exact fit can succeed.
	if slack.Sign() > 0 {
		widthBits = slack.Denom().BitLen() - slack.Num().BitLen() + 1
	}
	z.output = widthBits + 8
	z.work = widthBits + magnitude(z.a) + 32
	height := 0
	if z.target != nil {
		height = magnitude(z.target)
	} else {
		height = (magnitude(z.targetSq) + 1) / 2
	}
	z.reduction = z.work + height + bits.Len(uint(z.work+height)) + 8
	return z, nil
}

// Upper bound on log2(max(1, |x|)).
func magnitude(x *big.Rat) int {
	return max(0, x.Num().BitLen()-x.Denom().BitLen()+1)
}

func (z problem) mean(n int) interval {
	if z.target != nil {
		return point(z.target)
	}
	return root(z.targetSq, n)
}
