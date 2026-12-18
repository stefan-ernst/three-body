package oneblock

import (
	"context"
	"math/big"
	"strings"
	"testing"
)

// Synthetic data for local algebra checks, not a forecast fixture.
func input() ([3]*big.Rat, [18]*big.Rat) {
	var state [18]*big.Rat
	for l := range state {
		state[l] = new(big.Rat)
	}
	state[3].SetInt64(1)
	state[6].SetInt64(2)
	state[10].SetInt64(1)
	return [3]*big.Rat{big.NewRat(1, 8), big.NewRat(1, 4), big.NewRat(1, 2)}, state
}

func TestUnsupported(t *testing.T) {
	m, x := input()
	for _, tc := range []struct {
		name string
		time *big.Rat
		p    int
	}{
		{"horizon", big.NewRat(-101, 100), 32},
		{"precision", big.NewRat(1, 2), 43},
		{"denominator", new(big.Rat).SetFrac(big.NewInt(1), pow2(128)), 32},
	} {
		if _, err := prepare(m, x, tc.time, tc.p); err == nil {
			t.Errorf("accepted %s", tc.name)
		}
	}
	m[0] = big.NewRat(1, 3)
	if _, err := prepare(m, x, big.NewRat(1, 2), 32); err == nil {
		t.Error("silently rounded mass")
	}
	m[0] = big.NewRat(1, 8)
	x[3].SetInt64(0)
	if _, err := prepare(m, x, big.NewRat(1, 2), 32); err == nil {
		t.Error("coincident launch")
	}
}

func TestFailureHasNoOutput(t *testing.T) {
	m, x := input()
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	y, data, err := Forecast(ctx, m, x, big.NewRat(1, 2), 32)
	if err != context.Canceled || data != nil || y[0] != nil {
		t.Fatal("canceled forecast leaked output", err)
	}
	x[3].SetFrac64(1, 16)
	y, data, err = Forecast(context.Background(), m, x, big.NewRat(1, 2), 32)
	if err == nil || !strings.Contains(err.Error(), "reciprocal cap") || data != nil || y[0] != nil {
		t.Fatal("failed cap did not stop production", err)
	}
}

func TestSignedField(t *testing.T) {
	m, x := input()
	// Keep the launch coefficients small for the entire expansion.
	x[10].SetFrac64(1, 64)
	q, err := prepare(m, x, big.NewRat(-1, 3), 32)
	if err != nil {
		t.Fatal(err)
	}
	c := new(candidate)
	if err := c.expand(q); err != nil {
		t.Fatal(err)
	}
	// Body zero has x acceleration 1/4 + (1/2)/4 at launch.
	if c.y[1][1].Cmp(new(big.Int).Neg(pow2(bits-6))) != 0 ||
		c.y[9][1].Cmp(new(big.Int).Mul(big.NewInt(-3), pow2(bits-3))) != 0 ||
		c.a[9][18][0].Cmp(new(big.Int).Mul(big.NewInt(-3), pow2(bits-2))) != 0 ||
		c.a[18][4][0].Cmp(new(big.Int).Neg(pow2(bits-6))) != 0 {
		t.Fatal("wrong signed field or ambient derivative")
	}
}

func TestFractionalReadout(t *testing.T) {
	m, x := input()
	q, err := prepare(m, x, big.NewRat(-1, 3), 32)
	if err != nil {
		t.Fatal(err)
	}
	c := new(candidate)
	c.y[0] = make(line, 2)
	// Jointly exercise sampling at |T| and floor (not truncation).
	c.y[0][1].Neg(unit)
	if err := c.readout(q); err != nil {
		t.Fatal(err)
	}
	want := new(big.Int).Lsh(big.NewInt(-22906492246), bits-36)
	if c.answer[0].Cmp(want) != 0 {
		t.Fatal("wrong floor of -1/3")
	}
}

func TestCancelledSupport(t *testing.T) {
	p := poly{variable(1): make(line, 2), variable(2): make(line, 3)}
	p[variable(1)][1].SetInt64(1)
	p[variable(2)][2].SetInt64(2)
	key := variable(1)
	key[2] = 1
	square := product(p, p)
	if square[key][3].Int64() != 4 {
		t.Fatal("lost cross-term multiplicity")
	}
	out := difference(square, square)
	if len(out) != 3 || len(out[key]) != 4 || !within(out[key], new(big.Int)) {
		t.Fatal("lost zero powers")
	}
}

func TestBackwardTail(t *testing.T) {
	c := new(candidate)
	for b := range dim {
		for i := range order + 1 {
			c.k[0][i][b] = make(line, order+1-i)
		}
	}
	c.k[0][0][0][0].Set(unit)
	// The only failure in row zero is a term above the kernel order.
	c.a[0][0] = make(line, jacDegree+1)
	c.a[0][0][jacDegree].Set(unit)
	if err := c.checkKernel(context.Background()); err == nil || !strings.Contains(err.Error(), "backward residual") {
		t.Fatal("ignored backward defect", err)
	}
}
