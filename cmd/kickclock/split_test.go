package main

import (
	"bytes"
	"io"
	"math"
	"math/big"
	"strings"
	"testing"
)

func TestSplitClocks(t *testing.T) {
	scale := new(big.Rat).SetInt(grid(80))
	e := new(big.Rat).Inv(scale)
	// Independent high-precision trigonometric evaluation at ±14·2^160.
	// The first two launches have identical energy and angular momentum.
	for _, tc := range []struct {
		initial [4]rat
		sign    int64
		want    [4]float64
		c, s    string
	}{
		{[4]rat{q(0, 1), q(1, 5), q(0, 1), q(2, 5)}, 1,
			[4]float64{.17374731182620348, .09905489202037431, -.03432043521505409, .39106603836167575},
			".510307262558631018949793742224662205265607390753684419697552",
			".859992149836215902763779549639394471115618961560856707216859"},
		{[4]rat{q(0, 1), q(1, 11), q(0, 1), q(10, 11)}, 1,
			[4]float64{.08202767419234598, .03919085960414358, -.32091766005614396, -.45663707008550114},
			".510307262558631018949793672187730551884240749233791363219455",
			".859992149836215902763779591198325999560003981570408147406905"},
		{[4]rat{q(1, 2), q(-1, 3), q(1, 1), q(-1, 4)}, -1,
			[4]float64{.31103702894645234, .51416639109851869, .80769512141978798, -1.46569831309449344},
			".57696240742345331065278619319939578819959998641204451886272",
			"-.816770702474160166351779170314232944652849208517192449558818"},
	} {
		a := tc.initial
		m := motion{mul(e, a[0]), mul(e, a[1]), mul(e, a[2]), mul(e, a[3])}
		f, err := splitForecast(m, mul(q(tc.sign*14, 1), mul(scale, scale)))
		if err != nil {
			t.Fatal(err)
		}
		c, _ := new(big.Rat).SetString(tc.c)
		s, _ := new(big.Rat).SetString(tc.s)
		p := f.Answer
		// Check longitude to much less than one kick before converting to float.
		if abs(add(mul(s, p[6]), mul(c, p[7]))).Cmp(mul(e, e)) > 0 {
			t.Fatal("lost longitude correction")
		}
		project := func(i int) rat { return sub(mul(c, p[i]), mul(s, p[i+1])) }
		for i, u := range []rat{sub(project(6), q(1, 1)), project(15), sub(p[5], p[8]), sub(p[14], p[17])} {
			got, _ := mul(scale, u).Float64()
			if math.Abs(got-tc.want[i]) > 1e-14 {
				t.Fatalf("launch %v entry %d: %.17g, want %.17g", a, i, got, tc.want[i])
			}
		}
	}
}

func TestSplitReplay(t *testing.T) {
	const input = "0,1/1208925819614629174706176,0,-1/1208925819614629174706176"
	const limit = "20461022922632640854851587658027962275183055601664"
	var b bytes.Buffer
	if err := runSplit(input, limit, false, nil, &b); err != nil {
		t.Fatal(err)
	}
	if !strings.HasPrefix(b.String(), "TB1S Split.1 "+limit+" 98 ") {
		t.Fatal(b.String())
	}
	if runSplit(input, "-"+limit, true, strings.NewReader(b.String()), io.Discard) == nil {
		t.Fatal("accepted wrong date")
	}
	if err := runSplit(input, limit, true, &b, io.Discard); err != nil {
		t.Fatal(err)
	}
	for _, tc := range [][2]string{{"0,0,0,0", "0"}, {"1/2,0,0,0", "0"}, {"0,0,1/0,0", "0"}, {"0,1", "0"}, {input, limit + "0"}} {
		if runSplit(tc[0], tc[1], false, nil, io.Discard) == nil {
			t.Fatal("accepted", tc)
		}
	}
}
