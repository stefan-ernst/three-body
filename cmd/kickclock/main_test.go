package main

import (
	"bytes"
	"io"
	"math"
	"strings"
	"testing"
)

func TestLaunch(t *testing.T) {
	f, err := forecast(q(-1, 1<<20), q(0, 1))
	if err != nil {
		t.Fatal(err)
	}
	if f.Launch.String() != "TB1L G1 0 20/7 2/7 20/7 -1 0 0 0 0 0 1 0 0 0 1 1/22020096 0 0 -5/5505024 0 -1 1/22020096" {
		t.Fatal(f.Launch)
	}
	for i := range 9 {
		if f.Answer[i].Cmp(f.Launch.X[i]) != 0 || f.Answer[9+i].Cmp(f.Launch.V[i]) != 0 {
			t.Fatal("nonzero error at launch")
		}
	}
}

func TestThreeClocks(t *testing.T) {
	e := q(1, 1<<30)
	date := mul(q(14, 1), q(1<<60, 1))
	// Independent high-precision trigonometric values at T=14*2^60.
	// A float64 date would erase the entire one-radian shift.
	const c, s = 0.98763086274805487, 0.15679693538948013
	const v, z = 0.37336233258456730, -0.37872605944292834
	const cr, sr = 0.96479269651708588, 0.26301150687239944
	for _, sign := range []int64{1, -1} {
		f, err := forecast(e, mul(q(sign, 1), date))
		if err != nil {
			t.Fatal(err)
		}
		if f.P != 51 {
			t.Fatal(f.P)
		}
		near := func(x rat, want float64) {
			t.Helper()
			got, _ := x.Float64()
			if math.Abs(got-want) > 1e-14 {
				t.Fatalf("got %.17g, want %.17g", got, want)
			}
		}
		x, y := f.Answer[6], f.Answer[7]
		u, w := f.Answer[15], f.Answer[16]
		dir := float64(sign)
		near(x, c)
		near(y, -dir*s)
		near(u, -dir*s)
		near(w, -c)
		near(mul(f.Answer[5], q(21<<30, 20)), dir*z)
		near(mul(f.Answer[14], q(21<<30, 20)), v)
		// Recover both small radial terms before converting to floating point.
		near(mul(sub(add(mul(x, x), mul(y, y)), q(1, 1)), q(1<<59, 1)), (33*z*z+6*(v*v-cr))/161)
		near(mul(add(mul(x, u), mul(y, w)), q(1<<60, 1)), dir*6*(sr-z*v)/161)
	}
}

func TestReplay(t *testing.T) {
	const kick = "-1/1048576"
	var buf bytes.Buffer
	if err := run(kick, "1/3", false, nil, &buf); err != nil {
		t.Fatal(err)
	}
	record := buf.String()
	if err := run(kick, "1/3", true, &buf, io.Discard); err != nil {
		t.Fatal(err)
	}
	for _, tc := range [][2]string{{"0", "0"}, {"1/1048575", "0"}, {kick, "15393162788865"}, {kick, "-15393162788865"}} {
		if run(tc[0], tc[1], false, nil, io.Discard) == nil {
			t.Fatal("accepted invalid query", tc)
		}
	}
	if run(kick, "1/3", true, strings.NewReader(strings.Replace(record, "Kick.1", "Tide.1", 1)), io.Discard) == nil {
		t.Fatal("accepted wrong record type")
	}
}
