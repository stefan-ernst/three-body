package main

import (
	"bytes"
	"encoding/json"
	"io"
	"math/big"
	"strings"
	"testing"
)

func number(t *testing.T, s string) *big.Rat {
	t.Helper()
	x, ok := new(big.Rat).SetString(s)
	if !ok {
		t.Fatalf("invalid test number %q", s)
	}
	return x
}

func endpoints(t *testing.T, c certificate) interval {
	t.Helper()
	scale := new(big.Rat).SetInt(pow2(c.Bits))
	return interval{div(number(t, c.Lo), scale), div(number(t, c.Hi), scale)}
}

// Exercise both CLI paths, with only the serialized certificate in common.
func roundTrip(t *testing.T, args ...string) certificate {
	t.Helper()
	var buf, result bytes.Buffer
	if err := run(args, nil, &buf); err != nil {
		t.Fatal(err)
	}
	var c certificate
	if err := json.Unmarshal(buf.Bytes(), &c); err != nil {
		t.Fatal(err)
	}
	if err := run(append(args, "-check"), &buf, &result); err != nil {
		t.Fatal(err)
	}
	if !strings.HasPrefix(result.String(), "accepted "+c.Query.Mode+" ") {
		t.Fatal(result.String())
	}
	r := endpoints(t, c)
	w := sub(r.hi, r.lo)
	if w.Sign() < 0 || w.Cmp(dyad(big.NewInt(1), c.Query.Bits)) > 0 {
		t.Fatalf("bad full width %s", w)
	}
	return c
}

func TestDemoJump(t *testing.T) {
	for _, tc := range []struct {
		date  string
		apsis *big.Rat
	}{
		{"15339865081", rat(1, 1)},
		{"15340227734", rat(9, 16)},
	} {
		t.Run(tc.date, func(t *testing.T) {
			for _, b := range []string{"10", "13"} {
				c := roundTrip(t, "-time", tc.date, "-bits", b)
				r := endpoints(t, c)
				// The entire output lies within the independent Lean
				// Demo.jump enclosure and includes the apsis.
				e := rat(1, 2048)
				if r.lo.Cmp(sub(tc.apsis, e)) < 0 || r.hi.Cmp(add(tc.apsis, e)) > 0 ||
					r.lo.Cmp(tc.apsis) > 0 || r.hi.Cmp(tc.apsis) < 0 {
					t.Fatalf("unexpected enclosure %+v", c)
				}
				tide := dyad(add(rat(8, 1), mul(rat(55296, 1), number(t, tc.date))).Num(), 64)
				if number(t, c.Tide).Cmp(tide) != 0 || sub(r.hi, r.lo).Cmp(mul(rat(2, 1), tide)) < 0 {
					t.Fatal("tidal budget omitted")
				}
			}
			err := run([]string{"-time", tc.date, "-bits", "14"}, nil, io.Discard)
			if err == nil || !strings.Contains(err.Error(), "tidal width") {
				t.Fatalf("expected tidal rejection, got %v", err)
			}
		})
	}
}

func TestCubicImprovement(t *testing.T) {
	for _, date := range []string{"15339865081", "15340227734"} {
		old := endpoints(t, roundTrip(t, "-time", date, "-bits", "13"))
		c := roundTrip(t, "-cubic", "-time", date, "-bits", "44")
		r := endpoints(t, c)
		if old.lo.Cmp(r.lo) >= 0 || old.hi.Cmp(r.hi) <= 0 {
			t.Fatalf("cubic interval not inside quadratic one at %s", date)
		}
		tide := dyad(add(rat(256, 1), mul(rat(117504, 1), number(t, date))).Num(), 96)
		if number(t, c.Tide).Cmp(tide) != 0 || sub(r.hi, r.lo).Cmp(mul(rat(2, 1), tide)) < 0 {
			t.Fatal("cubic allowance missing")
		}
		err := run([]string{"-cubic", "-time", date, "-bits", "45"}, nil, io.Discard)
		if err == nil || !strings.Contains(err.Error(), "tidal width") {
			t.Fatalf("expected tidal rejection, got %v", err)
		}
	}
}

func TestIndependentApsisTrial(t *testing.T) {
	// Supply Demo.jump's even nπ by hand, not the Newton answer.
	z, err := prepare(request{Mode: "survivor", Time: "15339865081", Bits: 10})
	if err != nil {
		t.Fatal(err)
	}
	u := trial{big.NewInt(5000018645), big.NewInt(0)}
	c, err := z.certify(u)
	if err != nil {
		t.Fatal(err)
	}
	if err := z.replay(c); err != nil {
		t.Fatal(err)
	}
	rho := number(t, c.Residual)
	if rho.Sign() <= 0 || rho.Cmp(rat(1, 50000)) > 0 {
		t.Fatalf("unexpected residual bound %s", rho)
	}
	r := endpoints(t, c)
	budget := add(number(t, c.Tide), mul(rat(16, 1), rho))
	if r.lo.Cmp(sub(rat(1, 1), budget)) > 0 || r.hi.Cmp(add(rat(1, 1), budget)) < 0 {
		t.Fatal("did not charge 16 times the residual")
	}
	query := z.request
	query.Bits = 13
	z, err = prepare(query)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := z.certify(u); err == nil || !strings.Contains(err.Error(), "rounded width") {
		t.Fatalf("expected residual budget rejection, got %v", err)
	}
}

func TestExactFit(t *testing.T) {
	c := roundTrip(t, "-time", "0", "-bits", "60")
	r := endpoints(t, c)
	if c.Residual != "0" || sub(r.hi, r.lo).Cmp(dyad(big.NewInt(1), 60)) != 0 ||
		add(r.lo, r.hi).Cmp(rat(2, 1)) != 0 {
		t.Fatalf("unexpected exact-fit output %+v", c)
	}
}

// Truncated decimal, independent of the Machin evaluation. Even after
// multiplication by 2^221 the phase uncertainty is less than 2^-240.
const piDigits = "3.141592653589793238462643383279502884197169399375105820974944592307816406286208998628034825342117067982148086513282306647093844609550582231725359408128"

func TestHugeWrapAndMixedCoordinates(t *testing.T) {
	pi := number(t, piDigits)
	turns := new(big.Rat).SetInt(pow2(220))
	base := mul(mul(rat(2, 1), turns), pi)
	// At u = 2πN + π/2, p=3/5, q=-2/5, nu=1, the time is
	// u+1 and the radius is (7/3)(1+3/5). Also check the two
	// sides of a nearest-turn discontinuity and negative turns.
	for _, tc := range []struct {
		date, want, k *big.Rat
	}{
		{add(add(base, mul(pi, rat(1, 2))), rat(1, 1)), rat(56, 15), turns},
		{sub(rat(1, 5), add(base, mul(pi, rat(1, 2)))), rat(14, 15), new(big.Rat).Neg(turns)},
	} {
		c := roundTrip(t, "-scalar", "-time", tc.date.RatString(), "-bits", "160",
			"-p", "3/5", "-q", "-2/5", "-a", "7/3", "-nu", "1")
		r := endpoints(t, c)
		if c.Turns != tc.k.RatString() || r.lo.Cmp(tc.want) > 0 || r.hi.Cmp(tc.want) < 0 {
			t.Fatalf("wrong huge-angle result %+v", c)
		}
	}
	for _, side := range []int64{-1, 1} {
		date := add(add(base, pi), dyad(big.NewInt(side), 100))
		c := roundTrip(t, "-scalar", "-time", date.RatString(), "-bits", "120",
			"-p", "0", "-q", "3/4", "-a", "1", "-nu", "1")
		k := add(turns, rat((side+1)/2, 1))
		r := endpoints(t, c)
		// Radius deficit from the apsis is quadratic in the offset.
		if c.Turns != k.RatString() || r.lo.Cmp(rat(7, 4)) > 0 || r.hi.Cmp(rat(7, 4)) < 0 {
			t.Fatalf("wrong wrap result %+v", c)
		}
	}
}

func TestIrrationalFrequency(t *testing.T) {
	// s=1 gives K=sqrt(3). Construct a rational date near the
	// 2^220-th return using a separately rounded floating-point fixture.
	v := new(big.Float).SetPrec(512).SetInt64(3)
	v.Sqrt(v)
	sqrt3, _ := v.Rat(nil)
	date := div(mul(number(t, piDigits), new(big.Rat).SetInt(pow2(222))), mul(rat(3, 1), sqrt3))
	c := roundTrip(t, "-time", date.RatString(), "-gap", pow2(256).String(), "-speed", "1", "-bits", "180")
	r := endpoints(t, c)
	if c.Turns != pow2(220).String() || r.lo.Cmp(rat(1, 1)) > 0 || r.hi.Cmp(rat(1, 1)) < 0 {
		t.Fatalf("lost frequency bits %+v", c)
	}
}

func TestCircle(t *testing.T) {
	c := roundTrip(t, "-scalar", "-time", "-17/3", "-bits", "256",
		"-p", "0", "-q", "0", "-a", "17/11", "-nu", "37/11")
	r := endpoints(t, c)
	if r.lo.Cmp(rat(17, 11)) > 0 || r.hi.Cmp(rat(17, 11)) < 0 || c.Tide != "0" {
		t.Fatal(c)
	}
}

func TestRejectAlteredCertificate(t *testing.T) {
	args := []string{"-time", "15339865081"}
	c := roundTrip(t, args...)
	for _, change := range []func(*certificate){
		func(c *certificate) { c.Query.Time = "15339865082" },
		func(c *certificate) { c.Query.Gap = "4294967297" },
		func(c *certificate) { c.Query.Bits-- },
		func(c *certificate) { c.Turns = "5000018646" },
		func(c *certificate) { c.Angle = "0" },
		func(c *certificate) { c.AngleBits++ },
		func(c *certificate) { c.PiBits-- },
		func(c *certificate) { c.Residual = "0" },
		func(c *certificate) { c.Tide = "0" },
		func(c *certificate) { c.Lo = c.Hi },
		func(c *certificate) { c.Bits++ },
	} {
		bad := c
		change(&bad)
		data, err := json.Marshal(bad)
		if err != nil {
			t.Fatal(err)
		}
		if err := run(append(args, "-check"), bytes.NewReader(data), io.Discard); err == nil {
			t.Fatalf("accepted altered certificate %s", data)
		}
	}
}

func TestRejectInvalidRequest(t *testing.T) {
	for _, args := range []string{
		"-time -1", "-time 1/0", "-time 1 -bits -1", "-time 0 -gap 1/2",
		"-time 0 -speed 1/4", "-time 0 -speed 3/2", "-time 0 -gap 1 -speed 6/5",
		"-time 0 -speed 1/2", "-time 0 -p 0", "-time 0 -scalar -p 3/4 -q 1/100 -a 1 -nu 1",
		"-time 0 -scalar -p 0 -q 0 -a 0 -nu 1",
		"-time 0 -cubic -gap 7", "-time 0 -scalar -cubic -p 0 -q 0 -a 1 -nu 1",
	} {
		if err := run(strings.Fields(args), nil, io.Discard); err == nil {
			t.Fatalf("accepted %s", args)
		}
	}
}
