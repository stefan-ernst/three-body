package main

import (
	"bytes"
	"math/big"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestFirstOrder(t *testing.T) {
	// The first log coefficient comes from integrating
	// -(1/4+sqrt(2)/4)/U² twice.
	unit := new(big.Int).Lsh(big.NewInt(1), 200)
	x, _, _, _ := expand(1, unit)
	l := new(big.Rat).SetFrac(&x[1][1], unit)
	want, _ := new(big.Rat).SetString("0.02414213562373095048801688724209698078569671875376948")
	delta := new(big.Rat).Sub(l, want)
	if delta.Abs(delta).Cmp(new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Lsh(big.NewInt(1), 169))) > 0 {
		t.Fatalf("log coefficient: %s", l.FloatString(60))
	}
}

func TestShootingLaunch(t *testing.T) {
	const degree = 24
	unit := new(big.Int).Lsh(big.NewInt(5), 80)
	for _, smooth := range []bool{false, true} {
		x, y, _, err := fit(degree, 64, unit, smooth)
		if err != nil {
			t.Fatal(err)
		}
		// Check both launch conditions directly in physical units.
		for i, q := range []poly{x, y} {
			var position, speed, z big.Int
			for j, row := range q {
				position.Add(&position, &row[0])
				speed.Add(&speed, z.Mul(big.NewInt(int64(1-j)), &row[0]))
				if j > 0 {
					speed.Add(&speed, &row[1])
				}
			}
			position.Sub(&position, unit)
			speed.Mul(&speed, big.NewInt(5))
			speed.Sub(&speed, z.Mul(unit, big.NewInt(int64(3+4*i))))
			for _, delta := range []*big.Int{&position, &speed} {
				if delta.Abs(delta).Cmp(new(big.Int).Rsh(unit, 28)) > 0 {
					t.Fatalf("smooth=%v axis=%d launch mismatch %s/%s", smooth, i, delta, unit)
				}
			}
		}
	}
}

func TestLeanDistance(t *testing.T) {
	if testing.Short() {
		t.Skip("requires the Lean distance checker")
	}
	check := filepath.Join("..", "..", ".lake", "build", "bin", "checkPower")
	if _, err := os.Stat(check); os.IsNotExist(err) {
		t.Skip("lake build checkPower to run the cross-language test")
	}
	path := filepath.Join(t.TempDir(), "power.txt")
	replay := func(data []byte, failure string, args ...string) string {
		t.Helper()
		if err := os.WriteFile(path, data, 0600); err != nil {
			t.Fatal(err)
		}
		out, err := exec.Command(check, append([]string{path}, args...)...).CombinedOutput()
		if (failure == "") != (err == nil) || !bytes.Contains(out, []byte(failure)) {
			t.Fatalf("expected failure=%q: %v %s", failure, err, out)
		}
		return string(out)
	}
	var buf bytes.Buffer
	x, last, unit, err := generate(&buf, 46, 64, "deform")
	if err != nil {
		t.Fatal(err)
	}
	var diagnostic bytes.Buffer
	report(&diagnostic, x, last, unit, big.NewInt(1))
	if !strings.Contains(diagnostic.String(), "base=7.8336996301492786") {
		t.Fatal(diagnostic.String())
	}
	out := replay(buf.Bytes(), "", "0", "32", "1", "8")
	_, out, found := strings.Cut(out, "accepted unit launch: T=1 ")
	if !found {
		t.Fatal("missing second answer")
	}
	interval := func(line string) (*big.Rat, *big.Rat) {
		t.Helper()
		_, s, _ := strings.Cut(line, "[")
		a, b, _ := strings.Cut(strings.TrimSuffix(s, "]"), ", ")
		lo, ok1 := new(big.Rat).SetString(a)
		hi, ok2 := new(big.Rat).SetString(b)
		if !ok1 || !ok2 {
			t.Fatalf("invalid interval: %s", line)
		}
		return lo, hi
	}
	lo, hi := interval(strings.TrimSpace(out))
	// Independent TB-21 width-2^-80 enclosure at t=1.
	ref := func(num string) *big.Rat {
		v, _ := new(big.Int).SetString(num, 10)
		return new(big.Rat).SetFrac(v, new(big.Int).Lsh(big.NewInt(1), 160))
	}
	if lo.Cmp(ref("11448964835821659359021424628519396273878263559962")) > 0 ||
		hi.Cmp(ref("11448964835821659359021424628519396276937734896866")) < 0 ||
		new(big.Rat).Sub(hi, lo).Cmp(big.NewRat(1, 256)) > 0 {
		t.Fatalf("invalid interval: %s", out)
	}
	buf.Reset()
	if _, _, _, err := generate(&buf, 48, 64, "shoot"); err != nil {
		t.Fatal(err)
	}
	// Rounded independent TB-22 speed estimates, and the same TB-21
	// physical distance. Check nontrivial width for all three outputs.
	out = replay(buf.Bytes(), "", "--speeds", "1", "8")
	lines := strings.Split(strings.TrimSpace(out), "\n")
	if len(lines) != 4 || !strings.HasPrefix(lines[0], "horizontal=") || !strings.HasPrefix(lines[1], "vertical=") {
		t.Fatalf("unexpected speed readout: %s", out)
	}
	for i, value := range map[int]string{0: "2.860691012496663718", 1: "6.760673051253340546", 3: "7.833699630149278643"} {
		lower, upper := interval(lines[i])
		target, _ := new(big.Rat).SetString(value)
		if lower.Cmp(target) > 0 || upper.Cmp(target) < 0 ||
			new(big.Rat).Sub(upper, lower).Cmp(big.NewRat(1, 1<<18)) > 0 {
			t.Fatalf("interval for %s: %s", value, lines[i])
		}
	}
	buf.Reset()
	if _, _, _, err := generate(&buf, 12, 64, "deform"); err != nil {
		t.Fatal(err)
	}
	replay(buf.Bytes(), "insufficient precision", "1", "8")
	// Keep the file structurally valid while changing its scale.
	_, rest, _ := bytes.Cut(buf.Bytes(), []byte("\n"))
	replay(append([]byte("5\n"), rest...), "invalid proposal", "1", "0")
}
