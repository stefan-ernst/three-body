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

func TestLeanDistance(t *testing.T) {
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
	x, last, unit := generate(&buf, 46, 64)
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
	_, s, _ := strings.Cut(strings.TrimSpace(out), "\n[")
	a, b, _ := strings.Cut(strings.TrimSuffix(s, "]"), ", ")
	lo, ok1 := new(big.Rat).SetString(a)
	hi, ok2 := new(big.Rat).SetString(b)
	// Independent TB-21 width-2^-80 enclosure at t=1.
	ref := func(num string) *big.Rat {
		v, _ := new(big.Int).SetString(num, 10)
		return new(big.Rat).SetFrac(v, new(big.Int).Lsh(big.NewInt(1), 160))
	}
	if !ok1 || !ok2 || lo.Cmp(ref("11448964835821659359021424628519396273878263559962")) > 0 ||
		hi.Cmp(ref("11448964835821659359021424628519396276937734896866")) < 0 ||
		new(big.Rat).Sub(hi, lo).Cmp(big.NewRat(1, 256)) > 0 {
		t.Fatalf("invalid interval: %s", out)
	}
	buf.Reset()
	generate(&buf, 12, 64)
	replay(buf.Bytes(), "insufficient precision", "1", "8")
	// Keep the file structurally valid while changing its scale.
	_, rest, _ := bytes.Cut(buf.Bytes(), []byte("\n"))
	replay(append([]byte("5\n"), rest...), "invalid proposal", "1", "0")
}
