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

func TestLaunchJump(t *testing.T) {
	jump := solve(20, 3, 93)
	direct := solve(29, 0, 89)
	if len(jump.samples) != 3 || len(jump.cells) != 416 || len(direct.cells) != 464 {
		t.Fatal("expected one shared prefix ending at exponent 26 and a direct run to 29")
	}
	for _, r := range []result{jump, direct} {
		width := sub(r.hi, r.lo)
		if width.Sign() < 0 || mul(width, pow(2)).Cmp(r.Q) > 0 {
			t.Fatal("missed the requested width")
		}
	}
	if mul(jump.lo, direct.Q).Cmp(mul(direct.hi, jump.Q)) > 0 ||
		mul(jump.hi, direct.Q).Cmp(mul(direct.lo, jump.Q)) < 0 {
		t.Fatal("disjoint enclosures for the same physical time")
	}
}

func TestSimultaneousForecast(t *testing.T) {
	if testing.Short() {
		t.Skip("requires the Lean flight checker")
	}
	checker := filepath.Join("..", "..", ".lake", "build", "bin", "checkFlight")
	if _, err := os.Stat(checker); os.IsNotExist(err) {
		t.Skip("lake build checkFlight to run the cross-language test")
	}
	arc := generate(21, 1, 96, 9)
	path := filepath.Join(t.TempDir(), "arc.txt")
	var buf bytes.Buffer
	if err := arc.write(&buf, 21, 1, 2, 96); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path, buf.Bytes(), 0600); err != nil {
		t.Fatal(err)
	}
	out, err := exec.Command(checker, path, "24", "25").CombinedOutput()
	if err != nil || !bytes.Contains(out, []byte("base(2^24-1)=")) {
		t.Fatalf("failed to recover from global sweeps: %v: %s", err, out)
	}
	_, interval, ok := strings.Cut(strings.TrimSpace(string(out)), "base(2^25-1)=[")
	if !ok {
		t.Fatal("missing second forecast")
	}
	a, b, _ := strings.Cut(strings.TrimSuffix(interval, "]"), ", ")
	lo, ok1 := new(big.Rat).SetString(a)
	hi, ok2 := new(big.Rat).SetString(b)
	direct := solve(25, 0, 96)
	if !ok1 || !ok2 || lo.Cmp(new(big.Rat).SetFrac(direct.hi, direct.Q)) > 0 ||
		hi.Cmp(new(big.Rat).SetFrac(direct.lo, direct.Q)) < 0 {
		t.Fatal("forecast disagrees with independent direct run")
	}
	out, err = exec.Command(checker, path, "26").CombinedOutput()
	if err == nil || !bytes.Contains(out, []byte("forecast too wide")) {
		t.Fatalf("expected width failure: %v: %s", err, out)
	}
}

func TestLeanReplay(t *testing.T) {
	if testing.Short() {
		t.Skip("requires the Lean flight checker")
	}
	checker := filepath.Join("..", "..", ".lake", "build", "bin", "checkFlight")
	if _, err := os.Stat(checker); os.IsNotExist(err) {
		t.Skip("lake build checkFlight to run the cross-language test")
	}
	path := filepath.Join(t.TempDir(), "flight.txt")
	replay := func(r result, j, k, work uint, accept bool) {
		t.Helper()
		var buf bytes.Buffer
		if err := r.write(&buf, j, k, 2, work); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, buf.Bytes(), 0600); err != nil {
			t.Fatal(err)
		}
		out, err := exec.Command(checker, path).CombinedOutput()
		if (err == nil) != accept || (!accept && !bytes.Contains(out, []byte("certificate rejected"))) {
			t.Fatalf("accept=%v, got %v: %s", accept, err, out)
		}
	}
	jump := solve(20, 3, 93)
	replay(jump, 20, 3, 93, true)
	jump.lo = add(jump.lo, num(1)) // narrow beyond the analytic allowance
	replay(jump, 20, 3, 93, false)
	replay(solve(20, 3, 92), 20, 3, 92, false)
	direct := solve(1, 0, 64)
	replay(direct, 1, 0, 64, true)
	// Break the inverse-length residual without changing either endpoint.
	direct.cells[7].b[3] = num(0)
	replay(direct, 1, 0, 64, false)
}
