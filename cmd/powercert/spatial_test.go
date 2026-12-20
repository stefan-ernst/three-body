package main

import (
	"bytes"
	"io"
	"math/big"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// Exercise the actual handoff: a separately supplied launch, untrusted
// tables, and exact rational answers printed by the Lean executable.
func TestSpatialCertificate(t *testing.T) {
	if testing.Short() {
		t.Skip("requires the Lean spatial checker")
	}
	check := filepath.Join("..", "..", ".lake", "build", "bin", "checkSpatial")
	if _, err := os.Stat(check); os.IsNotExist(err) {
		t.Skip("lake build checkSpatial to run the cross-language test")
	}
	dir := t.TempDir()
	gen := func(file string, degree, work int) string {
		t.Helper()
		var data bytes.Buffer
		if err := generateSpatial(file, &data, io.Discard, degree, work, 96, nil); err != nil {
			t.Fatal(err)
		}
		path := filepath.Join(dir, "proposal")
		if err := os.WriteFile(path, data.Bytes(), 0600); err != nil {
			t.Fatal(err)
		}
		return path
	}
	run := func(file, cert, failure string, args ...string) string {
		t.Helper()
		out, err := exec.Command(check, append([]string{file, cert}, args...)...).CombinedOutput()
		if (err == nil) != (failure == "") || !bytes.Contains(out, []byte(failure)) {
			t.Fatalf("expected failure=%q: %v %s", failure, err, out)
		}
		return string(out)
	}
	file := filepath.Join("testdata", "spatial.txt")
	cert := gen(file, 12, 144)
	out := run(file, cert, "", "1", "2", "0", "64", "0", "1", "1048575", "64",
		"0", "2", "1048575", "64", "1", "2", "1048575", "64")
	lines := strings.Split(strings.TrimSpace(out), "\n")
	if len(lines) != 8 {
		t.Fatal(out)
	}
	rat := func(s string) *big.Rat {
		t.Helper()
		x, ok := new(big.Rat).SetString(s)
		if !ok {
			t.Fatalf("invalid rational %q", s)
		}
		return x
	}
	limit := new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Lsh(big.NewInt(1), 64))
	for i, want := range []string{"", "52420818.66644852938827103413",
		"62959821.64176994801074786633", "81929885.86099225505402403886"} {
		a, b, _ := strings.Cut(strings.Trim(lines[2*i+1], "[]"), ", ")
		lo, hi := rat(a), rat(b)
		if lo.Cmp(hi) > 0 || new(big.Rat).Sub(hi, lo).Cmp(limit) > 0 {
			t.Fatal("invalid width", a, b)
		}
		if i == 0 {
			// The initial hypotenuse is exactly sqrt(244).
			if lo.Sign() < 0 || lo.Mul(lo, lo).Cmp(rat("244")) > 0 || hi.Mul(hi, hi).Cmp(rat("244")) < 0 {
				t.Fatal("missed initial length")
			}
		} else if lo.Cmp(rat(want)) < 0 || hi.Cmp(new(big.Rat).Add(rat(want), rat("1e-20"))) > 0 {
			t.Fatalf("unexpected far pair %d: %s", i, lines[2*i+1])
		}
	}
	run(file, cert, "", "1", "2", "1048575", "69")
	run(file, cert, "insufficient precision", "1", "2", "1048575", "70")
	raw, err := os.ReadFile(file)
	if err != nil {
		t.Fatal(err)
	}
	mismatch := filepath.Join(dir, "mismatch.txt")
	if err := os.WriteFile(mismatch, bytes.Replace(raw, []byte("20 40 60"), []byte("21 40 60"), 1), 0600); err != nil {
		t.Fatal(err)
	}
	run(mismatch, cert, "invalid spatial proposal", "0", "1", "1", "8")
	run(file, gen(file, 9, 128), "invalid spatial proposal", "1", "2", "1048575", "64")
	// A different denominator, signed coordinates, fractional masses,
	// and non-axis-aligned velocities (TB-30 after the time change).
	tilted := filepath.Join("testdata", "tilted.txt")
	run(tilted, gen(tilted, 18, 144), "", "0", "2", "629145", "64")
}
