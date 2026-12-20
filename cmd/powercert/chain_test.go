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

func TestChainCertificate(t *testing.T) {
	if testing.Short() {
		t.Skip("requires the Lean chain checker")
	}
	check := filepath.Join("..", "..", ".lake", "build", "bin", "checkChain")
	if _, err := os.Stat(check); os.IsNotExist(err) {
		t.Skip("lake build checkChain to run the cross-language test")
	}
	input := filepath.Join("testdata", "spatial.txt")
	propose := func(horizon string, degree int) []byte {
		t.Helper()
		var buf bytes.Buffer
		if err := generateChain(input, &buf, degree, 68, 43, horizon); err != nil {
			t.Fatal(err)
		}
		return buf.Bytes()
	}
	file := filepath.Join(t.TempDir(), "steps")
	run := func(data []byte, failure string, args ...string) string {
		t.Helper()
		if err := os.WriteFile(file, data, 0600); err != nil {
			t.Fatal(err)
		}
		cmd := exec.Command(check, append([]string{input, file}, args...)...)
		var stderr bytes.Buffer
		cmd.Stderr = &stderr
		out, err := cmd.Output()
		if (err == nil) != (failure == "") || !strings.Contains(stderr.String(), failure) {
			t.Fatalf("expected %q: %v %s", failure, err, stderr.String())
		}
		if failure == "" && !strings.Contains(stderr.String(), "steps=25\n") {
			t.Fatalf("unexpected mesh: %s", stderr.String())
		}
		return string(out)
	}
	data := propose("2", 20)
	if !bytes.HasPrefix(data, propose("1", 20)) {
		t.Fatal("same-precision batch did not reuse the T=1 prefix")
	}
	lines := strings.Split(strings.TrimSpace(run(data, "", "32", "0", "1", "2")), "\n")
	if len(lines) != 6 {
		t.Fatal(lines)
	}
	for i := range 3 {
		l, r, _ := strings.Cut(strings.Trim(lines[2*i+1], "[]"), ", ")
		lo, a := new(big.Rat).SetString(l)
		hi, b := new(big.Rat).SetString(r)
		if !a || !b || lo.Cmp(hi) > 0 || new(big.Rat).Sub(hi, lo).Cmp(big.NewRat(1, 1<<32)) > 0 {
			t.Fatalf("invalid interval %s", lines[2*i+1])
		}
		if i == 0 && (lo.Cmp(big.NewRat(10, 1)) > 0 || hi.Cmp(big.NewRat(10, 1)) < 0) {
			t.Fatal("missed initial distance")
		}
	}
	run(data, "bad endpoint or width", "34", "2")
	run(data, "trailing data", "32", "1")
	run(propose("1", 5), "invalid step", "32", "1")
	rows := bytes.Split(data, []byte("\n"))
	// Change the first coefficient at the second step by just one lattice
	// unit. It must match the previous endpoint exactly.
	row := bytes.Fields(rows[24])
	x, ok := new(big.Int).SetString(string(row[0]), 10)
	if !ok {
		t.Fatal("bad coefficient")
	}
	row[0] = []byte(x.Add(x, big.NewInt(1)).String())
	rows[24] = bytes.Join(row, []byte(" "))
	run(bytes.Join(rows, []byte("\n")), "invalid step at tick 1", "32", "2")
}
