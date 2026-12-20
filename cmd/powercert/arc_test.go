package main

import (
	"bufio"
	"bytes"
	"fmt"
	"math/big"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
	"time"
)

type arcRun struct {
	launch, horizon           string
	degree, work, bits, steps int
}

type stateBox [2][10]*big.Rat // common radius followed by nine coordinates

func (a arcRun) check(t *testing.T, file string, reject bool) (stateBox, int64) {
	t.Helper()
	input, err := filepath.Abs(filepath.Join("testdata", a.launch+".txt"))
	if err != nil {
		t.Fatal(err)
	}
	args := []string{"env", "lean", "--run", "CheckArc.lean", input, a.horizon, strconv.Itoa(a.bits), file}
	if a.steps > 0 {
		args = append(args, "walk")
	}
	cmd := exec.Command("lake", args...)
	cmd.Dir = "../../foundation"
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	var ans stateBox
	if reject {
		if err == nil || strings.TrimSpace(stderr.String()) != "rejected" {
			t.Fatalf("expected explicit rejection, got %v %s %s", err, stderr.String(), out)
		}
		return ans, 0
	}
	if err != nil {
		t.Fatalf("checker: %v %s %s", err, stderr.String(), out)
	}
	var ns int64
	if _, err := fmt.Sscanf(stderr.String(), "check_ns=%d", &ns); err != nil {
		t.Fatal(stderr.String())
	}
	rows := strings.Split(strings.TrimSpace(string(out)), "\n")
	if len(rows) != 2 {
		t.Fatal(rows)
	}
	for j, label := range []string{"position", "velocity"} {
		fields := strings.Fields(rows[j])
		if len(fields) != 11 || fields[0] != label {
			t.Fatal(rows[j])
		}
		for i, s := range fields[1:] {
			q, ok := new(big.Rat).SetString(s)
			if !ok {
				t.Fatal(s)
			}
			ans[j][i] = q
		}
		maxRadius := new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Lsh(big.NewInt(1), uint(a.bits+1)))
		if ans[j][0].Sign() <= 0 || ans[j][0].Cmp(maxRadius) > 0 {
			t.Fatal("invalid radius", ans[j][0])
		}
	}
	return ans, ns
}

func (a arcRun) propose(t *testing.T, file string) {
	t.Helper()
	f, err := os.Create(file)
	if err != nil {
		t.Fatal(err)
	}
	w := bufio.NewWriter(f)
	err = generateArc(filepath.Join("testdata", a.launch+".txt"), w, a.degree, a.work, a.bits, a.horizon, a.steps)
	if flush, closeErr := w.Flush(), f.Close(); err != nil || flush != nil || closeErr != nil {
		t.Fatal(err, flush, closeErr)
	}
}

func TestArcCertificate(t *testing.T) {
	if testing.Short() {
		t.Skip("runs the Lean arc checker through Lake")
	}
	if _, err := os.Stat("../../foundation/.lake/build/lib/lean/WholeArc.olean"); os.IsNotExist(err) {
		t.Skip("run lake build in foundation first")
	}
	file := filepath.Join(t.TempDir(), "trial")
	plans := [2]arcRun{{"rotating", "8", 84, 200, 64, 0}, {"rotating", "8", 26, 160, 64, 64}}
	repeat := 1
	if s := os.Getenv("TB_ARC_RUNS"); s != "" {
		n, err := strconv.Atoi(s)
		if err != nil || n < 1 {
			t.Fatal("TB_ARC_RUNS must be positive")
		}
		repeat = n
	}
	fmt.Println("run,steps,degree,work,bytes,generate_ns,check_ns,wall_ns")
	for i := 0; i < repeat; i++ {
		var results [2]stateBox
		for k := range plans {
			j := (k + i) % 2
			a := plans[j]
			start := time.Now()
			a.propose(t, file)
			gen := time.Since(start)
			b, ns := a.check(t, file, false)
			elapsed := time.Since(start)
			info, err := os.Stat(file)
			if err != nil {
				t.Fatal(err)
			}
			fmt.Printf("%d,%d,%d,%d,%d,%d,%d,%d\n", i+1, a.steps, a.degree, a.work, info.Size(), gen, ns, elapsed)
			results[j] = b
		}
		for j, row := range results[0] {
			r := new(big.Rat).Add(row[0], results[1][j][0])
			for k := 1; k <= 9; k++ {
				diff := new(big.Rat).Sub(row[k], results[1][j][k])
				if diff.Abs(diff).Cmp(r) > 0 {
					t.Fatalf("disjoint %d/%d", j, k)
				}
			}
		}
	}
	a := arcRun{"spatial", "-1/64", 44, 320, 64, 0}
	a.propose(t, file)
	a.check(t, file, false)
	// Same trial, incorrect direction; then corrupt a nonconstant force row.
	a.horizon = "1/64"
	a.check(t, file, true)
	a.horizon = "-1/64"
	data, err := os.ReadFile(file)
	if err != nil {
		t.Fatal(err)
	}
	rows := bytes.Split(data, []byte("\n"))
	pole := bytes.Fields(rows[10])
	pole[2] = []byte("0")
	rows[10] = bytes.Join(pole, []byte(" "))
	if err := os.WriteFile(file, bytes.Join(rows, []byte("\n")), 0600); err != nil {
		t.Fatal(err)
	}
	a.check(t, file, true)
	a.horizon = "1"
	a.propose(t, file)
	a.check(t, file, true)
}
