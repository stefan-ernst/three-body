package main

import (
	"bytes"
	"context"
	"crypto/sha256"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/stefan-ernst/three-body/internal/blockrecord"
)

func TestRecords(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "fixture")
	var out bytes.Buffer
	if err := run([]string{"fixture", path}, &out); err != nil {
		t.Fatal(err)
	}
	lines := strings.Split(strings.TrimSuffix(out.String(), "\n"), "\n")
	if len(lines) != 2 || lines[0] != fixtureLaunch {
		t.Fatal(lines)
	}
	f, err := blockrecord.ParseForecast(lines[0], lines[1])
	if err != nil || f.String() != lines[1] || f.P != 8 || f.Time.RatString() != "1/1099511627776" {
		t.Fatalf("forecast: %v %v", lines, err)
	}
	// Clipboard inspection must work with no certificate or Lean process.
	if err := os.Remove(path); err != nil {
		t.Fatal(err)
	}
	out.Reset()
	if err := run([]string{"inspect", lines[0], lines[1]}, &out); err != nil ||
		!strings.Contains(out.String(), "v1.z=1\n") || !strings.Contains(out.String(), "x2.y=4\n") {
		t.Fatal(out.String(), err)
	}
	for _, s := range []string{
		lines[1] + " ", strings.Replace(lines[1], "R16.1", "R16.2", 1),
		strings.Replace(lines[1], "TB1S", "TB1W", 1), strings.Replace(lines[1], " 8 ", " 08 ", 1),
		strings.Replace(lines[1], " 3 ", " 6/2 ", 1), strings.Replace(lines[1], " 3 ", " 3/0 ", 1),
	} {
		if _, err := blockrecord.ParseForecast(lines[0], s); err == nil {
			t.Fatalf("accepted %q", s)
		}
	}
}

func TestReplay(t *testing.T) {
	checker := filepath.Join("..", "..", ".lake", "build", "bin", "checkBlock")
	if _, err := os.Stat(checker); os.IsNotExist(err) {
		t.Skip("lake build checkBlock for independent Lean replay")
	}
	date := "1/1099511627776"
	pack := func(body []byte) (string, []byte) {
		t.Helper()
		s, b, err := blockrecord.Pack(fixtureLaunch, date, "8", fixtureHeader, body)
		if err != nil {
			t.Fatal(err)
		}
		return s, b
	}
	check := func(l, s string, data []byte, want string) {
		t.Helper()
		err := replay(t.Context(), checker, l, s, bytes.NewReader(data))
		if (want == "") != (err == nil) || err != nil && !strings.Contains(err.Error(), want) {
			t.Fatalf("expected %q, got %v", want, err)
		}
	}
	s, data := pack(fixture())
	check(fixtureLaunch, s, data, "")
	check(strings.Replace(fixtureLaunch, " 3 ", " 2 ", 1), s, data, "launch binding")
	check(fixtureLaunch, strings.Replace(s, " 8 ", " 7 ", 1), data, "forecast binding")
	check(fixtureLaunch, s, data[:len(data)-1], "checksum")
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	if err := replay(ctx, checker, fixtureLaunch, s, bytes.NewReader(data)); !errors.Is(err, inconclusive) {
		t.Fatalf("exhaustion: %v", err)
	}
	// Change the first answer by one whole unit. Even a self-consistent
	// envelope, answer and fresh checksum must fail the rounding check.
	bad := fixture()
	bad[len(bad)-18*16+11] = 1
	changed, artifact := pack(bad)
	check(fixtureLaunch, changed, artifact, "BlockCheck.check")
	// Keep the pasted text intact, but change only the binary answer
	// by one ulp, inside tolerance. Exact answer equality still fails.
	altered := bytes.Clone(data)
	altered[len(data)-sha256.Size-1] ^= 1
	check(fixtureLaunch, s, altered, "checksum")
	msg := altered[:len(data)-sha256.Size]
	sum := sha256.Sum256(msg)
	copy(altered[len(msg):], sum[:])
	check(fixtureLaunch, s, altered, "answer binding")
	// Replace K[0,0] by zero while preserving framing and all answers.
	bad = fixture()
	bad[21*16+11] = 0
	_, artifact = pack(bad)
	check(fixtureLaunch, s, artifact, "BlockCheck.check")
}
