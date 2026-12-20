package main

import (
	"bytes"
	"context"
	"crypto/sha256"
	"errors"
	"io"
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
	if testing.Short() {
		t.Skip("requires the Lean block checker")
	}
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
		err := replay(t.Context(), checker, l, s, bytes.NewReader(data), nil, io.Discard)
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
	if err := replay(ctx, checker, fixtureLaunch, s, bytes.NewReader(data), nil, io.Discard); !errors.Is(err, inconclusive) {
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

	// One replay, two new queries. The perturbed physical velocity fits
	// the increased delta; keep the exact new launch in its own clipboard.
	near := strings.TrimSuffix(fixtureLaunch, " 0") + " 1/200000"
	extra := []string{fixtureLaunch, "0", "7", "1/256000", near, "1/2199023255552", "8", "1/160000"}
	var out bytes.Buffer
	if err := replay(t.Context(), checker, fixtureLaunch, s, bytes.NewReader(data), extra, &out); err != nil {
		t.Fatal(err)
	}
	if !strings.HasSuffix(strings.TrimSpace(out.String()), near) || strings.Count(out.String(), "TB1S") != 2 {
		t.Fatal(out.String())
	}
	for _, req := range [][]string{
		{near, date, "8", "1/256000"},
		{strings.TrimSuffix(fixtureLaunch, " 0") + " 1/10", date, "8", "1/160000"},
		{fixtureLaunch, "-" + date, "8", "1/256000"},
		{strings.Replace(fixtureLaunch, " 1 ", " 2 ", 1), date, "8", "1/256000"},
		{fixtureLaunch, date, "9", "1/256000"},
	} {
		out.Reset()
		err := replay(t.Context(), checker, fixtureLaunch, s, bytes.NewReader(data), req, &out)
		if err == nil || !strings.Contains(err.Error(), "outside reuse conditions") || out.Len() != 0 {
			t.Fatalf("reuse %v: %v, %s", req, err, out.String())
		}
	}
}
