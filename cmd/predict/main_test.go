package main

import (
	"bytes"
	"context"
	"errors"
	"io"
	"math/big"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/stefan-ernst/three-body/internal/blockrecord"
)

// The checked-in clipboard records must remain readable independently
// of the producer, and bound to the right query including the sign.
func TestSavedRecords(t *testing.T) {
	read := func(name string) string {
		t.Helper()
		raw, err := os.ReadFile(filepath.Join("testdata", name))
		if err != nil {
			t.Fatal(err)
		}
		return strings.TrimSuffix(string(raw), "\n")
	}
	for _, tc := range []struct{ name, other, date string }{
		{"turn", "backward", "1"}, {"backward", "turn", "-13/16"},
	} {
		text := read(tc.name + ".state")
		f, err := blockrecord.ParseForecast(read(tc.name+".launch"), text)
		if err != nil {
			t.Fatal(err)
		}
		if f.Time.RatString() != tc.date || f.P != 32 {
			t.Fatal("wrong query", tc.name)
		}
		if _, err := blockrecord.ParseForecast(read(tc.other+".launch"), text); err == nil {
			t.Fatal("accepted swapped launch")
		}
		if tc.name == "turn" {
			// TB-86 §1: even after paying for both components the
			// relative z at T=1 exceeds 3/5.
			dz := new(big.Rat).Sub(f.Answer[5], f.Answer[2])
			if dz.Sub(dz, big.NewRat(2, 1<<32)).Cmp(big.NewRat(3, 5)) <= 0 {
				t.Fatal("lost turn")
			}
		}
	}
}

func TestRejectedQueryPublishesNothing(t *testing.T) {
	raw, err := os.ReadFile("testdata/turn.launch")
	if err != nil {
		t.Fatal(err)
	}
	path := filepath.Join(t.TempDir(), "replay")
	for _, args := range [][]string{
		{"-time", "1", "-max-bytes", "1024"},
		{"-time", "-1", "-timeout", "1ns"},
		{"-time", "-3/2"},
		{"-time", "0.75"},
		{"-time", "1", "-p", "43"},
		{"-time", "1", "-launch", strings.TrimSpace(string(raw)) + " 0"},
	} {
		var out bytes.Buffer
		base := []string{"-cert", path, "-launch", strings.TrimSpace(string(raw))}
		err := run(append(base, args...), &out, io.Discard)
		if err == nil || out.Len() != 0 {
			t.Fatalf("%v published a forecast", args)
		}
		if _, err := os.Stat(path); !errors.Is(err, os.ErrNotExist) {
			t.Fatalf("%v left a certificate", args)
		}
	}
}

func TestNoOverwrite(t *testing.T) {
	path := filepath.Join(t.TempDir(), "existing")
	if err := os.WriteFile(path, []byte("first"), 0600); err != nil {
		t.Fatal(err)
	}
	if err := save(context.Background(), path, []byte("next")); err == nil {
		t.Fatal("overwrote certificate")
	}
	if b, err := os.ReadFile(path); err != nil || string(b) != "first" {
		t.Fatal("lost original")
	}
}
