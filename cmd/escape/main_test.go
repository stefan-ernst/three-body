package main

import (
	"strings"
	"testing"
)

func TestEnvelope(t *testing.T) {
	for _, tc := range []struct {
		mass, time string
		bits       uint
		want       string
	}{
		{"1", "0", 0, "[8/4, 8/4]\nwidth = 0/4\n"},
		{"1/16", "1", 3, "[252/32, 256/32]\nwidth = 4/32\n"},
		{"1/1000", "2/3", 8, "[6142/1024, 6144/1024]\nwidth = 2/1024\n"},
		{"1", "1/8589934592", 64, "[147573952641216020476/73786976294838206464, " +
			"147573952641216020480/73786976294838206464]\nwidth = 4/73786976294838206464\n"},
	} {
		var out strings.Builder
		err := run(&out, []string{tc.mass}, tc.time, tc.bits, false)
		if err != nil || out.String() != tc.want {
			t.Errorf("mass=%s time=%s p=%d: got %q, %v", tc.mass, tc.time, tc.bits, out.String(), err)
		}
	}
}

func TestNoCertificate(t *testing.T) {
	for _, tc := range []struct{ mass, time string }{
		{"0", "1"}, {"2", "0"}, {"1", "-1"}, {"1", "2/0"},
		{"1", "1/4294967296"}, // twice the successful 64-bit horizon above
		{"1", "1"},
	} {
		var out strings.Builder
		err := run(&out, []string{tc.mass}, tc.time, 64, true)
		if err == nil || out.Len() != 0 {
			t.Errorf("unexpected certificate for mass=%s time=%s", tc.mass, tc.time)
		}
	}
}
