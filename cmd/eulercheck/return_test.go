package main

import (
	"math/big"
	"testing"
)

func TestSymmetricForce(t *testing.T) {
	m, x, _ := launch(118, 16)
	x[0][1], x[1][1] = .5, -.5
	f := m.field(x)
	if f[2][3] != 0 || f[2][4] != 0 {
		t.Fatalf("axial body acquired an in-plane acceleration: %v", f[2][3:5])
	}
}

// For β=0 the angle equation becomes y”=-y. Its exact transfer
// from 0 to 2 atan(t) is rational at every cell endpoint.
func TestOscillatorEnclosure(t *testing.T) {
	var p enclosure
	p.m[0][0].Set(scale)
	p.m[1][1].Set(scale)
	for j := int64(1); j <= steps; j++ {
		eq := quadrant(0, 0, 1, j-1)
		a := eq.transfer()
		p = compose(&a, &p)
		c, s := steps*steps-j*j, 2*steps*j
		den := big.NewInt(steps*steps + j*j)
		for row, expected := range [2][2]int64{{c, s}, {-s, c}} {
			for col, x := range expected {
				diff := new(big.Int).Mul(&p.m[row][col], den)
				diff.Sub(diff, new(big.Int).Mul(scale, big.NewInt(x)))
				if diff.Abs(diff).Cmp(new(big.Int).Mul(den, &p.err)) > 0 {
					t.Fatalf("exact oscillator outside enclosure at cell %d", j)
				}
			}
		}
	}
}
