package main

import (
	"bytes"
	"math/big"
	"strings"
	"testing"

	"github.com/stefan-ernst/three-body/internal/blockrecord"
)

func TestInterpolationAndIntegral(t *testing.T) {
	// The highest mode changes sign at consecutive Lobatto nodes.
	cos := cosines()
	p := make(line, degree+1)
	p[degree].Set(unit)
	values := cos.transform(p, false)
	for i := range values {
		if values[i].CmpAbs(unit) != 0 || (values[i].Sign() < 0) != (i%2 == 1) {
			t.Fatal("bad node", i)
		}
	}
	fit := cos.transform(values, true)
	fit.add(p, big.NewInt(-1))
	if fit.norm().BitLen() > 40 {
		t.Fatal("unexpected interpolation loss")
	}

	// T₂ has mean -1/3 on [-1,1]. Integrate 3T₂ from physical time zero.
	q := make(line, 5)
	q[2].SetInt64(3)
	x := integral(q, big.NewInt(7))
	if x.endpoint(true).Int64() != 7 || x.endpoint(false).Int64() != -1 {
		t.Fatal("wrong physical integral")
	}
	d := x.derivative()
	d.add(q, big.NewInt(-4))
	if d.norm().Sign() != 0 {
		t.Fatal("wrong derivative")
	}
}

func TestUntruncatedProduct(t *testing.T) {
	p := make(line, degree+1)
	p[degree].SetInt64(1)
	q := twiceProduct(p, p)
	if q[0].Int64() != 1 || q[2*degree].Int64() != 1 || q.norm().Int64() != 2 {
		t.Fatal("lost constant or highest frequency")
	}
}

func TestCheckAndBindings(t *testing.T) {
	// Tiny positive masses at fixed separated positions: a constant
	// trial has nonzero residual below the bound and exact gap identities.
	m := new(big.Rat).SetFrac(big.NewInt(1), power(100)).RatString()
	text := "TB1L G1 0 " + strings.Repeat(m+" ", 3) + "0 0 0 1 0 0 2 0 0 0 0 0 0 0 0 0 0 0"
	l, err := blockrecord.ParseLaunch(text)
	if err != nil {
		t.Fatal(err)
	}
	q, err := prepare(l)
	if err != nil {
		t.Fatal(err)
	}
	var c arc
	for i := range c {
		c[i] = make(line, degree+1)
		if i < 18 {
			c[i][0].Set(&q.state[i])
		} else {
			c[i][0].Set(unit)
		}
	}
	c[20][0].Rsh(unit, 1)
	record := readout(l, c)
	if _, err := blockrecord.ParseForecast(text, record); err == nil {
		t.Fatal("Cheb.1 accepted as R16.1")
	}
	if _, err := blockrecord.ParseArc(text, record); err != nil {
		t.Fatal(err)
	}
	data, err := encode(record, c)
	if err != nil {
		t.Fatal(err)
	}
	decoded, err := decode(bytes.NewReader(data), record)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := check(q, decoded); err != nil {
		t.Fatal(err)
	}
	if _, err := decode(bytes.NewReader(data), record+" "); err == nil {
		t.Fatal("wrong binding")
	}
	// T_N - 1 for even N changes neither endpoint. The interior must
	// still be checked, even when the printed forecast would agree.
	decoded[9][degree].Set(unit)
	decoded[9][0].Neg(unit)
	if _, err := check(q, decoded); err == nil {
		t.Fatal("missed interior error")
	}
}
