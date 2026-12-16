package main

import (
	"fmt"
	"io"
	"math/big"
	"os"
	"strings"
)

type launch struct {
	den, radius big.Int
	m           [3]big.Int
	p, v        [3][3]big.Int
}

func readLaunch(path string) (*launch, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var a launch
	fields := []*big.Int{&a.den, &a.radius}
	for i := range a.m {
		fields = append(fields, &a.m[i])
	}
	for _, grid := range []*[3][3]big.Int{&a.p, &a.v} {
		for i := range grid {
			for k := range grid[i] {
				fields = append(fields, &grid[i][k])
			}
		}
	}
	values := strings.Fields(string(raw))
	if len(values) != len(fields) {
		return nil, fmt.Errorf("expected denominator, radius, masses, positions and velocities (23 integers)")
	}
	for i, dst := range fields {
		if _, ok := dst.SetString(values[i], 10); !ok {
			return nil, fmt.Errorf("invalid integer %q", values[i])
		}
	}
	if a.den.Sign() <= 0 {
		return nil, fmt.Errorf("nonpositive denominator")
	}
	return &a, nil
}

type frame [3][3]poly
type pair struct {
	i, j       int
	edge       [3]series
	sq, weight series
	total      poly
}

func (p poly) addScaled(q poly, c *big.Int) {
	var v big.Int
	for j := range q {
		for k := range q[j] {
			p[j][k].Add(&p[j][k], v.Mul(&q[j][k], c))
		}
	}
}

// One coefficient of squared normalized separation and its inverse 3/2
// power. Keep both past series for the next deformation convolution.
func (b *pair) update(x frame, n int, unit *big.Int) error {
	s := zero(n)
	for k := range b.edge {
		e := zero(n)
		e.add(x[b.j][k])
		e.addScaled(x[b.i][k], big.NewInt(-1))
		b.edge[k] = append(b.edge[k], e)
		for r := 0; r <= n; r++ {
			s.product(b.edge[k][r], b.edge[k][n-r], 1)
		}
	}
	b.sq = append(b.sq, s.div(unit))
	if n == 0 {
		d := &s[0][0]
		if d.Sign() == 0 {
			return fmt.Errorf("zero or unresolved launch separation %d-%d", b.i, b.j)
		}
		// floor(sqrt(unit^5 / d^3)) for d = unit * distance^2.
		w := zero(0)
		r := &w[0][0]
		r.Exp(unit, big.NewInt(5), nil)
		r.Sqrt(r.Quo(r, new(big.Int).Exp(d, big.NewInt(3), nil)))
		b.weight = append(b.weight, w)
	} else {
		b.weight = append(b.weight, power(b.sq, b.weight, n, -3))
	}
	b.total.add(b.weight[n])
	return nil
}

func generateSpatial(path string, out, diag io.Writer, degree, work, accuracy int, t *big.Int) error {
	a, err := readLaunch(path)
	if err != nil {
		return err
	}
	g := new(big.Int).Lsh(big.NewInt(1), uint(work))
	guard := new(big.Int).Lsh(big.NewInt(1), uint(degree+16))
	factor := new(big.Int).Mul(g, big.NewInt(10))
	factor.Mul(factor, guard)
	unit := new(big.Int).Mul(factor, &a.den)
	var x, total frame
	for i := range x {
		for k := range x[i] {
			x[i][k], total[i][k] = zero(0), zero(degree)
			x[i][k][0][0].Mul(factor, &a.p[i][k])
		}
	}
	pairs := []*pair{{i: 0, j: 1}, {i: 0, j: 2}, {i: 1, j: 2}}
	for _, b := range pairs {
		b.total = zero(degree)
	}
	for n := 0; n <= degree; n++ {
		var f frame
		for i := range x {
			for k := range x[i] {
				total[i][k].add(x[i][k])
				f[i][k] = zero(n)
			}
		}
		for _, b := range pairs {
			if err := b.update(x, n, unit); err != nil {
				return err
			}
			if n == degree {
				continue
			}
			for k := range b.edge {
				u := zero(n)
				for r := 0; r <= n; r++ {
					u.product(b.edge[k][r], b.weight[n-r], 1)
				}
				f[b.i][k].addScaled(u, &a.m[b.j])
				f[b.j][k].addScaled(u, new(big.Int).Neg(&a.m[b.i]))
			}
		}
		if n == degree {
			break
		}
		den := new(big.Int).Mul(unit, &a.den)
		for i := range x {
			for k := range x[i] {
				var v big.Int
				if n == 0 {
					v.Mul(&a.p[i][k], big.NewInt(5))
					v.Mul(v.Sub(&a.v[i][k], &v), factor)
				}
				x[i][k] = solveScaled(f[i][k].div(den), &v)
			}
		}
	}
	if t != nil {
		u := new(big.Int).Mul(t, big.NewInt(5))
		u.Add(u, big.NewInt(1))
		l := logScaled(u, unit)
		for _, b := range pairs {
			var s big.Int
			for k := range b.edge {
				d := total[b.j][k].eval(u, l, unit, false)
				d.Sub(d, total[b.i][k].eval(u, l, unit, false))
				s.Add(&s, d.Mul(d, d))
			}
			s.Mul(s.Sqrt(&s), u)
			fmt.Fprintf(diag, "unverified T=%s pair=%d,%d distance=%s\n", t, b.i, b.j, new(big.Rat).SetFrac(&s, unit).FloatString(work*3/10))
		}
	}
	fmt.Fprintln(out, g, new(big.Int).Lsh(big.NewInt(1), uint(accuracy)))
	den := new(big.Int).Lsh(guard, uint(degree))
	for i := range total {
		for k := range total[i] {
			table(out, translate(total[i][k], true), den)
		}
	}
	for _, b := range pairs {
		table(out, translate(b.total, false), den)
	}
	return nil
}
