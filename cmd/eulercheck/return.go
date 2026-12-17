package main

import "math/big"

// Enclose the vertical return in (y,dy/dθ), y=z/r. Each quarter-turn
// uses t=tan((θ-θ₀)/2)=(j+x)/64 on x ∈ [0,1]. With β=b/1000 the
// system becomes H dP/dx = B P with integer polynomials. See README.
const (
	steps  = 64
	degree = 16
	bits   = 96
	minH   = 1000 * steps * steps * steps * steps
)

var scale = new(big.Int).Lsh(big.NewInt(1), bits)

type equation struct {
	h [5]int64
	b [2][3]int64 // off-diagonal entry of each row
}

func quadrant(b, c, s, j int64) (eq equation) {
	u := [3]int64{steps*steps + j*j, 2 * j, 1}
	v := [3]int64{
		5*u[0] + 4*(c*(steps*steps-j*j)-2*s*steps*j),
		5*u[1] - 8*(c*j+s*steps),
		5 - 4*c,
	}
	for i := range u {
		for k := range v {
			eq.h[i+k] += 1000 * u[i] * v[k]
		}
		eq.b[0][i] = 2 * steps * 1000 * v[i]
		eq.b[1][i] = -2 * steps * (1000*v[i] + 35*b*u[i])
	}
	return eq
}

type column [2][degree + 1]big.Int

// Coefficient of x^n in BP-HP', including the high-degree tail.
func (eq *equation) defect(p *column, row, n int) *big.Int {
	d := new(big.Int)
	for i, v := range eq.b[row] {
		if k := n - i; 0 <= k && k <= degree {
			d.Add(d, new(big.Int).Mul(big.NewInt(v), &p[1-row][k]))
		}
	}
	for i, v := range eq.h {
		if k := n + 1 - i; 1 <= k && k <= degree {
			d.Sub(d, new(big.Int).Mul(big.NewInt(int64(k)*v), &p[row][k]))
		}
	}
	return d
}

// Every entry of the true matrix lies within err/scale of m[i][j]/scale.
type enclosure struct {
	m   [2][2]big.Int
	err big.Int
}

func (eq *equation) transfer() (a enclosure) {
	for j := range 2 {
		var p column
		p[j][0].Set(scale)
		for n := range degree {
			for i := range 2 {
				d := eq.defect(&p, i, n)
				p[i][n+1].Quo(d, big.NewInt(int64(n+1)*eq.h[0]))
			}
		}
		for i := range 2 {
			for k := range p[i] {
				a.m[i][j].Add(&a.m[i][j], &p[i][k])
			}
			var sum big.Int
			for n := 0; n <= degree+3; n++ {
				d := eq.defect(&p, i, n)
				sum.Add(&sum, d.Abs(d))
			}
			if sum.Cmp(&a.err) > 0 {
				a.err.Set(&sum)
			}
		}
	}
	// H ≥ minH and exp(sup ||B/H||∞) < 2 on a cell.
	a.err.Lsh(&a.err, 1)
	a.err.Add(&a.err, big.NewInt(minH-1))
	a.err.Quo(&a.err, big.NewInt(minH))
	return a
}

func compose(a, p *enclosure) (out enclosure) {
	for i := range 2 {
		for j := range 2 {
			var err big.Int
			for k := range 2 {
				x, y := &a.m[i][k], &p.m[k][j]
				out.m[i][j].Add(&out.m[i][j], new(big.Int).Mul(x, y))
				err.Add(&err, new(big.Int).Mul(new(big.Int).Abs(x), &p.err))
				err.Add(&err, new(big.Int).Mul(new(big.Int).Abs(y), &a.err))
				err.Add(&err, new(big.Int).Mul(&a.err, &p.err))
			}
			out.m[i][j].Rsh(&out.m[i][j], bits)
			if err.Cmp(&out.err) > 0 {
				out.err.Set(&err)
			}
		}
	}
	out.err.Rsh(&out.err, bits)
	out.err.Add(&out.err, big.NewInt(2)) // product truncation and outward rounding
	return out
}

func verticalReturn(b int64) enclosure {
	if b < 40 || b > 320 {
		panic("β outside transfer bound")
	}
	var p enclosure
	p.m[0][0].Set(scale)
	p.m[1][1].Set(scale)
	for _, cs := range [][2]int64{{0, 1}, {-1, 0}, {0, -1}, {1, 0}} {
		for j := range int64(steps) {
			eq := quadrant(b, cs[0], cs[1], j)
			a := eq.transfer()
			p = compose(&a, &p)
		}
	}
	return p
}
