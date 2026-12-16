package main

import (
	"runtime"
	"sync"
)

// Affine update: advance by s ticks of free drift, then add fixed
// position and velocity corrections. The corrections come only from
// the previous sweep. compose(a,b) applies a before b.
type drift struct{ s, x, y, u, v *z }

func compose(a, b drift) drift {
	return drift{
		add(a.s, b.s),
		add(add(a.x, mul(b.s, a.u)), b.x),
		add(add(a.y, mul(b.s, a.v)), b.y),
		add(a.u, b.u), add(a.v, b.v),
	}
}

// Exclusive scan by a balanced up/down tree. The tree is evaluated on
// one worker; no nonlinear cell proposal depends on a same-round neighbor.
func starts(launch node, corrections []drift) []node {
	n := len(corrections)
	tree := make([]drift, 4*n)
	var up func(int, int, int)
	up = func(i, l, r int) {
		if l+1 == r {
			tree[i] = corrections[l]
			return
		}
		m := (l + r) / 2
		up(2*i, l, m)
		up(2*i+1, m, r)
		tree[i] = compose(tree[2*i], tree[2*i+1])
	}
	up(1, 0, n)
	out := make([]node, n)
	var down func(int, int, int, drift)
	down = func(i, l, r int, before drift) {
		if l+1 == r {
			out[l] = node{x: before.x, y: before.y, u: before.u, v: before.v}
			return
		}
		m := (l + r) / 2
		down(2*i, l, m, before)
		down(2*i+1, m, r, compose(before, tree[2*i]))
	}
	down(1, 0, n, drift{num(0), launch.x, launch.y, launch.u, launch.v})
	return out
}

// Parareal, Gander–Vandewalle (2.2). The first guesses are ballistic.
// Return the last fine cells even if they disagree: advance charges
// both mismatches, and the independent checker decides acceptance.
func simultaneous(launch node, Q *z, bits uint, count int, sweeps uint) []cell {
	corrections := make([]drift, count)
	for i := range corrections {
		corrections[i] = drift{pow(uint(i / 16)), num(0), num(0), num(0), num(0)}
	}
	cells := make([]cell, count)
	workers := min(count, runtime.GOMAXPROCS(0))
	for pass := uint(0); pass < sweeps; pass++ {
		guess := starts(launch, corrections)
		var wg sync.WaitGroup
		for id := range workers {
			wg.Add(1)
			go func() {
				defer wg.Done()
				for i := id; i < count; i += workers {
					n, s := guess[i], corrections[i].s
					c := propose(n, s, Q, bits)
					if pass+1 == sweeps {
						cells[i] = c
						continue
					}
					// Fine endpoint minus ballistic endpoint, including
					// truncation of the normalized constant coefficient.
					corrections[i] = drift{s,
						sub(mul(s, sum(c.x)), add(n.x, mul(s, n.u))),
						sub(mul(s, sum(c.y)), add(n.y, mul(s, n.v))),
						sub(sum(derivative(c.x)), n.u),
						sub(sum(derivative(c.y)), n.v)}
				}
			}()
		}
		wg.Wait()
	}
	return cells
}
