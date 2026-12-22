# R25-dates · One observed coordinate at several dates

Version 1 · 22 December 2026 · TB-227 · [Register](../RESEARCH.md) ·
[Comparison](../PRIOR_WORK.md#tb-227--seven-derivatives-of-one-coordinate-at-several-dates)

Can eight scalar readings carry the eight algebraic degrees of a
centered spatial state at **fixed** energy and angular momentum?
[R25](R25.md) addresses generic rank and inversion. A full-phase
generic result alone does not answer this question on any given fiber.

## Result

Take masses 1, 2, 3 and gravity 1, energy 148343/60 and angular
momentum (180,90,0). Use y, the third centered coordinate of the
first body. Write J(u) for its value and its first seven physical
derivatives at u. On this level and every sufficiently nearby level:

1. The achievable J(0) include an open ball. On an ordinary arc
   through a state on the level, no nonzero polynomial with real
   coefficients vanishes identically on J if and only if every Cartesian
   polynomial identity on the arc holds on the whole level.
2. Choose n ≥ 1 rates bᵢ. There is no nonzero polynomial identity
   in s,t and the 8n entries J(s+bᵢ t) over all admissible dates
   **if and only if** that one-state condition holds and the rates
   are pairwise distinct. One arc works for every such list.
3. With s fixed, prescribe a countable family of finite lists of
   distinct nonzero real rates. There is one launch such that every
   ordinary arc through it, with s the launch date, has no nonzero
   polynomial identity in t and the 8n entries for each listed test.
   A zero rate would give a constant reading; a repeated rate gives
   identical readings.

These are polynomial identities of functions. Differentiate **before**
sampling, even at a stationary slot. [Lean proof](https://github.com/stefan-ernst/three-body-lean/tree/d6e2adc5e7d46d99f5dbf00513e9f09932278ad2/albouy/problem3/dates/lean/jet)
and [independent physical statements](https://github.com/stefan-ernst/three-body-lean/blob/d6e2adc5e7d46d99f5dbf00513e9f09932278ad2/albouy/problem3/dates/lean/jet/JetAudit.lean).

## A rank test at the specified level

At the [rational launch](R24-launch.md), the consecutive gaps are
(3,0,0), (−3,4,0), with rates (30,0,0), (−30,40,30). Lift by the
three scaled inverse lengths R = 60/r, initially 20,12,15. Use
the 15 outputs

```
R² |edge|²  (three entries),   360 H,   6 L,
6 · 216000^j · D^j y,  j = 0,…,7.
```

The multiplier 216000 = 60³ clears the inverse-cube denominators.
For instance the scaled rate of R is −60 R³ times the inner product
of the gap and its physical rate. The product rule generates the
eight rows. Compute an integer multiple of each inverse-Jacobian
column by rational elimination. The Lean kernel checks the action
of the strict differential on all fifteen proposed integer vectors
against nonzero multiples of the fifteen unit directions. No external
rank computation is a proof input.

The inverse function theorem gives open image in all fifteen outputs.
Hold the first three at 3600; positivity identifies the physical
reciprocals. Holding the next four fixed now gives open image in
the eight jet entries. This argument admits nearby levels, with no
claim about all spin directions or all mass triples.

## Why this gives an equivalence

The Newtonian phase derivation gives polynomial representatives for
all eight readings on the distance lift. Substitute them slot by slot
in [Duff's Several Dates A and B](https://github.com/flyryan/three-body-lean/tree/8f22ebf4c4/albouy/problem3/dates).
The independent comparison states let every slot vary in an open ball.
Together with the free clock variables this forces the polynomial to
be zero.

Conversely a moving-origin test implies one-slot independence.
Adjoining the distance roots and their inverses is algebraic, so the
lift has transcendence degree twelve. Each strict descent of primes
adds a free reading by Duff's `Radial.lift`. Eight free readings leave
height at most four for the prime orbit ideal. A proper inclusion
above the prime level ideal of height four is therefore impossible.
No global inverse is used.

For TB-1 this excludes polynomial jet prediction between independent
slots on the indicated arcs. The proof costs a fixed finite rank
certificate plus polynomial substitution for each test. It supplies
neither a conditioned decoder nor the cost of producing the readings.
The [rational launch](R24-launch.md) supplies a determining arc for
the moving-origin test; the fixed-origin existence proof does not
say that its date zero works. The latter remains the [R24](R24.md)
question. The global order-eight inverse remains separate (TB-177).
