# R8-C · Output size from changes of coordinate order

Version 1 · 24 December 2026 · TB-244 · [Question](R8-A.md#1-the-two-questions)
· [Comparison](../PRIOR_WORK.md#tb-244--can-order-exchanges-replace-the-zero-spin-test)
· [Lean](../ThreeBody/OrderExchange.lean) · [Contract](../scripts/contracts/OrderExchange.lean)

**Paper theorem.** Away from launch, a short edge forces either a nearby change in
coordinate order involving a short edge, or a nearby boundary of
ordinary motion. The time allowance is proportional to the initial
edge length to power `3/2`. The constants depend only on the masses.
This works even at zero angular momentum. It replaces the extra
accumulated-potential test in [R8-B](R8-B.md) **by changing the events**.

## 1. The arithmetic question

Use positive masses, distinct launch positions, arbitrary velocities
in three dimensions and gravity one. As in R8-B reverse velocities
for negative dates. Write `H=|T|`, `[0,B)` for the forward ordinary
interval, `0≤H<B`, and `r` for the shortest distance at `H`.

An **exchange** `(s,l)` means that at `0<s<B` the difference of
one Cartesian coordinate of two bodies **changes sign**, and their
Euclidean separation at `s` is `l`. Tangencies and permanently equal
coordinates do not count. Fix the three axes once. Include the
additional event `(B,0)` if `B` is finite. Put

```
Q = inf ( {1} ∪ { l + |s−H|^(2/3) : (s,l) an event } ).
```

For explicit rational inputs of total binary length `L`,

```
       2^−O(L+1) min(1,r)  ≤  Q  ≤  2^O(L+1) min(1,r).        (1)
```

Consequently the **Size** part of general prediction is equivalent
to one polynomial bound on `log₂(1/Q)`. Unlike a real-time minimum
gap bound this charges an event only if its date is also exceptionally
close to the query. The gap charged at an exchange belongs to the
two bodies **exchanging order**, even if another pair is closer.

On the integer inputs at time one of [R8-A](R8-A.md), it suffices
to pose this separation question for just **one coordinate of one
pair**, say the first component of `q₁−q₀`, together with the ordinary boundary. Permute
bodies and axes, translating all initial positions by the negative
of the new body 0's position. Each transformed launch is integral
of length `O(L+1)`, with the same physical distances and lifetime.
Use the fixed-pair separation bound on each of the nine choices.
The converse is immediate by restricting the event set. R8-A §3
transfers Size itself between these integer and general rational inputs.

## 2. How long can the same labels remain extreme?

Choose a group consisting of a pair or all three bodies. In each
coordinate `k` let `i_k,j_k` be distinct labels attaining the minimum
and maximum within the group. Write

```
F = Σ_k (q_{j_k,k} − q_{i_k,k}),       u = min_i m_i,
Λ = √(72 max_i m_i / u),              τ(A) = √(8 A³/u).
```

The sum of the three widths dominates every distance within the group
and is at most three times its diameter. Consider an ordinary segment
of duration `d` with those same labels extreme throughout, including
ties. Suppose `F(0)≤A`, `F′(0)≤0`, and every outsider stays at least
`Λ A` from every group member. Then

```
             F(t) ≤ A throughout,          d < τ(A).            (2)
```

This is the [Lean contract](../scripts/contracts/OrderExchange.lean)
in Cartesian components. Its outsider condition is slightly weaker,
using the actual outside mass rather than the maximum.

**Proof.** While `F≤2A`, in one axis write `w=q_{j,k}−q_{i,k}≥0`
for the width. The high body pulls the low one inward by at least
`u w/F³` in that coordinate, and conversely. Each other group
member pulls inward or has zero component. An outward term due to
an outsider of mass `m` at distance `R` has magnitude at most
`m/R²≤u/(18 F²)`. Even allowing three such errors per end gives

```
w″ ≤ −2u w/F³ + u/(3 F²),       F″ ≤ −u/F² ≤ −u/(4 A²).
```

Different axes can use different labels. The derivatives are of
fixed linear combinations; no differentiation of a maximum at a
switch is needed. Twice integrating the last bound gives
`F(t)≤A−u t²/(8 A²)` up to a first hit of `2A`. That hit is
impossible, so the estimate holds throughout. Strict positivity
of `F` proves (2).

## 3. At most two applications

For real data take

```
A = 3r,        D = 3(Λ+1)A,         Δ = τ(A)+τ(D).
```

If `H>Δ` and `B>H+Δ`, we show that an exchange has

```
                 |s−H| ≤ Δ,         l ≤ D.                    (3)
```

Ordinary solutions are real analytic by the analytic ODE theorem
away from the diagonals. On this compact ordinary window each of
the nine differences therefore either vanishes identically or has
finitely many zeros. Between sign changes choose a fixed weak ordering
per coordinate, breaking permanent ties consistently. A tangency
preserves that weak ordering. At an exchange the old labels are
still extreme at the instant of the tie, so (2) applies on closed
pieces. From a starting time that is not an exchange within the
chosen group, choose the direction of time making its initial
`F′≤0`. Time reversal preserves Newton's equations. If an exchange
within the group occurs at the starting time, just use that event.

**First group: a shortest pair at H.** Its span is at most `A`.
Stop at once if either distance to the third body is at most `Λ A`.
Otherwise, in the chosen direction stop at the first exchange within
the pair or the first time an outside distance falls to `Λ A`.
One stop must occur within `τ(A)` by (2), and the pair length at
the stop is at most `A`. On a pair exchange this proves (3).

**Second group: all three bodies.** At the other stop the triangle
inequality bounds the diameter by `(Λ+1)A`, so the full span is at
most `D`. Choose the direction anew. With no outsider to check,
(2) forces an exchange within `τ(D)`, with full span still at most
`D`. This proves (3) even if the direction reversed, the exchanging
pair changed, or the original order was tied on a whole axis.

If `H>Δ` but `B≤H+Δ`, the finite boundary supplies the required
event with `l=0`. This argument does not impose a future ordinary
margin. It proves existence of a nearby event, not a prescription
for continuing a numerical solution past the request.

## 4. Bit comparison and limits

The upper bound follows since `D/r` and `Δ/r^(3/2)` are at most
`2^O(L+1)` by the displayed formulas. When `0<H≤Δ`, rational
height gives `2^−O(L+1)≤H≤2^O(L+1) r^(3/2)`, so `Q≤1` suffices.
At `H=0`, initial rational separation gives the same conclusion.

Conversely, with `ρ=min(1,r)` all speeds are at most `2^O(L+1)/√ρ`
until the first drop of some distance to `ρ/2` in either direction.
Indeed energy is bounded at launch by rational height, the potential
on that segment is at most `2^O(L+1)/ρ`, and the smallest mass is
at least `2^−O(L+1)`. The drop takes at least `2^−O(L+1) ρ^(3/2)`
time by relative speed. A finite boundary cannot intervene without
such a drop by ordinary continuation on a bounded separated set.
Thus each event has either `l≥ρ/2` or time cost at least
`2^−O(L+1) ρ`, proving (1).

The proof of (2) is checked from the component equations, including
the conditional curvature estimate and first-exit step. Event
selection, time reversal, (3) and the bit comparison are paper
arguments. No result here bounds the number of exchanges by a
polynomial, computes them as free data, or establishes a rational
separation theorem. An arithmetic proof of the bound in §1, or
a sequence violating it, is still needed. [Side](R8-A.md) is a
separate computational question even when the output is short.
