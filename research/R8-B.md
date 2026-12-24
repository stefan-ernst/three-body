# R8-B · When can a short date see an exceptionally small gap?

Version 1 · 24 December 2026 · TB-243 · [Question](R8-A.md#1-the-two-questions)
· [Comparison](../PRIOR_WORK.md#tb-243--are-close-endpoints-timed-pair-minima)
· [Lean](../ThreeBody/EndpointTurn.lean) · [Contract](../scripts/contracts/EndpointTurn.lean)

**Paper result.** At nonzero angular momentum the number of bits
lost to a close endpoint is, up to an additive linear input cost, the
number lost to the **depth and timing together** of a pair minimum
or collision. At zero angular momentum one additional quantity suffices:
the logarithm of the integral of the positive potential. This extra
quantity is necessary for a uniform bound too. No lower bound on the
distances during the intervening motion is assumed.

## 1. Two arithmetic questions

Take the ordinary rational inputs of [R8-A](R8-A.md), total binary
length `L`, gravity one. Reverse launch velocities for negative dates,
write `H=|T|`, and use the freely moving center frame. Let `[0,B)` be
the maximal forward ordinary interval, `H<B`. Write `r` for the
minimum pair distance at `H`, and `g=log₂⁺(1/r)` (rounding costs
one bit). Put

```
U = Σ_{i<j} m_i m_j / r_ij,        W = 1 + ∫₀ᴴ U(t) dt.
```

The **events** `(s,l)` are all local minima of individual pair
distances at `0<s<B`, with the value of that pair as `l`. Include
non-strict minima. If `B` is finite also include `(B,0)`. Define

```
Q = inf ( {1} ∪ { l + |s−H|^(2/3) : (s,l) an event } ),
e = log₂(1/Q).
```

Future events are properties of the same maximal ordinary solution;
no continuation through collision is used. They matter for a query
on the way **in**. An isolated close encounter at the wrong date
does not by itself increase `e`.

**Theorem.** Uniformly over the rational inputs, with absolute
constants and centered angular momentum `J`,

```
e ≤ g + O(L+1),                       log₂ W ≤ g + O(L+1),      (1)
g ≤ 9 e + O(L+1+log₂ W),                                         (2)
J ≠ 0  ⇒  log₂ W = O(L+1),          |g−e| = O(L+1).            (3)
```

Thus [Size](R8-A.md#1-the-two-questions) is equivalent to both:

* **Timing.** Is `e` bounded by one polynomial in `L`? Equivalently,
  can we rule out simultaneous superpolynomial bit loss in the
  depth and in the distance of the event time from the rational date?
* **Accumulation.** When `J=0`, is `log₂ W` polynomially bounded in `L`?

These can also be asked just on the R8-A integer launches at time
one: (1)–(3) hold there directly, and Size transfers in both directions
by R8-A §3. No arithmetic restriction on event times is implicit.
Zero spin is an exact rational test. Its remaining question concerns
planar motion, including a possible line: with Jacobi vectors `x,y`
and reduced masses `μ,ν`, `μ x×ẋ + ν y×ẏ = 0`. For independent `x,y`,
both velocities lie in their span (take scalar products with `x,y`);
for dependent `x,y` their perpendicular velocity components are
dependent. The initial plane is invariant by reflection and uniqueness.

## 2. Why either cost forces a large explicit answer

Below `C` denotes a positive bound of the form `2^O(L+1)` that may
increase finitely many times. It absorbs all masses, reduced masses,
their reciprocals, the centered initial data, `H+1`, inverse initial
separations, energy magnitude `|E|`, and `|J|`. These bounds follow
by rational arithmetic and initial energy; at `H>0` also `1/H≤C`.
No reciprocal of a small nonzero energy is needed.

Write `I=Σ m_i |q_i|²`, `D=Σ m_i q_i·v_i`, `K=Σ m_i |v_i|²/2`.
The ordinary identities are

```
E=K−U,       I′=2D,       D′=2E+U=E+K.
```

At `H`, energy bounds speeds by `C/√min(1,r)`.
The [endpoint inequality](R8-A.md#2-exactly-what-can-be-too-large-to-write)
bounds positions by the same expression after enlarging `C`.
Thus `W=1+D(H)−D(0)−2EH ≤ C/min(1,r)`. In particular Accumulation
can be stated purely at the endpoint as a bound on `log₂(1+|D(H)|)`.

Now let `ρ=min(1,r)`. Until some distance drops to `ρ/2`, all speeds
are at most `C/√ρ`. Thus a drop to that level takes at least
`ρ^(3/2)/C` in either direction, by the triangle inequality. The same
lower bound applies to the distance in time to a finite ordinary
boundary: otherwise positions and velocities remain bounded and
separated there and local existence extends the solution. Every event
therefore has either `l≥ρ/2` or `|s−H|≥ρ^(3/2)/C`. This gives
`Q≥ρ/C`, proving (1), including positivity without a finiteness
assumption on the number of events.

## 3. A tiny endpoint without a nearby turn

For `H=0` the assertion follows from launch height. Otherwise choose
any `0<δ≤1/(CW)^10`, increasing the absolute input bound `C` as
necessary. In particular `δ<H`. We claim

```
r ≤ δ^6    ⇒    Q ≤ 2δ^(2/3).                                  (4)
```

If `B≤H+δ` the boundary gives the result. Otherwise work on the
ordinary interval `[H−δ,H+δ]`. By averaging on the left half, there
is a single `a∈(H−δ,H)` with `U(a)≤W/δ`. Equivalently apply the
mean value theorem to `D(t)−2tE` ([sample](../ThreeBody/EndpointTurn.lean)).
Every gap there is at least `δ/(CW)>δ²`.

Suppose no pair has a local minimum of value `≤δ²` in `(a,H+δ)`.
Then each pair of length `≤δ²` at `H` stays **at most its length
at H** until `H+δ`. Indeed if it became larger, minimizing on the
closed interval from `a` to that later date gives an interior local
minimum, a contradiction. This compactness step needs no derivative
sign or transversality.

We use the elementary bound

```
0 ≤ F ≤ A,   F″ ≥ k   on an interval of length d   ⇒   k d² ≤ 8A.  (5)
```

Subtract a quadratic of curvature `k` and compare the midpoint
with the chord. The Lean proof uses three mean value comparisons.

**Two short pairs.** All distances then stay below `2δ²` on the
right half by the triangle inequality. Thus `I≤Cδ⁴` there, since
`I=Σ_{i<j} m_i m_j r_ij² / Σ m_i`. Also `I″=4E+2U≥1` by the
mass and energy bounds. This contradicts (5) with `d=δ`. There
is no need for a separate event for minimum total size.

**Only one short pair.** Write `x` for its displacement, `l=|x|`,
`y` for the vector from its center to the third body and `M` for the
pair mass. Then `l≤r≤δ⁶` on the right half, and `|y(H)|≥δ²/2`.
The latter uses the other gaps at `H`, not their future values.
At `H`, `|D|≤CW` by the integrated identity, and
`μ l |ẋ|≤C√r` by energy. The Jacobi split and the three-dimensional
dot/cross identity give

```
ν² |y|² |ẏ|² = (D−μ x·ẋ)² + |J−μ x×ẋ|².
```

Hence `|ẏ(H)|≤CW δ⁻²`. For the next `d=δ⁶` units of time, while
`|y|≥δ²/4`, the other two distances are at least `δ²/8`. The
internal force cancels from the pair center acceleration. Therefore
`|ÿ|≤Cδ⁻⁴`, the speed stays at most `CW δ⁻²` after increasing `C`,
and displacement is at most `CW δ⁴<δ²/4`. First exit is impossible.

For clarity the ordinary relative acceleration is
`ẍ=−M x/l³+F`, with `|F|≤Cδ⁻⁴` on this short interval. Set
`U_out=U−μ M/l≥0`. Then

```
(l²/2)″ = |ẋ|² − M/l + x·F
        = M/l + (2E+2U_out−ν|ẏ|²)/μ + x·F
        ≥ 1/(Cδ⁶) − C W² δ⁻⁴ − Cδ²  ≥  8.
```

All absorptions here follow by taking `C` in the initial restriction
on `δ` larger than the finitely many input bounds; for instance
`C²W²δ²` can be made arbitrarily small. Now (5) with `A=δ¹²/2`
and `d=δ⁶` is impossible. This proves (4). In particular if
`r^(1/6)≤(CW)⁻¹⁰`, take `δ=r^(1/6)` and get `Q≤2r^(1/9)`;
otherwise `g≤60 log₂(CW)`. This proves (2).

## 4. At nonzero spin the Kepler exponent suffices

Here are the uniformity details behind (3). Compare Sundman's
[§§21–24](https://zenodo.org/records/2440705/files/article.pdf), the
pin's [inward ratio](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialRatio.lean)
and [AA2](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/fast_forecast.md).
We need only a finite horizon and ordinary time.

A nonzero component of `J` is at least `1/C` in magnitude by rational
height. Put `j=|J|²/2`. Sundman's inequality
`D²+|J|²≤2IK` follows by projecting the mass-weighted velocity
onto the configuration and its rotation about the spin axis. The
two directions are orthogonal and the latter has squared norm at
most `I`. On `I≤j/(2(1+|E|))` we have `2I D′≥D²+j`.
Consequently `I/(j+min(D,0)²)²` is nondecreasing there: for `D<0`
its derivative has sign that of `2D(j+D²−2I D′)`, and for `D≥0`
use `I′=2D`. Up to `H+1` while ordinary, `D≥D(0)−2|E|(H+1)`.
Compare the ratio with its value at the last threshold entrance
or launch. This gives `I≥1/C`, hence diameter `≥1/C`, independently
of earlier binary depths.

Choose `b≥1/C` so small that initial gaps exceed `b` and diameter
exceeds `8b` throughout. Every episode `l<b` for a specified pair
has both other gaps above `7b`. At entrance all gaps are at least
`b`, so energy bounds `|ẏ|≤C` there. Throughout the episode
`|ÿ|≤C` by exterior separation. Its length is at most `H+1` on
our truncated horizon, hence `|ẏ|≤C` after increasing `C`. This
uses neither the number of episodes nor a uniform mass-ratio assumption.
Also `l|ẋ|≤C√l` there. It follows that `|D|≤C(1+√I)` everywhere:
use the Jacobi split in an episode and energy outside. Integrating
the bounded derivative of `√(1+I)` yields `I≤C`, then `|D|≤C`,
proving the bound on `W`.

The same relative acceleration calculation now gives
`(l²/2)″≥1/(C l)` at every instant in the truncated ordinary
domain with `l<1/C`. For `r` below a sufficiently
small such threshold, take `d=3√C r^(3/2)` with `d<min(H,1)`
when `H>0`. If `B≤H+d`, use the boundary. Otherwise, unless
there is a local minimum of this pair of depth `≤r` on the open
window, it stays `≤r` on one entire half-window: if larger values
occur on both sides, minimize between them. But (5) with
`k=1/(Cr)` and `A=r²/2` rules out even one such half-window.
Thus `Q≤Cr`. Larger `r` and `H=0` are absorbed by the linear
input allowance. Combined with (1) this proves (3).

## 5. Scope

No event search is prescribed or priced as a free operation. These
are inequalities on the true solution, so no estimates of `W`, `Q`
or the orbit are supplied to a predictor. [R20k](R20k.md) charges
relative length **by value** for an algorithm. Here the logarithm
of integrated potential concerns only the output and may stay small
even with a large relative length. [R8-A](R8-A.md) still needs the
Side solver independently. The [contract](../scripts/contracts/EndpointTurn.lean)
checks the common past sample, exterior norm identity, and the
one- and two-pair turn implications under the displayed curvature
or inertia bounds. The derivation of those bounds, input heights,
spin argument and global equivalence are on paper.

What remains is arithmetic separation for the **actual** event
times and depths, and control of dilation on zero-spin rational
queries. A sequence violating either bound would rule out polynomial
explicit state output even with free computation of positions. The
existence of a very deep encounter somewhere along a real orbit,
or numerical evidence for a large number of encounters, does not
give that sequence.
