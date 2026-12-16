# Cost of one distance query

The question is how much computation it takes to enclose one labeled
distance at a given **physical** time. The output is not a trajectory, a
count of encounters or a list of events.

## Contract (TB-10)

* Use `G = 1`. A general launch `L` is three positive masses, nine positions
  and nine velocities in labeled Cartesian order, all explicit rationals.
  A restricted family can instead supply a tag and a fixed finite list of
  rational parameters. Document the map to the exact initial state, charge
  for its use, and label this as a separate input class: even rational
  parameters may generate irrational Cartesian coordinates.
* Promise an ordinary Newtonian solution on the closed interval joining
  zero to `T`, with no pair collisions. Include `T = 0` and reverse time.
  No lower separation bound is silently supplied. If an algorithm requires
  one, give its encoding and justification or book the cost of proving it.
  State any additional energy or angular momentum conditions.
* Encode rationals by a signed binary numerator and a positive binary
  denominator, reduced, with length prefixes. Let `B` be the launch length,
  `H` the length of the time fraction and `p ≥ 0` the requested fractional
  bits. Count precision by **p**, not the length of its binary spelling.
  For integer times, `H = Θ(1 + log₂(1 + |T|))`. A large denominator costs
  bits too. No unit-cost unbounded real constants or digit oracles.
* Return dyadic endpoints `l,u` with `l ≤ r₀₁(T) ≤ u` and `u−l ≤ 2⁻ᵖ`.
  Encode the endpoint integers and shared power-of-two exponent. Include
  checkable evidence for both containment and width. Give the assumptions
  connecting that evidence to the launch. A failed check or timeout is no
  answer. A simulation agreeing to printed digits is not a certificate.

**Two different experiments.** First fix `L` independent of the requested
horizons and vary `T` at fixed `p`; report precision sweeps separately.
Second, take the worst case over promised inputs of bounded `B,H,p`,
including the slice with a fixed observation time. A bound for one launch
does not give a uniform bound over launches. The converse inference from
worst-case hardness to a time lower bound for one launch also fails.

**Accounting.** Use binary bit operations. Give the largest operand size
and the arithmetic model (e.g. schoolbook multiplication on `b` bits costs
`O(b²)`). Include input/output, precision increases, rounding, clock search,
root extraction, preprocessing, storage and certificate generation. Count
checking separately. Report peak workspace and retained data in bits.
For a cold query report `setup + query + check`. For `q` queries, report
`setup + Σ(queryᵢ + checkᵢ)` and the amortized figure. A table built for
a particular window or precision is charged to that batch, including
extensions. No free advice about future states. Distinguish the mathematical
checker from startup, parsing and elaboration by a particular proof assistant.

## What existing results count

[Doron-Arad and Mossel, v1](https://arxiv.org/abs/2612.22767v1), Definition 1,
Theorem 1 and Corollary F.3 report PSPACE-hardness of **multiplicative**
`2^(|I|^δ)` approximation for some `δ > 0` on promised collision-free planar
rational instances, even with `T = 10⁹`. The launch varies. Their small/large
distance gap around 1 can also be distinguished by sufficiently narrow
absolute enclosures on those gap instances. The two error criteria are
not generally interchangeable near zero. The v1 [source archive](https://arxiv.org/src/2612.22767v1)
checked here contained `00README.json` and `main.tex`; a commented line
names `three-body-lean.zip`. We did not locate or replay that Lean artifact.

The upstream comparisons below use flyryan's pinned revision `dcfa48c`.
They describe the upstream statements, not a fresh replay of the proofs.

* [Series](foundation/three-body-lean/docs/Series.md) gives a finite position
  test inside a flight, including specified binary continuations. The clock
  has to be inverted. Two position balls of radius `ε` give a distance
  interval of width at most `4ε` by the triangle inequality, before any
  rounding of endpoints. Allocate a rounding margin for dyadic output.
* [Horizon](foundation/three-body-lean/docs/Horizon.md) and
  [Plan](foundation/three-body-lean/docs/Plan.md) give an advance budget
  with nonzero angular momentum. The exhaustive count is at most
  `4(S+1)²(n+1)N(S)` vector terms for step limit `S`, grid size `n` and
  longest series length `N(S)`. [Reuse](foundation/three-body-lean/docs/Reuse.md)
  describes `(2S+1)N(S)` stored terms for both directions with a shared
  first series, and `d(S)+2d(n)` search comparisons plus final checks,
  with `d` binary digit length. Comparisons can evaluate long polynomials;
  term counts alone omit bit lengths, rounding and retries.
* [Fast forecast draft, Theorem AA](foundation/three-body-lean/docs/drafts/fast_forecast.md)
  proposes polynomial bit work under additional scale assumptions, including
  masses in a fixed compact positive interval. With nonnegative energy and
  nonzero angular momentum it proposes polynomial dependence on time
  **length in bits**; for negative energy it charges a term proportional
  to elapsed time times `|E|^(3/2)`. Proximity to total collapse also
  matters. This is a draft, distinct from the checked term budgets.
  The fixed-time hard instances permit unbounded mass ratios.

## Parabolic control (TB-19)

**Launch.** Take the mass-centered unit triangle from `Circular.a` and its
quarter-turn `Circular.b`. At zero the positions are `a` and velocities
are `2√(M/2) b` for total mass `M`. This fixes phase, orientation, drift
and length scale. [Parabolic.solves](ThreeBody/Parabolic.lean) supplies the
global solution. The inputs are the tag for this family and three positive
rational masses, not rounded Cartesian states. No square roots or orientation
recovery are needed for a distance query.

**Eliminate the clock.** For `x = r−1 = s² ≥ 0` the equation for `s` gives
`2x(x+3)² = 9MT²`. The left side strictly increases on `x ≥ 0`. Squaring
loses the sign of `s` but preserves the unique distance, even for negative
time. This calculation does not recover a signed phase for the whole state.

Use the common denominator representation `(a/d,b/d,c/d)` of the masses
and time `t/e`. Put `Q = 2ᵖ`, `A = 9(a+b+c)t²`, and `R = A Q³`. Define

```text
F(k) = 2 d e² k (k+3Q)².
```

`F(k) ≤ R < F(k+1)` certifies `r ∈ [(Q+k)/Q,(Q+k+1)/Q)`. Equality goes
to the lower endpoint. Because `F(k) ≥ k³`, the initial upper bound
`2^N` suffices for `N = 1 + floor(log₂(R)/3)` using integer log with
`log₂(0) = 0`. Test each bit of `k` from high to low, keeping it exactly
when the resulting candidate satisfies `F(k) ≤ R`. Even at `t=0` this
terminates (one comparison). No intermediate physical times are queried.

**Formal guarantees.** In [DistanceCertificate.lean](ThreeBody/DistanceCertificate.lean),
`side_unique` identifies the branch; `initial_upper`, `search_spec` and
`answer_correct` prove the initial bound, inductive search invariant and
end-to-end result. `steps_le` proves `N ≤ p + floor(log₂(A)/3) + 1`.
`verify` checks the actual interval and agreement with the reference
search using the two adjacent tests, without repeating the search.
`Play.lean` includes a negative-time dyadic boundary case.

**Bit estimate.** Let `L = 1+B+H+p`. Reducing a fixed number of fractions
and forming the common denominator by gcd/lcm take `O(B²+H²)` bit operations
with classical arithmetic on compact inputs. Retain `O(B)` launch bits.
The common denominator divides the product of three denominators. Hence
`A` has `O(B+H+1)` bits, `N = O(L)` and every candidate, product and
endpoint has `O(L)` bits. Each comparison takes `O(L²)` bit operations
by schoolbook arithmetic. The search therefore takes `O(L³)` bit operations
and `O(L)` working bits in an iterative implementation. The certificate
has `O(L)` bits and its two checks cost `O(L²)` bit operations. Decimal
I/O of canonical integers fits the same bound by elementary conversion.
Count extra input text if accepting redundant digits or unreduced fractions.
These are algorithmic upper bounds; the bit estimates are a paper analysis,
not formal runtime theorems about `math/big` or the Lean kernel.

For a fixed launch, precision and integer `T`, the number of search steps
is at most logarithmic in `2+|T|`. Bit work need not be logarithmic.
For the [Go replay](README.md#run-a-direct-prediction-go-124-and-lean)
at `T = 2¹⁰⁰`, masses `1,2,5` and `p = 64`, the offset is
`7134336677672668707524229349517226858218`, with 133 comparisons.

## Changing shape (TB-20)

**Launch-only evaluation.** The [isosceles launch](README.md#a-triangle-that-changes-shape)
has rational initial data for rational `0 < μ ≤ 1`. Use only the forward
ray `t ≥ 0`. The exact half-base acceleration is
`F(x,y) = −μ/(4x²) − μx/(x²+y²)^(3/2)`. Use the positive square root.
The [inverse-square comparison](ThreeBody/EscapeBounds.lean) bounds it
between `−2μ/(1+t)²` and `−(μ/36)/(1+t)²`. Integrating twice from launch
gives two functions of the form `1+at+b log(1+t)` for the half-base.
For the base, bounding the natural logarithm below by `t/(1+t)` and
above by `t−t²/(2(1+t))` gives

```text
U = 2 + 6t,    D = μt²/(1+t)
U − 4D ≤ B(t) ≤ U − D/36.
```

The [Go command](cmd/escape/main.go) rounds outward on the `Q = 4·2ᵖ`
grid. With `μ=a/d, t=n/e`, the [Lean evaluator](ThreeBody/EscapeCertificate.lean)
uses the common denominator `36de(e+n)` and numerators
`36d(2e+6n)(e+n) − ka n²` for `k=144,1`. It floors the lower and ceils
the upper after scaling by `Q`. The kernel checks both dyadics and rejects
a gap larger than four units. Before rounding the width is `143D/36`;
rounding adds less than `2/Q`. For fixed positive mass this width grows
linearly at large times. More arithmetic precision cannot remove it.

| Common mass | Physical time | Requested bits | Rounded width | Result |
|---|---:|---:|---:|---|
| 1/16 | 1 | 3 | 4/32 | passes |
| 1 | 2⁻³³ | 64 | 4/2⁶⁶ | passes |
| 1 | 2⁻³² | 64 | 16/2⁶⁶ | fails |
| 1 | 1 | 0 | 8/4 | fails |
| 2⁻¹⁶⁸ | 2¹⁰⁰ | 64 | 1/2⁶⁶ | passes, different launch |

The last row tests large integers, not fixed-launch horizon scaling:

```sh
go run ./cmd/escape -time 1267650600228229401496703205376 -bits 64 -lean 1/374144419156711147060143317175368453031918731001856 | lake env lean --stdin
```

With `L = 1+B+H+p` as above, setup reduces one mass fraction and retains
`O(B)` bits. Each attempt and each mathematical check uses a fixed number
of arithmetic operations on `O(L)`-bit integers, including normalization
and quotient/remainder for rounding. With schoolbook arithmetic budget
`O(B²)` setup, `O(L²)` per query and `O(L²)` per check, `O(L)` working
bits and certificate bits. There is no clock inversion or trajectory
precomputation. These estimates exclude proof-assistant overhead.

**Three-measurement evaluation.** [Flight.jump](ThreeBody/EscapeLog.lean)
uses actual inputs at `s−1, rs−1, r²s−1` for `s,r ≥ 1`, targeting `r³s−1`.
For rationals the readout takes a fixed number of additions and products.
To bound the error without a logarithm oracle, choose `N ≥ 0` with
`s ≤ 2ᴺ` by bit lengths; `log s ≤ N log 2 ≤ N`. If each input is known
within `ε`, use the rational radius
`(4r+4)·96μ(2+N)/s + (4r+3)ε`, then round outward and test the width.
The arithmetic after obtaining the inputs has quadratic schoolbook cost
in their combined bit length plus `B+H+p` for a given rational grid.
No clock inversion is needed. Charge the cost of producing and validating
all three inputs **in addition**. The [worked proof](Play.lean) assumes
those measurements; the launch-only bound above cannot supply them at
unit mass. No end-to-end speedup follows from the jump alone.

## Replay protocol (TB-16)

1. Publish exact launch inputs, source revision, toolchain, hardware,
   worker count and memory/time limits. Include the tagged parabolic
   control and a separate changing-shape launch with a justified horizon.
2. Run `T = 0, 1, 2, 4, …, 2^j` up to the promised limit, initially at
   `p = 64`, then repeat selected times at `p = 32, 128, 256`. Use the
   same inputs and required interval widths for both methods.
3. Compare against a validated sequential baseline, e.g. interval Taylor
   integration with local remainder and roundoff enclosures. Check both
   certificates and interval overlap. Record failures and the last
   certified time; do not substitute a floating-point run for a missing bound.
4. Use Go on one CPU worker for the reference. Report cold and reused
   setup, median and range over at least five timed runs, per-query and
   verification times, peak memory, maximum working precision, step or
   comparison counts, certificate sizes and widths. Separate batch throughput
   from single-query latency. Include transfers if testing a GPU backend.
   Timings and the number of intervening events are not complexity proofs.
