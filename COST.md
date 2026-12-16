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
