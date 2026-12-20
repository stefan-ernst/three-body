# Three-body prediction: results and worked examples

[Project overview](README.md) · [Open research problems](RESEARCH.md) · [Active research](ACTIVE.md) · [Paused methods and limits](archive/README.md)

## In this guide

- [Research questions and results](#research-questions-and-results)
- [Build, simulations and proof audits](#build-simulations-and-proof-audits)
- [Bounded motion](#when-all-three-stay-together), [escaping binaries](#when-two-bodies-keep-orbiting) and [repeated returns](#can-repeated-returns-be-skipped)
- [Limits of exact formulas](#which-exact-formulas-are-impossible) and [linear predictors](#which-linear-predictors-fail)
- [Spatial launch tests](#how-many-terms-for-a-spatial-launch), [flybys](#predict-through-a-flyby) and [certified distances](#certify-a-spatial-distance)
- [Direct prediction in Go and Lean](#run-a-direct-prediction-go-124-and-lean) and [a triangle that changes shape](#a-triangle-that-changes-shape)
- [Foundation checks](#checking-against-flyryans-foundation), [state reconstruction](#what-determines-the-state) and [changing the clock](#can-we-simplify-the-dynamics-by-changing-the-clock)

## Research questions and results

Newtonian gravity in three dimensions, with positive masses, `G = 1`, and
labeled bodies 0, 1 and 2. The proofs use real numbers. `Orbit.lean` is a
separate floating-point simulation.

> **Research question:** Can we compute one Cartesian coordinate as a
> differentiable function of launch, without following the orbit?
> [R1](research/R1.md) derives how its derivatives through order seven
> at a single launch would recover the complete spatial state.
> [R2](research/R2.md) gives a test for a proposed formula.
> [R3](research/R3.md) explains why a distance leaves a rotation unresolved.
> These are paper arguments with partial Lean proofs. Efficient general
> evaluation remains open.

**Exact rational launches:** [Lean proof](research/R16-integration.md) ·
[Reproduce](research/R16-integration.md#reproduction).
For some fixed rational planetary masses and a spatial box,
[`PredictionTarget.r16c`](kam/Prediction.lean) proves that one binary
machine certifies all 18 state coordinates on a positive fraction of
every sufficiently fine `2⁻ᴮ` grid. The same launches work for all
rational dates `|T| ≤ 2^⌊B/5⌋` and all precisions, in polynomial time
in grid depth, date length and precision. [R16d](research/R16d.md)
extends the date range to `exp(c 2^(B/m))` on paper.

**Try a spatial forecast:** [Go commands and two copyable launches](cmd/predict/README.md).
Predict all 18 coordinates on one signed unit block. [Replay the
certificate or reuse it across dates and nearby launches](research/R16-replay.md).
This bounded trial can return inconclusive.

**Predict a permanent exit:** [Go forecast and Lean replay](research/R18-window.md#reproduce).
For one spatial launch the diameter exceeds the threshold at `1/8`,
returns below it at `7/8` and stays above it from time `1` onward.
Body 0 escapes and bodies 1 and 2 remain a separated binary.

**Rotating variations:** [Short extensions with a fresh launch condition](paper/interval-reset.pdf).
For motion with three independent distance frequencies in space,
[R14d](research/R14d.md) shows how to check a prediction when the
remaining pair of variations rotates in a preserved analytic metric.
The algorithm needs no observations of the orbit or minimum frequency gap.

**Rotation slice:** [Predicting from a distance torus without a frequency gap](paper/slice-blocks.pdf).
The draft recovers the rotation by summing its speed in compressed
form and rotating once at the requested date. [R14c](research/R14c.md)
removes the frequency-gap assumption for three planar or four spatial
distance frequencies and gives a conditional result for three in space.

**Separating rotation:** [Count the distance frequencies before the rotation](paper/shape-drift.pdf).
When two frequencies describe the squared distances, a third can
describe the rotation of the whole system. The draft shows how to
find that rate without adding an angle to the return table.
[R14b](research/R14b.md) gives the hypotheses and isolates the
remaining pair of variations for three spatial distance frequencies.

**Local returns:** [Two incompatible returns and a way to certify both](paper/return-boxes.pdf).
For qualifying two-frequency tori, a table of local linear maps
checks a distant state without sampling the intervening orbit.
[R14a](research/R14a.md) explains why more frequencies pose a
different problem.

**Quadratic bounds:** [Checking a date without finding the normal frequencies](paper/date-metric.pdf).
The draft bounds the error of a predicted orbit using a quadratic form
chosen for the requested date. It gives two ways to find that form
on qualifying tori. [R14](research/R14.md) asks whether polynomial
growth of the remaining variations alone suffices.

**Unstable motion:** [Finding the orbit and certifying its launch](paper/restart-tube.pdf).
The draft shows how to find missing neutral directions and certify
the state under a frame condition. With one surviving hyperbolic pair
the search is eventually correct, but gives no threshold for trusting
a particular answer. [R13](research/R13.md) explains why a class of
forward error bounds cannot cheaply supply that guarantee.

**Supporting results:** [When does a vertical perturbation become visible?](paper/euler-check.pdf)
The linear return predicted all five observed crossing periods in
independent Cartesian simulations. Two smaller perturbations stayed
below threshold at all 512 samples. [Method and data](cmd/eulercheck/README.md).

**Launch constraints:** [What exact launch data can certify](paper/launch-rows.pdf).
Exact polynomial relations at launch can exclude unstable directions
from the error calculation. The draft gives a sufficient test on
analytic tori and proves a limit on prediction from rounded windows
even for bounded, collision-free motion. [R12](research/R12.md)
identifies the directions the test misses.

**Spectral windows:** [Predicting a frequency cluster without resolving it](paper/cluster-window.pdf).
The draft cancels the large launch derivatives before expanding the
series. It then computes the combined contribution of close frequencies
without separating them. A promised return up to rotation with a known
upper time bound suffices, even with unstable nearby motion.
[R11](research/R11.md) describes the remaining certification problem.

**Bounded motion:** [Finding the frequencies through a specified launch](paper/pinned-torus.pdf).
The draft gives a conditional calculation for bounded quasiperiodic
motion. It solves for frequencies and the torus together from the
initial point, without orbit samples. [R9](research/R9.md) lists the
hypotheses. [R10](research/R10.md) shows that even on one rational
periodic orbit the full derivative list can be too large to write,
and identifies smaller combinations that still recover the state.

**Escaping binaries:** [A single coefficient solve for an escaping binary](paper/turn-index.pdf).
When two bodies keep orbiting and the third escapes, the draft derives
a way to account for many turns at once. Combined with the previous
paper, the bit bound for positions, velocities and launch derivatives
is polynomial in date length and precision for each fixed rational
launch with an ordinary future in the five expanding classes. The
coefficients still encode a history. Bounded and oscillatory motion
remain open. [R8](research/R8.md) isolates the cost of close approaches.

**General construction:** [A three-body series for a specified date](paper/capped-date.pdf).
[R7](research/R7.md) gives a series for the state and the scalar's
launch derivatives on any signed collision-free arc. It solves for
blocks of coefficients without sampling intermediate dates. The cost
depends on scaled size. For a fixed launch with all three distances
tending to infinity, the paper bound is polynomial in date length and
precision. A rotating pair can still make the size bound large.

**A different series:** [What a three-body coefficient sum reveals](paper/prefix-state.pdf).
The sum of the first `2^j` terms encodes the normalized state at a
time proportional to `j`. [R4](research/R4.md) gives a polynomial
bound in `j`. If `j` is written in binary, [R5](research/R5.md)
shows on paper that even the unweighted sum is PSPACE-hard when the
rational launch varies. [R6](research/R6.md) asks what happens for
one fixed rational launch.

**Can we predict all positions and velocities at a distant physical time
without tracing the intervening orbit?** [Yes, to any prescribed accuracy
on the maximal collision-free interval](#what-if-the-launch-fails-both-tests).
The Lean proof uses exact arithmetic and covers both time directions.
For complete hyperbolic escape, one finite test on the launch suffices
for all future horizons. The general construction is very expensive.
For a [confined family](#when-all-three-stay-together), two cosines
predict a changing distance over a launch-dependent time window.
When one body escapes and two keep orbiting, [one scalar clock](#when-two-bodies-keep-orbiting)
can certify their separation even billions of revolutions later.

**Can one exact closed form work for every launch?** [No for finite
Liouvillian formulas](#which-exact-formulas-are-impossible), even for
one distance. This leaves open the cost of direct approximation.

[Read the research draft](paper/whole-curve.pdf) ·
[Source and reproduction instructions](paper/README.md)

For every positive mass triple we give an orbit
whose distances have a direct formula, yet every fixed finite linear model
with polynomial readout incurs unbounded absolute error. The model can be
tailored to that orbit. For a [triangle that changes shape](#a-triangle-that-changes-shape),
one logarithm with orbit-specific coefficients gives vanishing absolute
error, and three earlier distances can replace those coefficients. For
one fixed launch we [compute and certify those distances](#check-a-jump-from-launch)
and skip the last 100 of 500 doublings. For the same changing triangle,
a [power series in gravity](#expand-in-gravity-instead-of-time) converges
at full strength for every forward time and for the scattering data.
A [second series](#predict-without-time-steps-or-quadrature) gives the
same unit launch using just arithmetic, `√2` and one logarithm at the
requested time in each finite approximation. A [checked power-log formula](#certify-a-power-log-formula)
encloses the base at `t=1,048,575` to 44 bits without time steps. The
sequential solver was faster for single queries on that symmetric launch.
[A finite spatial formula](#how-many-terms-for-a-spatial-launch)
gives an advance error bound for an open set of initial conditions,
with examples for every positive mass triple.
[The spatial checker](#certify-a-spatial-distance) encloses all three
distances of an unequal-mass launch at `t=1,048,575` to 64 bits.
In a [matched benchmark](COST.md#matched-spatial-horizons-tb-16) at
`t=1,048,576`, the direct formula was 7.3× faster than our validated
Taylor chain for one 64-bit distance, including verification. At
`t=1` and 128 bits the chain was faster.
[Changing the reference expansion](#when-does-the-expansion-fail)
can make the guarantee succeed or provably fail for the same motion.
[A separate construction](#predict-through-a-flyby) also handles launches
where two bodies first approach each other and then escape.
[Prediction cost for more general orbits](PRIOR_WORK.md#research-priorities)
remains open in this project. See the [cost and benchmark contract](COST.md)
and the [prior-work comparison](PRIOR_WORK.md).

## Build, simulations and proof audits

```sh
lake build
lake env lean Play.lean    # inspect theorem statements, axioms and worked examples
lake exe orbit aligned     # compare two initially identical lines of bodies
lake exe orbit breathing   # test a changing clock on an expanding/contracting triangle
lake exe orbit             # circular triangle with and without a vertical kick
```

The project pins Lean and Mathlib 4.36.0. On a fresh checkout with Elan installed,
run `lake exe cache get` before building to fetch Mathlib's precompiled files.

Enable [Go tests on push](scripts/README.md#pre-push-regression-checks)
once per clone with `git config --local core.hooksPath .githooks`.
While editing, use `python3 scripts/audit_lean.py --claims main --contracts-only`
for incremental contract checks. See [manual Lean checks](scripts/README.md#manual-lean-checks)
to share a pinned Mathlib snapshot across worktrees and run the full
`python3 scripts/regression.py` suite, including foundation and KAM.

For a proof audit, run `python3 scripts/audit_lean.py` here and
`python3 ../scripts/audit_lean.py` inside `foundation/` with its submodule
initialized. The script scans sources for proof placeholders and warning
suppression, then checks the transitive axioms of compiled declarations,
including private ones. It allows only `propext`, `Classical.choice` and
`Quot.sound`. With `PAPER_PATH` from the [PaperLib setup](research/proof-reuse.md),
run `LEAN_PATH="$PAPER_PATH" python3 scripts/audit_lean.py --extra CheckPaperLib.lean`
to include that optional proof. Add `--review statements.jsonl` to inspect
hypotheses and `--claims core` to check the equations and signed time domain.
See [the claim audit](scripts/README.md) for the other suites and findings.

## When all three stay together

Take masses `(6,4,4)/7`, with the first body at the origin and the others
at `±e_y`. Give the first body velocity `(4b/7)e_x` and the others
`−(3b/7)e_x ± e_z`, matching the position signs. For any `0 < b ≤ 1/256`,
[Lean proves](foundation/Axial.lean) that all three distances stay
between `0.9` and `2.2` for all real time. Beyond every future date
the bodies are sometimes collinear and sometimes form a triangle.

For either equal side, use

```text
d̂(t) = 1 + (b²/392) (175 − 144 cos t − 31 cos(2√2 t)).
```

When `|t| b² ≤ 2⁻¹⁶`, the absolute error is at most `512(1+|t|) b⁴`.
At `b=2⁻¹⁸` the change is tiny but [resolved in Lean](foundation/AxialExample.lean):

| Physical time | Certified side length |
| ---: | ---: |
| 1,045,387 | `1 + [112,116] / 2⁴³` |
| 1,048,576 | `1 + [1,5] / 2⁴³` |

Both intervals include argument reduction and rounding. The frequencies
describe the approximation. Whether this exact orbit is nonperiodic
remains open here. See [launch, proof and cost](COST.md#confined-axial-motion-tb-52).

## When two bodies keep orbiting

Take three unit masses. Put the inner pair at `x=±1/2` with
`z`-velocities `±3/5` respectively. The third starts at `x=2³²+2`
with `x`-velocity `5`. All other components are zero.

| Physical time | Certified inner distance |
| ---: | ---: |
| 15,339,865,081 | `1 ± 1/2048` |
| 15,340,227,734 | `9/16 ± 1/2048` |

[Lean verifies](foundation/SurvivorExample.lean) both jumps for the same
launch without stepping through the intervening motion. The reference
ellipse completes about five billion turns. These dates are close enough
to opposite extremes of its radius that integer multiples of π suffice
as angle estimates.

The [general bound](COST.md#surviving-binary-tb-51) uses the initial
relative state and a scalar Kepler solve, including its residual. The
large initial gap is important: it suppresses tidal perturbations.
For a fixed launch the error allowance grows with time. A
[corrected energy estimate](COST.md#corrected-tides-and-replay-tb-53-and-tb-54)
reduces the gap dependence from `1/d²` to `1/d³` with controlled
coefficients. On the two dates above, the [Go evaluator](cmd/keplercert/)
passes 44 bits of full-width accuracy with the correction, versus 13
with the original bound. For example:

```sh
go run ./cmd/keplercert -cubic -bits 44 -time 15339865081 |
  go run ./cmd/keplercert -check -cubic -bits 44 -time 15339865081
```

To **resolve** a third-body perturbation, [R7-tide](research/R7-tide.md)
uses an outgoing spatial launch at distance `R=2²⁰`. At `T=2⁶⁰` the
predicted inner phase differs from the isolated clock by `1.44` radians.
[Run and replay](cmd/tidalclock/) all 18 entries with joint radius `1/256`.
The scalar phase estimate is checked in Lean; the Newtonian and
arithmetic bounds are on paper.

For a third body that **keeps returning**, [R7-return](research/R7-return.md)
gives two corrected clocks for initially circular, coplanar Jacobi
orbits. At `R=2^101` and `T=R³` the [bound example](cmd/tidalclock/README.md)
has joint radius `1/512` after order `2^152` radians of outer motion.
The paper proof uses the [Lean mode and phase estimates](ThreeBody/ReturningClock.lean).

[R7-spatial](research/R7-spatial.md) allows both ellipses to be eccentric
and mutually inclined. The initial action corrections are part of the
slow generator. [Run the tilted example](cmd/tidalclock/README.md)
for an estimate of all 18 entries. Its error theorem is asymptotic
as the outer semimajor axis grows, with no certified finite radius.

For **one fixed launch and unbounded dates**, [R7-lock](research/R7-lock.md)
solves for both orbital frequencies and the changing shape together.
The [integer tag](cmd/tidalclock/README.md) fixes two conjunction
lengths and selects the perpendicular speeds by a convergent series.
Those speeds are not free rational inputs. At `k=2^128`, the same
launch works at signed `2^771` and `2^2048`, and the requested
precision can grow independently of the date.

With all three distances comparable, [R20a-kick](research/R20a-kick.md)
starts the middle body moving vertically. The triangle changes shape
and the clockwise angle falls behind by one radian at `T=14/e²`,
up to `71e²`. [Run and replay](cmd/kickclock/) the three rotations
at `e=2⁻³⁰` for joint radius `2⁻⁵¹`. The Newtonian estimates and
arithmetic bounds supporting the [Lean clocks](ThreeBody/KickClock.lean)
are on paper.

Give the outer bodies radial speed as well. [R20a-split](research/R20a-split.md)
shows why equal energy and spin do not give equal oscillation clocks.
The [two-action evaluator](cmd/kickclock/README.md#two-independent-actions)
accepts arbitrary initial phases at small amplitudes and uses three rotations.
The [join proof](ThreeBody/SplitClock.lean) charges the frequency
change at each shared midpoint.

For the vertical kick, [R20a-window](research/R20a-window.md)
gives arbitrary precision through `14/e²` on paper. What if the
date keeps increasing at the same kick? [R20a-drift](research/R20a-drift.md)
shows that extrapolating the first clock eventually puts the outer
bodies on the wrong side. A higher-order formula gives `O(e²)` error
through `e⁻⁴` for sufficiently small kicks. Its all-time bound on
the oscillation amplitudes still allows phase error to accumulate.

## Can repeated returns be skipped?

[Yes under an extra coding hypothesis](ThreeBody/ReturnPrefix.lean).
Suppose a fixed orbit's returns follow a rule replacing each symbol by
two symbols. If matching neighborhoods give nearly equal durations and
pair distances at equal fractional phases, early segments can stand in
for distant ones. The [clock](ThreeBody/ReturnClock.lean) adds durations
by doubling and follows one branch to the requested physical time.
Its error bound allows picking the wrong side of a return boundary.

[`Play.lean`](Play.lean) exercises the algorithm on a synthetic sequence
with `2^100` segments. We have not identified a nonperiodic rational
Newtonian launch with the required coding and error bounds. See
[what the reduction costs and assumes](COST.md#compressed-return-clock-tb-42).

**The choice of clock matters.** [Two exact rational launches](foundation/EulerClock.lean)
show why. The masses and velocities agree, but changing the initial
endpoint radius from `2/5` to `1/3` changes the period from `2π` to
`2π/(2√2)`. Sampling each orbit once per period gives perfect repetition.
For **any** common positive time step, at least one orbit defeats every
finite binary code of this kind, even with arbitrarily large fixed
windows. This is a [limit on uniform sampling](COST.md#uniform-sampling-obstruction-tb-43),
not a lower bound on prediction with an explicit orbital phase.

## Can we learn just the starting phase?

Changing the size of an orbit also changes the speed of its clock.
For **any** forward solution with bounded speeds and pair distances
bounded above and away from zero, [Lean proves](ThreeBody/PhaseScale.lean)
that a small scale error `Δa` causes a largest velocity-coordinate error
of order `T Δa` at sufficiently late times while `T Δa` is still small.
The proof needs no period. Merely changing the initial phase of one
fixed compact rotation with continuous readout [cannot handle even a
narrow interval of scales](ThreeBody/PhasePacking.lean).

Within a known similarity family, the launch determines the scale.
One reference prediction at a rescaled time suffices for all 18
coordinates. [The precision estimate](COST.md#launch-dependent-clock-tb-44)
charges both the clock and the reference error. How to obtain the
reference prediction efficiently for general bounded motion remains open.

## A bounded orbit whose shape is never periodic

For masses `(20,2,20)/7`, [Lean constructs a solution](foundation/EulerTail.lean)
that approaches a rotating straight line. At every future time, one
adjacent distance is less than 1 and the other greater than 1. Their
ratio tends to 1. [No tail of the shape is periodic](foundation/EulerShape.lean),
even after removing translation, rotation and scale.

For this particular launch, a [formula using sine, cosine and a decaying
exponential](foundation/EulerMode.lean) gives all positions and velocities
to absolute error at most `2^−p` whenever `6t ≥ p`, without tracing the
orbit. The launch is defined by [a convergent integral iteration](foundation/FutureIntegral.lean).
Its coordinates are not known to be rational.

[A finite calculation](foundation/EulerBack.lean) also recovers this
same launch and the full state at **any** `t ≥ 0`. Start with the
formula at `t+D` and step backward to `t`, where `D` can be any
nonnegative integer with `6t+D ≥ p`. The late-time error shrinks
faster than the backward calculation amplifies it. This avoids the
improper integrals, but [the step count](COST.md#finite-backward-recovery-tb-46)
is exponential in precision. At `t=0`, the sufficient count for
64 bits is about `10^239`. A practical high-order method remains open.

## Does every predictor have to pay a high cost?

**How the launch is given matters.** For a particular rational circular
launch, the distance between bodies 0 and 1 is exactly 1 forever. Now
suppose the only launch information is measurements: a request for
`k` places gives each vector within `2^−k`. The very same answers as
for that circle are consistent through `3n` places with a second
launch whose distance at integer time `n` differs by more than `2·2^−88`.
Both motions stay bounded and clear of collisions through that date.

[Lean proves](foundation/EulerPrecision.lean) that any method guaranteeing
absolute error `2^−88` from these answers must ask for more than `3n`
places. This is [a lower bound on input precision](COST.md#an-unavoidable-precision-cost-tb-48)
even with unlimited arithmetic. It does not force a given number of
integration steps or apply to a launch supplied as exact fractions.

## Which exact formulas are impossible?

Take three masses of `4/5`. Put them at `x = −2/5, 0, 2/5` on the
x-axis and give them y-velocities `−2, 0, 2`. The middle body stays
at rest. The other two follow opposite ellipses without collisions.

[Lean proves](foundation/KeplerInverse.lean) that **no finite
Liouvillian expression in physical time** gives the middle-to-outer
distance on any nonempty open interval. The same holds for its square
and for the two positions together. The expression can be chosen for
this launch alone, with arbitrary complex constants. It can use field
arithmetic, algebraic functions, antiderivatives and exponentials of
antiderivatives. This covers ordinary local elementary formulas,
including logarithms and trigonometric functions.

Why can't the distance be simpler than the orbital clock? Its square
and first derivative recover both the sine and cosine of the eccentric
anomaly. [The proof](COST.md#finite-exact-formulas-tb-49) rules out
that phase by differential algebra. The underlying inverse problem
goes back to [Liouville in 1837](PRIOR_WORK.md#tb-49--which-general-formulas-can-be-excluded).
An inverse Kepler function, a convergent series or a numerical root
finder is outside this restriction. In fact the clock here is monotone
and easy to invert numerically.

## How many terms for a spatial launch?

Let `P` and `V` be the nine initial position and velocity coordinates.
Choose `R > 0`. The following strict inequalities use only the launch:

* The masses are positive and their sum is less than `R³/64`.
* For each pair, the positions differ by more than `R` along at
  least one coordinate axis. The axis can depend on the pair.
* Every component of `V − 5P` has absolute value less than `R/100`.

This is a sufficient test for widely separated, rapidly expanding
systems. [Lean proves](ThreeBody/SpatialPrediction.lean) that this set
is open in all 21 inputs. For **every** positive mass triple some
scale `R` admits a launch in which a relative velocity points out of
the initial triangle's plane. [The global solution](ThreeBody/SpatialNewton.lean)
has all pair distances at least `R(1+5t)/2` for all `t ≥ 0`.

For any pair, any physical time `t ≥ 0` and natural numbers `p,k`:

```text
R t ≤ 2^k  ⇒  p+k Taylor terms suffice for absolute interval width 2^(−p).
```

The series is in a parameter that changes both velocity and gravity,
not in time. [Play.lean](Play.lean) checks the example `m=(1,2,3)`,
`P=((0,0,0),(10,0,0),(0,12,0))`, `V=((0,0,0),(50,0,0),(0,60.05,0.05))`.
With `R=8` and `t=1,048,575`, `k=23` works: **87 terms for 64 bits**.

**What do we evaluate?** For `n ≥ 1`, put `U = 1+5t`. Each approximate
position coordinate is

```text
U × ∑_{j=0}^{n−1} ∑_{l=0}^j c[j,l] (log U)^l / U^j .
```

The [finite recurrence](ThreeBody/SpatialRecurrence.lean) builds the
coefficients using only arithmetic on the launch entries and the three
initial distances. No orbit samples, fitted scattering data or time
integration are required. Share one logarithm across coordinates and
take the Euclidean length of the approximate edge. Lean proves the
[resulting distance bound](ThreeBody/SpatialReadout.lean) in exact
arithmetic. The 87-term bound is sufficient before calculation. A
separate check of the rounded result can succeed at much lower order.
See [derivation and costs](COST.md#spatial-truncation-tb-29) and
[overlapping work](PRIOR_WORK.md#tb-31--spatial-coefficient-generation).

## Predict through a flyby

The pair need not be moving apart at launch. For any positive masses
choose `R > 0` with `∑ m < R³/64`. Here is a [proved spatial example](ThreeBody/Examples/FlybyExample.lean):

```text
P = R × ((0,0,0), (  4, 0,0), (0, 4, 0))
V = R × ((0,0,0), (−20,20,0), (0,20,20))
```

Bodies 0 and 1 start `4R` apart with distance derivative `−20R`.
At `t=0.1` they are less than `3R` apart. From `t=2` onward they
are more than `4R` apart, and all three distances grow without bound.
This launch fails the earlier expansion test at **every** positive rate.

The new [launch test](ThreeBody/Flyby.lean) asks for a direction `d`
for each edge with `∑ |dₖ| ≤ 1`, `d·ΔP > R` and `d·ΔV > 5R`.
This keeps the free lines separated without requiring `ΔP·ΔV > 0`.
Take `B ≥ R` large enough that every component of `ΔP` and `ΔV/5`
has absolute value at most `B/4`. The example uses `B=16R`.

The [finite prediction theorem](ThreeBody/FlybyPrediction.lean) gives
distance width at most `Rt/2ⁿ` for any `t ≥ 0` after `n` whole-curve
iterations and sufficiently many polynomial inverse-root updates.
It uses only the launch, `B`, arithmetic, one logarithm and the final
square root. The [degree bound](COST.md#direct-flybys-tb-33) is enormous.
This is an exact-arithmetic result; the speed measurements below concern
the earlier, rapidly expanding launch.

## What if the launch fails both tests?

The [general construction](ThreeBody/ClippedDomain.lean) certifies
existence along with the prediction. It needs no given minimum
separation, direction of launch, energy sign or time of escape.
It constructs a finite expression from positions,
velocities and masses and checks that expression at a finite set of
independent arguments. No computed state becomes another initial state.

* **Any signed time.** `Spatial.Clip.general_prediction` gives a unique
  motion on the maximal open interval around zero for every launch
  with distinct positions. A [five-integer certificate](ThreeBody/ClippedState.lean)
  exists at precision `p` exactly when `T` lies in that interval.
  One table encloses each of the 18 state coordinates to width `2⁻ᵖ`
  everywhere between zero and `T`. Any sequence of passing tables at
  increasing precisions converges uniformly there to the same motion.
* **All real times.** `global_iff` characterizes global ordinary motion by
  certificates at every `±n` for natural `n`, even at one fixed precision.
  This requires infinitely many conditions. It includes bounded and
  chaotic orbits if they stay collision-free.
* **One reusable test.** `escape_iff` says that a single finite
  `AllGuard` exists exactly when there is a global forward ordinary
  solution on which every distance divided by time tends to a strictly positive
  finite limit. Early encounters may be arbitrarily long. Once that
  test passes, `AllGuard.forecast` allows a new table for any precision
  and horizon without repeating the test.

These are exact-real existence and correctness theorems. Searching
for a passing test need not terminate if a collision intervenes.
[The construction and costs](COST.md#whole-curve-guards-tb-36)
explain why the following benchmark uses a more restricted method.

## Certify a spatial distance

For the launch above, run from the repository root after `lake build`:

```sh
input=cmd/powercert/testdata/spatial.txt
go run ./cmd/powercert -spatial "$input" -degree 12 -work 144 -accuracy 96 > spatial.cert
.lake/build/bin/checkSpatial "$input" spatial.cert \
  0 1 1048575 64  0 2 1048575 64  1 2 1048575 64
```

Each query gives two body labels, a nonnegative integer time and the
requested bits of **absolute interval width**. The checker prints exact
rational endpoints. For example, the distance between bodies 1 and 2
lies in `[81929885.860992255054024038861, 81929885.860992255054024038863]`
after rounding the endpoints outward. All three rational intervals have
width below `2⁻⁶⁴`.

[Go](cmd/powercert/spatial.go) proposes a formula from the launch alone.
[Lean](ThreeBody/SpatialCertificate.lean) checks its error against the
equations of motion over the entire forward ray, then bounds the
rounding at the requested time. Neither step samples the intervening
orbit. Degree 12 worked for this input; it is not a general order bound.
See [file format, proof and rejection tests](COST.md#rounded-spatial-distances-tb-32).

### How much time does skipping the steps save?

For pair 0–1 of this launch at `t=2²⁰`, both methods returned the same
dyadic interval of width `5/2⁶⁸`. Median times over five runs were
**1.43 s direct vs 10.48 s sequential**. For all 22 times `0,1,2,4,…,2²⁰`
together the medians were **1.56 s vs 10.50 s**. Both methods reused
their setup. The [sequential solver](cmd/powercert/chain.go) takes
[six steps per doubling](ThreeBody/ChainMesh.lean) after time 1, and
[Lean checks](ThreeBody/ChainCertificate.lean) every step. Verifying
the whole chain cost more here, but reading an already checked endpoint
was cheaper than evaluating the formula. These are timings for this
launch and code, not a general complexity bound.

See [the runs](cmd/horizon/horizon.csv) and [replay instructions](COST.md#reproduce-the-experiment).

## When does the expansion fail?

The choice `1+5t` matters. We can use `1+5st` for any `s > 0` by
applying the formula to masses `m/s²`, velocities `V/s` and time `st`.
[Lean proves](ThreeBody/SpatialRate.lean) this predicts the **same
physical distances**. It changes the intermediate problems between
free expansion and the desired motion.

Take masses `(1,2,5)/256`, positions `(-1,-1,0)`, `(1,-1,0)`, `(-1,1,0)`
and velocities `(-3,-3,-0.01)`, `(3,-3,-0.01)`, `(-3,3,0.01)`.
[Play.lean](Play.lean) checks three cases:

| Rate `s` | What we can conclude |
|---:|---|
| `1` | No `R` passes the sufficient test. Convergence at this rate is undecided. |
| `3/5` | `R=1.9` passes. All distances grow at least linearly. At `t=1,048,575`, 85 terms suffice for width `2⁻⁶⁴` in exact arithmetic. |
| `1/1,000,000` | An intermediate problem has negative energy. The bounded analytic family required by this method is impossible. |

The [obstruction](ThreeBody/SpatialObstruction.lean) applies even when
the desired launch has positive energy. It rules out one all-time
representation, not convergence at a particular time, and says nothing
by itself about capture or a close encounter. See the [two-speed
family and proof](COST.md#boundaries-of-the-spatial-expansion-tb-30).

## A distance with a direct formula but no finite linear predictor

Fix any three positive masses with total `M`. Start a centered equilateral
triangle at its minimum side length 1. For the parabolic launch in
[`Parabolic.solves`](ThreeBody/Parabolic.lean), the triangle stays equilateral
and collision-free for all real times. To find any side at time `t`, use
[`Parabolic.distance_formula`](ThreeBody/Parabolic.lean):

```text
κ = √(M/2)                 y = 3κt/2
u = ∛(√(1+y²) + y)         s = u − 1/u
r(t) = 1 + s²
```

This inverts Barker's equation `s + s³/3 = κt`. It takes no intermediate
orbit samples. For a certified numerical answer we can avoid evaluating
the radicals altogether.

### Run a direct prediction (Go 1.24 and Lean)

After `lake build`, supply a signed rational time, fractional bits `p`
and three positive rational masses. Write fractions explicitly (`2/3`).
The output is a half-open interval containing **each** pair distance.

```sh
go test ./...
go run ./cmd/parabolic -time 1 -bits 8 2/3 2/3 2/3
# [427/256, 428/256)
# width = 2^(-8); comparisons = 10

go run ./cmd/parabolic -time -13/24 -bits 2 -lean 1/2 5/6 2/3 | lake env lean --stdin

# 2^100 time units, 64 fractional bits, 133 comparisons
go run ./cmd/parabolic -time 1267650600228229401496703205376 -bits 64 1 2 5
go run ./cmd/parabolic -time 1267650600228229401496703205376 -bits 64 -lean 1 2 5 | lake env lean --stdin
```

[`DistanceCertificate.lean`](ThreeBody/DistanceCertificate.lean) proves
the integer search terminates and encloses the physical distance with
width `2⁻ᵖ` for every valid query. `-lean` emits a proof for the specific
request, including the displayed endpoints and equality with Lean's own
search result. Inspect `request` for the exact inputs: `⟨a,b,c,d,t,e,p⟩`
means masses `(a/d,b/d,c/d)` and time `t/e`. Lean checks the certificate,
not the Go source or its argument parser. See the [cost analysis](COST.md#parabolic-control-tb-19).

### Can we remove the cube root?

For this launch with each mass `2/3`, **arithmetic and real square roots
alone cannot give the exact distance at any positive odd integer time**.
Every initial coordinate and velocity already belongs to `ℚ(√3)`. The
allowed operations are addition, subtraction, multiplication, division
and any finite nesting of real square roots, starting with rational
constants, the launch data and the requested time.

For example at `t = 1`, the distance satisfies `r³ + 3r² = 13`. More
generally the right side is `4 + 9t²`, odd for odd integer `t`. No
rational number solves this cubic: clearing a reduced denominator and
checking parity forces both numerator and denominator to be even.
Adjoining a square root cannot introduce the first root of a cubic.
If it did, conjugating that root would give a second one, leaving the
third in the previous field.

[`thirds_inputs`, `thirds_obstruction` and `odd_time`](ThreeBody/SquareRoots.lean)
verify the initial data and exclusion, including `r²` (otherwise one
more square root would recover `r`). The radical formula above suffices;
other operations such as inversion of the monotone cubic also work.
The integer search returns certified **bounds**, not the exact irrational
number. Arbitrary real constants are outside this expression class.

### Which linear predictors fail?

Now let a predictor choose any finite dimension, constant real matrix `A`,
initial vector and fixed polynomial `P`, even after seeing this entire orbit.
The two models in physical time are:

```text
continuous:  z′(t) = A z(t)       output P(z(t))      t ≥ 0
sampled:     z[k+1] = A z[k]      output P(z[k])      t = kδ, k = 0, 1, …
```

For **every** `δ > 0`, the same orbit defeats both models. The sampled
model may be chosen specifically for `δ`.

- [`no_linear_distances`](ThreeBody/DistancePrediction.lean) excludes exact
  linear readouts of `r`, `r²` and hence the full relative Gram table, whose
  first diagonal entry is `r²`.
- [`no_recurrence` and `no_polynomial`](ThreeBody/PolynomialReadout.lean)
  exclude finite constant-coefficient linear recurrences for either sequence
  and fixed polynomial readouts, even combining several models. Edge 01's
  x component, `2 − r`, also has no such polynomial readout.
- [`unbounded_error`](ThreeBody/UniformError.lean) proves that for every
  proposed absolute bound `C`, some sample has error greater than `C` for
  `r`, and likewise for `r²`. This concerns one model over the whole forward
  grid. It gives no deadline for the first violation and no relative-error
  or finite-horizon lower bound.

### Why the model fails

A sampled linear model produces a sequence in a finite-dimensional space
closed under forward shifts. For a continuous model, ODE uniqueness gives
the same property after sampling. Sums and pointwise products preserve it.

Write `Δf[k] = f[k+1] − f[k]`. On the subspace of sequences tending to
zero, `Δ` is injective: only constants have zero difference. In finite
dimension it is therefore onto. If `Δf` tends to zero, it equals `Δg` for
some `g` tending to zero, so `f = g + constant` converges
([`FiniteShifts.converges`](ThreeBody/LinearPrediction.lean)).

Here `r` grows without bound but `r′ = 2κs/r` tends to zero. For `r²`,
apply the same test to its **first differences**: `(r²)′ = 4κs` grows
without bound while `s′ = κ/r` tends to zero. The mean value theorem
transfers both tests to every positive step.

For bounded errors `e`, `Δe` need not tend to zero. But its average over
`n` consecutive steps is `(e[k+n] − e[k])/n`, which does tend to zero.
The same injectivity argument works on sequences whose averages from each
fixed starting index tend to zero. A sequence diverging to positive infinity
cannot have that property after subtracting a constant.

## A triangle that changes shape

Give each body the same mass `0 < μ ≤ 1`. Use the three rows of
`P(x,y) = ((−x,−y/3,0), (x,−y/3,0), (0,2y/3,0))` as the positions.
Start with `P(1,1)` and velocities `P(3,7)`. The half-base `x` and
altitude `y` grow at different rates. We predict the base `B(t) = 2x(t)`.

[Lean constructs the motion](ThreeBody/Escape.lean) and
[checks Newton's equations](ThreeBody/EscapeNewton.lean) for all `t ≥ 0`.
In particular `1+t ≤ x ≤ 1+3t` and `1+4t ≤ y`. There is no collision.
The squared ratio of leg to base starts at `1/2` and is strictly larger
at every positive time.

### What one logarithm buys

Every [fixed linear model with polynomial readout](#which-linear-predictors-fail)
still incurs [unbounded absolute error](ThreeBody/EscapePrediction.lean)
on every uniform forward grid. In contrast, let `c,d` be the limiting
speeds of `x,y`. For some real offset `A`, [Lean proves](ThreeBody/EscapeLog.lean)

```text
F(c,d) = −μ/(4c²) − μc/(c²+d²)^(3/2)
M(t)   = A + 2ct − 2F(c,d) log(1+t)
|B(t) − M(t)| ≤ E(t) = 96μ (2 + log(1+t))/(1+t) → 0.
```

The expansion by itself leaves the limit speeds and offset unknown.
We can replace them by measurements, certify them from a finite arc,
or expand them in the strength of gravity.

### Expand in gravity instead of time

Keep `P(1,1), P(3,7)` fixed. Start at zero gravity, with the straight
lines `x=1+3t`, `y=1+7t`. Multiply gravity by `z` and expand in powers
of `z`. **Lean proves convergence on the complex disk `|z|<2`** for the
outgoing velocity, force coefficient and offset. In particular the
series reaches `z=1`. The real launch theorem covers `0<μ≤1`, where
the common mass plays the role of `z`.

The first velocity correction already has a closed form:

```text
c = 3 + (−1/12 − 7/(4√58) + 1/(4√2)) z + …
d = 7 + (         9/(4√58) − 3/(4√2)) z + …
```

[Lean checks this impulse](ThreeBody/CouplingImpulse.lean). At higher
orders, [the coefficient formulas](ThreeBody/CouplingSeries.lean)
use nested integrals starting from free motion. They require no measured
trajectory or fitted constants. There is also a series for the base
itself. For any `t≥0`, its first `N` exact terms give absolute error
at most `4(1+10t)/2^N`.

```sh
go run ./cmd/coupling -degree 12 -panels 16384 -coupling 1
```

This floating-point experiment estimates `c,d,D,A` with `D` the log
increment per doubling. At 262,144 panels the estimates agree with
the independent certified values to within `4·10⁻¹²`. The code samples
lower-order coefficient functions across the interval. The Lean bounds
cover truncation, not the numerical integration or roundoff.
[Proof outline, costs and refinement tests](COST.md#expanding-in-gravity-tb-23).

### Predict without time steps or quadrature

For the unit launch, **we can eliminate the coefficient integrals**.
Start both expansion speeds at 5. Change the velocities to `5−2w,5+2w`
while multiplying gravity by `w`. At `w=1` the velocities are `3,7`
and gravity is at full strength. This changes the intermediate problems,
so these are different coefficients from the fixed-velocity series above.

Put `U=1+5t`. [Lean proves](ThreeBody/DeformRows.lean) that the solution
for every `t≥0` has the following convergent representation, with a
separate table for each of `x,y`:

```text
x(t) = U ∑_{n≥0} ∑_{0≤k≤j≤n} a[n,j,k] log(U)^k / U^j
```

Every table entry lies in `ℚ(√2)`. The recurrence starts with free
motion and uses only earlier orders. The time enters when evaluating
the sum. [Just three entries per order](ThreeBody/DeformReadout.lean)
give the outgoing velocity, log correction and offset.

```sh
go run ./cmd/powerlog -degree 48 -time 1
go run ./cmd/powerlog -method fft -degree 48 -time 1
```

The Go estimates of all four scattering quantities and the base at
`t=1` agree with independent certificates within `3·10⁻¹⁵` for both
methods. Lean proves a base error of at most `8(1+10t)(3/4)^N` after
`N` **exact** terms. For `t=2^120−1` and width `2⁻⁶⁴`, the sufficient
truncation count fell from 2,767 to 464 terms.

[Packed Fourier products](ThreeBody/PowerLogDFT.lean) reduce setup from
`O(m⁶)` to `O(m⁴)` arithmetic through degree `m`. At degree 64, the
[Go benchmark](COST.md#sharper-bounds-and-faster-products-tb-25) measured
5.6× faster setup with about four times the allocation. The Go code
uses uncertified float64 arithmetic; cancellation matters at high orders.

### Certify a power-log formula

For the unit isosceles launch, generate one candidate and ask Lean for
the base at any list of natural times. Each pair is `TIME BITS`, with
required absolute interval width `2^(-BITS)`.

```sh
go run ./cmd/powercert -degree 48 -work 96 > power.txt
lake exe checkPower power.txt 0 32 1 8
```

For higher precision, fit a single expansion at infinity to the launch
instead of computing a sequence of deformations. The fit starts from
straight lines and takes no scattering data as input. One file certifies
the base to 64 bits at `t=1` and 44 bits at `t=1,048,575`:

```sh
go run ./cmd/powercert -method shoot -degree 96 -work 112 > far.txt
lake exe checkPower --timing far.txt --speeds 1 64 1048575 44
```

`--speeds` also encloses the two limiting velocities `x′` and `y′`
of the isosceles coordinates. Each interval is about `2.61·10⁻²⁰`
wide for this file. [Fitting and benchmarks](COST.md#shooting-from-infinity-tb-27).

The [Lean checker](ThreeBody/PowerCheck.lean) tests the rounded curve
against Newton's equations once over the entire future. Each query then
needs only the formula and an error bound. [The proof](ThreeBody/PowerCertificate.lean)
covers every solution of this launch, including logarithm approximation
and rounding. A request can fail if the bound is too wide. `-work` sets
coefficient precision, not guaranteed output bits. The optional Go
`-time` estimate is diagnostic; use the rational endpoints printed by Lean.
See [costs, cancellation and matched benchmarks](COST.md#checked-power-log-predictions-tb-26).

### Predict from three earlier distances

Choose `r > 1`. Take measurements `X,Y,Z` at times when `1+t` equals
`s, rs, r²s`, respectively, with `s ≥ 1`. To predict the base at
`r³s − 1`, use

```text
prediction = (r+2)Z − (2r+1)Y + rX
absolute error ≤ (4r+4) E(s−1) + (4r+3) ε
```

Here `ε` bounds the absolute error of each measurement. On this grid the
logarithm increases by the same amount each time. The rule is exact for
`M` and cancels all three unknown coefficients. For `r=2` it is simply
`4Z − 5Y + 2X`. The error bound is for one jump; feeding estimates back
as measurements can amplify their errors.

[Play.lean](Play.lean) checks a unit-mass example: three distances at
`2²⁰⁰−1, 2³⁰⁰−1, 2⁴⁰⁰−1` accurate to `2⁻¹⁸⁰` imply an error at most
`2⁻⁶⁶` at `2⁵⁰⁰−1`. The following computation supplies the inputs from
launch. It integrates the prefix sequentially; only the last jump skips ahead.

### Check a jump from launch

After `lake build`, run the unit-mass example first at `T = 2¹²⁰−1`:

```sh
go run ./cmd/flight -first 96 -stride 8 -bits 64 -work 249 -cert jump.txt
lake exe checkFlight jump.txt
go run ./cmd/flight -first 120 -bits 64 -work 247 -cert direct.txt
lake exe checkFlight direct.txt
```

`-first j -stride k` takes observations at exponents `j, j+k, j+2k`
and targets `T = 2^(j+3k)−1`. Omit `-stride` to integrate to the
target. `-bits` sets the absolute width requirement; `-work` sets the
fixed-point precision of the proposed polynomials. A failed width test
produces no new certificate. Check the query printed by Lean.

For the large case (several minutes and about 204 MB for the jump file):

```sh
go run ./cmd/flight -first 200 -stride 100 -bits 64 -work 672 -cert jump500.txt
LEAN_NUM_THREADS=8 lake exe checkFlight jump500.txt
```

The [integer checker](ThreeBody/FlightCheck.lean) recomputes residuals
over every cell and propagates the errors from the exact initial state.
[Request.verify](ThreeBody/FlightCertificate.lean) proves that acceptance
implies the printed interval contains the base for **every** solution
on `[0,T]` from this launch and meets the requested width. The proof also
supplies global existence. The large files are evaluated by compiled
Lean, not reduced as proof terms in the kernel. The Go producer, text
parser and compiler are outside the mathematical proof.

The jump used 6,400 cells instead of 8,000 at exponent 500. With this
error allowance it can never save a quarter of the doublings. See the
[cost comparison and precision tradeoff](COST.md#certifying-the-three-inputs-tb-21).

### Recover the coefficients from launch

For the same unit launch, we can also solve for all the earlier intervals
together. Each round starts with guesses for the entire arc, evaluates
gravity independently on each interval, then combines the corrections.
This removes the sequential chain of force evaluations within a round.
It still represents the earlier trajectory and costs more work in our test.

```sh
GOMAXPROCS=8 go run ./cmd/flight -first 104 -stride 1 -bits 64 -work 272 -sweeps 28 -cert arc.txt
LEAN_NUM_THREADS=8 lake exe checkFlight arc.txt 120 127
```

The checker validates through `2¹⁰⁶−1`, checks the original one-jump
answer at `2¹⁰⁷−1`, then uses the same three observations to enclose
`c, d, D = −2F(c,d) log 2` and `A`. The resulting expression is
`A + 2ct + D log₂(1+t)`. The extra arguments request base intervals at
`2¹²⁰−1` and `2¹²⁷−1`. Both meet the width requirement; exponent 128 fails.

[Lean proves](ThreeBody/Scatter.lean) the coefficient enclosures, forecast
and a limitation: any **fixed** affine-plus-log formula with bounded
absolute error for all sufficiently late times must have exactly the
right linear and logarithmic coefficients. See the [measured values,
method and costs](COST.md#recovering-escape-coefficients-tb-22).

### Run the launch-only bound

With no earlier measurements, a separate rational envelope gives certified
answers when it is narrow enough. It uses only `μ` and physical time.
The interval is closed. The command exits with an error if it cannot
certify the requested width.

```sh
go run ./cmd/escape -time 1 -bits 3 1/16
# [252/32, 256/32]
go run ./cmd/escape -time 1/8589934592 -bits 64 -lean 1 | lake env lean --stdin
go run ./cmd/escape -time 1/4294967296 -bits 64 1  # expected: envelope too wide
```

Inspect `request = ⟨a,d,n,e,p⟩` for mass `a/d`, time `n/e` and precision
`p`. [The checker](ThreeBody/EscapeCertificate.lean) proves existence
on the forward ray, containment for **every** solution from the stated
launch on `[0,T]`, and the width test. See [costs and failures](COST.md#changing-shape-tb-20).

## Checking against flyryan's foundation

The optional [foundation workspace](foundation/) pins
[flyryan/three-body-lean](https://github.com/flyryan/three-body-lean/tree/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec)
as a Git submodule. After the root setup, run:

```sh
git submodule update --init foundation/three-body-lean
cd foundation
lake build
lake env lean Check.lean
```

[`Foundation.solves_iff`](foundation/Bridge.lean) connects our component
equations to upstream's `Masses.accel` and `Sundman.ordinary` at the same
physical times. It covers any spatial dimension, including collinear states
with distinct bodies. The local weights are `G` times the upstream masses.
[`Check.lean`](foundation/Check.lean) shows how to use results in both directions.

Both libraries define modules named `ThreeBody`, `ThreeBody.Clock` and
`ThreeBody.Equilateral`. In `foundation/`, `ThreeBody.*` refers to upstream;
`LocalNewton.lean` links to our actual `ThreeBody.lean` under a different module
name. `ReturnGap.lean` likewise links to the shared phase argument.
This workspace shares the root Mathlib cache. The default check builds
the bridge, Euler clock, Liouvillian obstruction, Euler tail and signed
whole-arc checker below. For additional checks,
build the specific module there (for example `lake build ThreeBody.SpatialSideInputs`)
and import it alongside `Bridge`. Collision continuation and bounds on series
evaluation require their own hypotheses.

### Full-state polynomial certificates

[`WholeArc.sound`](foundation/WholeArc.lean) turns an accepted rational
certificate into an ordinary solution from launch to the signed horizon
and enclosures of all 18 final coordinates. Try this from the repository root
after the foundation build:

```sh
go run ./cmd/powercert -spatial cmd/powercert/testdata/rotating.txt \
  -arc 8 -accuracy 64 -degree 84 -work 200 > /tmp/rotation.arc
cd foundation
lake env lean --run CheckArc.lean ../cmd/powercert/testdata/rotating.txt 8 64 /tmp/rotation.arc
```

Each output row gives a common radius followed by nine rational centers
in body order. Rejection is inconclusive. The [benchmark and limitations](COST.md#single-arc-full-state-check-tb-39)
explain why this faster special-case check cannot replace the general construction.

## Can a finite linear system predict positions?

**No single fixed matrix works for all initial states with a linear position
readout.** This holds for every fixed choice of three positive masses. The
features may be arbitrary nonlinear functions of the state. The obstruction
already holds for one coordinate: the x coordinate of body 0, or the x
component of the edge from body 0 to body 1.

[`Koopman.no_fixed_matrix`](ThreeBody/Koopman.lean) rules out both of these
exact models, where `z` is the physical state and `Φ(z)` is any finite vector
of real features:

```text
continuous:  dΦ/dt = A Φ            position coordinate = vᵀ Φ
sampled:     Φ(t + δ) = A Φ(t)      position coordinate = vᵀ Φ
```

The sampled result holds for **any** prescribed `δ > 0`. The matrix and
readout may depend on the masses and step size but must be the same across
orbits. `Koopman.no_finite_position` states the equivalent obstruction in terms
of a real vector space of observables closed under differentiation or a
fixed forward shift. Only agreement on global collision-free solutions is
required.

### The proof uses circular orbits, not chaos

1. [`Circular.solves`](ThreeBody/Circular.lean) verifies rotating equilateral
   triangles of every side length `R > 0` directly against Newton's equations.
   The mass center is fixed. For total mass `M`, the edge's x component is
   `R cos(ωt)` with `ω² = M/R³`.
2. Choose `N` distinct sizes. To eliminate one frequency `ωⱼ` from a signal
   while retaining the others, apply `f ↦ f″ + ωⱼ² f`. On frequency `ωᵢ`
   this multiplies the signal by `ωⱼ² − ωᵢ²`. An invariant linear space must
   contain the result.
3. For sampled data the corresponding filter is
   `f(t+2δ) − 2 cos(ωⱼδ) f(t+δ) + f(t)`. Choosing large enough triangles
   keeps every `ωᵢδ` in `(0,1]`, where the cosines are distinct.
4. Eliminate all but one orbit in turn. The resulting `N` observables are
   linearly independent: each is nonzero on its own test orbit and zero on
   the others. Since `N` is arbitrary, no finite dimension suffices.

Each circular orbit itself has an elementary formula with a frequency
computed from the initial conditions. Its distances are constant. The
parabolic example above addresses the separate question of choosing a
model for just one orbit with varying distances.

## What determines the state?

Write `a = x₁ − x₀`, `b = x₂ − x₀`, `u = v₁ − v₀`, `w = v₂ − v₀`.
The side measurements are the three lengths `r` and the three products
`r dr/dt`. The latter are dot products of relative position with relative
velocity, or equivalently the derivatives of `r²/2`.

For a noncollinear triangle, `reconstruct_observe` in `ThreeBody/Geometry.lean`
recovers all positions and velocities from these six numbers plus:

- the directions of `a` and `a × b` (the full orientation);
- the mass-weighted position sum and total linear momentum (both zero in
  the center-of-mass frame);
- the total angular momentum vector about the origin.

The inverse uses no energy input. The normal and the dual basis used to
recover the velocities break down when `a × b = 0`. Close to alignment,
division by its squared length can also be numerically ill-conditioned.

## Why alignment matters

Take unit masses at x coordinates −1, 0, 1. Give them only z velocities:

| State | z velocities | Pair 0–1 relative speed squared | Pair 0–1 `(r²/2)″` |
|---|---|---:|---:|
| Left | 0, −2, 2 | 4 | 11/4 |
| Right | −2, 2, 0 | 16 | 59/4 |

Both have zero instantaneous distance rates, the same positions, linear and
angular momenta, and equal energy. The triangle has no defined unit normal;
the Lean encoding returns zero for that field in both cases. Gravity gives
the same instantaneous accelerations in both states. The different transverse
speeds account for the entire difference in `(r²/2)″`.
`ThreeBody/Examples/Collinear.lean` checks the values and the impossibility of predicting
this derivative from those readings even with energy. `ThreeBody/Dynamics.lean`
connects the derivative to Newton's equations and proves conservation of
energy and both momenta on open connected collision-free intervals.

## Keeping the distance information through alignment

`ThreeBody/Reduced.lean` forms a symmetric 4×4 table `G` of dot products of
`(a, b, u, w)`. Its ten distinct entries can be initialized from:

1. three squared distances;
2. three products `r dr/dt`;
3. three squared relative speeds;
4. the signed difference `a·w − b·u`.

These are sufficient, not claimed minimal. For example, four vectors in 3D
must be linearly dependent. The table discards overall translation, common
velocity and spatial orientation, including reflection.

If the four vectors are rows of `Y`, their evolution is `Y′ = A(G)Y`.
Consequently `G′ = A(G)G + GA(G)ᵀ`. The coefficients use masses and inverse
cubed distances, with no division by triangle area. In `ThreeBody/Prediction.lean`,
`distances_unique` proves that two solutions with identical masses and these
ten numbers at one time have identical distances on their common open connected
interval. It assumes the solutions exist and are collision-free. It does not
give a closed formula in time or a complexity bound. The separate question
of computational hardness is explored in
[Doron-Arad and Mossel, arXiv:2612.22767](https://arxiv.org/abs/2612.22767).

## Can we simplify the dynamics by changing the clock?

For each spatial axis, collect the two relative positions into a column `q`.
The first-order generator has block form `A = [0 I; K 0]`, so `q″ = K q`.
The following results distinguish two ways of simplifying this system.

**First-order system.** `generator_clock_iff` in `ThreeBody/Generators.lean`
proves that two generators commute exactly when their three labeled distances
agree. Indeed, the upper-left blocks of the two products are the two force
matrices in opposite order, and `K` determines all three distances. This test
survives any fixed invertible change of basis and nonzero scalar multipliers.
It obstructs the usual commuting-matrix exponential shortcut, not every
possible formula.

**Second-order system.** Put `a = r₀₁⁻³`, `b = r₀₂⁻³`, `c = r₁₂⁻³`.
`force_bracket` factors the commutator of two force matrices into a fixed
mass matrix times the 2D determinant of their vectors `(a−c, b−c)`.
For positive masses the force matrices commute iff this determinant vanishes.
When `r₀₁ = r₀₂` throughout the motion, `isoModes_diagonalize` gives a fixed
basis: the mass-weighted sum `m₁q₁ + m₂q₂` and the difference `q₂ − q₁`.
The scalar coefficients still depend on the distances.

`ThreeBody/Clock.lean` checks the substitution

```text
z = q/ρ,     p = ρ q′ − ρ′ q,       dτ/dt = 1/ρ²
dz/dτ = p,  dp/dτ = (ρ⁴ K − ρ³ ρ″ I) z.
```

The scalar shift and nonzero scaling preserve the force commutation test.
`Solves.no_commuting_clock` gives a concrete obstruction: if two sides agree
at one instant but differ from the third and have unequal rates, the scaled
matrices cannot commute throughout any open interval around that instant.
This covers common dilations with the indicated clock and a fixed basis.

### A solvable case: Lagrange's equilateral family

Assume the triangle **stays** equilateral on an open connected collision-free
interval. Let `r` be its side length, `M` the total mass and `ω²` the squared
length of the cross product of edge 01 with its relative velocity.
`ThreeBody/Equilateral.lean` proves that `ω²` is constant and that setting
`ρ = r` makes the scaled matrix `−ω² I`. For `ω ≠ 0`, `Solves.inverse_radius`
gives the exact relation, with `Δτ = τ(t) − τ(s)`:

```text
1/r(t) = M/ω² + (1/r(s) − M/ω²) cos(ω Δτ) − r′(s)/ω sin(ω Δτ).
```

This is a formula in the transformed clock. Getting physical time from it
requires `dt/dτ = r²` and in general an inversion. `Play.lean` checks the
specialization `1/r = (3 + cos(2τ))/4` for the breathing experiment.
`lake exe orbit breathing` integrates the original Cartesian equations and
estimates the clock by trapezoidal quadrature from the simulated distances.
The reported difference checks consistency, not an independent error bound.
