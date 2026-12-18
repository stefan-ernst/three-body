# R16-integration · One cost bound on an exact spatial grid

[Register](../RESEARCH.md) · [R16c](R16c.md) · [R16d v2](R16d.md) ·
[Prior work](../PRIOR_WORK.md#tb-73--from-local-checks-to-one-spatial-prediction-theorem)

**TB-73, [version 1, 18 December 2026](https://github.com/stefan-ernst/three-body/blob/9c2cea49930e366fcb9ffff1ccae7ed377fe8223/research/R16-integration.md).** Can the real planetary family,
uniform local approximation and a finite verifier yield an unconditional
Lean theorem for exact rational launches? The closed proposition is
[`PredictionTarget.R16c`](../ThreeBody/PredictionTarget.lean).
**The reduction is checked. The proposition is still open.**

## What the machine must do

Fix `G=1`, masses `(1,μ,μ)` for one positive rational `μ`, an integer
unit cube in twelve relative coordinates, a positive fraction, bounds
on the motion, one program and one polynomial **before** choosing grid
depth. At all sufficiently large `B`, the full half-open mesh has
`(2^B)^12` distinct rational launches. Some subset of at least the
fixed fraction works for **all** rational `|T| ≤ 2^⌊B/5⌋` and all
natural `p`. One ordinary solution on the entire real interval witnesses
all answers, including both endpoints and zero.

`Tape.input` contains the masses, the two position and two velocity
differences from body zero, `T` and `p`. `index` orders the entries
by kind, planet and coordinate. `center_zero` and `relative` check
the conversion to `BlockCheck.Query`. Each natural is little-endian
binary with a terminator; rationals use a sign and the reduced magnitude
and denominator. `Tape.certificate` lists widths, boundary vectors,
layer matrices, powers, budgets and answer, never the `2^n` addresses.
`Paid` charges the two finite-alphabet TM2 runs and the lengths of
the input, certificate and readout against
`Q(B + length(Tape.rat T) + p + 1)`. The second machine must implement
`BlockCheck.check` on every encoded candidate, even on rejection.
`B`, budgets selected by the proof, torus parameters and the successful
subset are absent from the input. This is a promise bound. It requires
a cost proof for the actual program; the bound alone does not specify
its search strategy.

## Checked implications

1. [Launch](../ThreeBody/PredictionLaunch.lean). The nested space
   `Fin 2 → Fin 2 → Fin 3 → ℝ` used by TB-71 flattens by a linear
   equivalence preserving positivity of outer volume. At relative
   sup displacement `r`, centering costs at most `2r` per component.
   `Spatial.change_bound` gives gap change at most `8r`. If reference
   gaps are at least `δ>0` and `16r ≤ δ`, the exact rational query has
   positive squared gaps and graph displacement at most
   `(2 + 16/δ²)r` in the 21-dimensional sup norm. This includes all
   reciprocal edges. The clearance is extracted pointwise from the
   graph norm and grouped by an integer bound.
2. [Grid](../ThreeBody/PredictionGrid.lean). `Constructs` asks for a
   paid passing certificate at each query when the **exact graph**
   distance times `max(1,|T|)^4` is below a fixed radius. At `p=0`
   also bound the 21 rational trial samples at `|T|` by an integer `C`.
   A countable list of such plans may cover a positive-volume set.
   `select_box` fixes one plan and one integer translate of the unit
   box on an outer-positive subset. `PlanetaryBlocks.grid_theorem`
   applies with base `23/20`: its fifth power exceeds two and its
   fourth power is less than two. `mem_mesh` proves both directions
   of membership in the **full** exact mesh. The resulting fraction
   counts launches, not representations of unreduced fractions.
3. [Interval](../ThreeBody/PredictionInterval.lean). Apply
   [TB-69](R16-check.md) at the two rational endpoints. The ordinary
   domain contains the interval, and `Clip.maximal` gives a single
   motion. `BlockCheck.evidence` exposes the residual used internally
   by `sound`. Tracking a precision-zero trial at each signed rational
   date bounds the exact graph norm by `C+1`, with physical velocity
   restored on reversal. Continuity on the ordinary interval extends
   the bound to real times. Hence the state sup norm is at most `C+1`
   and the gaps are at least `1/(C+1)`. Uniqueness identifies every
   independently checked readout with this motion. The final error
   is Euclidean in 18 coordinates, not a component tolerance.
4. [First learned row](../ThreeBody/PredictionLaunch.lean). Separately,
   given `BlockLearn.Promise`, exact initialization of the mathematical
   mesh and `‖z 0‖ + 2⁻ˢ ≤ 2^box`, `first_row` applies
   [TB-70](https://github.com/stefan-ernst/three-body/tree/6228a997d4b60ca296624aaa49ec074fe897845a/ThreeBody)'s
   `launch_error` and `Promise.fit` to the computed start. For each
   duration and component **one** functional works at every launch
   rounding depth `bits ≥ s`, with value error `≤ 2⁻⁴ˢ` against the
   flow **from the rounded start**. Propagation to the exact launch
   still needs a derivative estimate.

## What would finish the proof?

[The optional bridge](../kam/Prediction.lean) applies the actual
[TB-71 `spatial_five_tori`](https://github.com/stefan-ernst/three-body/blob/5f9ceeb923a5ba24516a1eaa023a8fd0cda33093/kam/SpatialKAM.lean).
`of_planetary_chart` chooses the rational mass scale via that theorem,
obtains ordinariness at time zero from `Physical.motion`, and invokes
`of_spatial_family`. Two obligations remain:

- **Planetary data.** Supply a matching `Secular` and `Chart` for
  the spatial moving-Sun problem. See [TB-71's precise missing lemma](https://github.com/stefan-ernst/three-body/blob/5f9ceeb923a5ba24516a1eaa023a8fd0cda33093/research/R16-kam.md#the-missing-spatial-lemma).
  The abstract theorem imported from LeanPool is insufficient by itself.
- **`construct`.** For all sufficiently small rational scales, cover
  the phases of physical five-tori by countably many `Constructs`
  budgets. Derive a uniform complex restart tube and retractions for
  the **undamped** signed field (R16d), with both derivative and
  short-cell bounds. TB-68 must give the `BlockLearn.Promise` polynomials
  for all starts together, with uniform degree and log height. TB-70
  must turn these mathematical witnesses into accepted repaired cores,
  including the sample bound, and prove the machine runs and cost.
  The sampled trial bound is a proof obligation on returned data,
  not an additional trajectory input. The adaptive call bound alone
  does not price arithmetic, compilation or verification.

The conditional horizon here is `2^⌊B/5⌋`. Neither this horizon nor
the longer R16d bound has an unconditional Lean prediction proof.

## Reproduction

Run `lake build` and `lake env lean Play.lean`. The latter prints the
closed proposition, its component contracts, the conditional type and
axioms. For the optional comparison in a **fresh checkout** of this
version, add just the pinned TB-71 build files (same Lean 4.36 and
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):

```sh
git fetch origin tb-71
git archive b248089ba1f5a8fe4d86bb437de6d305e9fbe556 lakefile.kam.toml kam/SpatialKAM.lean kam/SpatialKAM kam/fetch.sh | tar -x
sh kam/fetch.sh
lake -f lakefile.kam.toml build
lake -f lakefile.kam.toml env lean kam/Prediction.lean
```

This uses the checksum-pinned LeanPool
[`44167a34`](https://github.com/LeanPool/lean-pool/tree/44167a341e1a72c107bf50790045832b41a12247/LeanPool/FixedSunPlanetaryKAM).
The root build has no LeanPool dependency.
