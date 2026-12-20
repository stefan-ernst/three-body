# R16-integration · One cost bound on an exact spatial grid

[Register](../RESEARCH.md) · [R16c](R16c.md) · [R16d v2](R16d.md) ·
[Prior work](../PRIOR_WORK.md#tb-73--from-local-checks-to-one-spatial-prediction-theorem)

**TB-73, version 8, 18 December 2026** · [Version 7](https://github.com/stefan-ernst/three-body/blob/ba123ca3668447b06aaf22e3defd1f9c90bff3ad/research/R16-integration.md) · [Version 6](https://github.com/stefan-ernst/three-body/blob/da001cb4f5db892def0309504d959cdaa9d3a31a/research/R16-integration.md) · [Version 5](https://github.com/stefan-ernst/three-body/blob/1599604af44f3eaa54a012c4807e5dc52cbd83c9/research/R16-integration.md) · [Version 4](https://github.com/stefan-ernst/three-body/blob/1c224dd8e1635e9527a0d0fa9945f2872938866c/research/R16-integration.md) · [Version 3](https://github.com/stefan-ernst/three-body/blob/ff508b83c8fae35fd1f889b503706a44cd8f921b/research/R16-integration.md) · [Version 2](https://github.com/stefan-ernst/three-body/blob/634e533b9bb3342df4b31b5d732267bcb61e1ae1/research/R16-integration.md) · [Version 1](https://github.com/stefan-ernst/three-body/blob/9c2cea49930e366fcb9ffff1ccae7ed377fe8223/research/R16-integration.md).
Can the real planetary family,
uniform local approximation and a finite verifier yield an unconditional
Lean theorem for exact rational launches? The closed proposition is
[`PredictionTarget.R16c`](../ThreeBody/PredictionTarget.lean).
**Proved in Lean.** [The exported theorem](https://github.com/stefan-ernst/three-body/blob/108193a3634a5c1b22dbb42c3e10bf343f10eaf4/kam/Prediction.lean#L183-L198)
has no parameters:

```lean
ThreeBody.PredictionTarget.r16c : ThreeBody.PredictionTarget.R16c
```

The verified horizon here is `2^⌊B/5⌋`; [TB-158](R16-cell-scale.md)
extends it to `2^(B−b₀)`. [Version 8](#version-8-closing-the-proof)
constructs the Newtonian normalization and integrates the binary trial
implementation. The longer R16d horizon remains a paper result.

## What the machine must do

Fix `G=1`, masses `(1,μ,μ)` for one positive rational `μ`, an integer
unit cube in twelve relative coordinates, a positive fraction, bounds
on the motion, one program and one polynomial **before** choosing grid
depth. At all sufficiently large `B`, the full half-open mesh has
`(2^B)^12` distinct rational launches. Some subset of at least the
fixed fraction works for **all** rational `|T| ≤ 2^⌊B/5⌋` and all
natural `p`. One ordinary solution on the entire real interval witnesses
all answers, including both endpoints and zero.

Version 2 uses [TB-70's binary wires](../ThreeBody/BlockWire.lean)
and **one** TM2 in place of the two independent tapes in v1. Its input
is the masses, exact centered rational positions and velocities, signed
rational `T` and unary `p`. The grid is indexed by relative coordinates;
`center_zero` and `relative` prove that the supplied launch is centered
and the grid coordinates can be recovered by subtraction. The theorem
prices the centered launch **as input**. No binary preprocessing of a
different relative-coordinate tape is assumed. `B`, torus data, budgets
and the successful subset are absent from the tape.

`Algorithm` requires a [binary trial implementation](../ThreeBody/BlockMachine.lean)
on all queries and indices. Rejection restores the frame for the
scheduler; acceptance halts with the entire `Candidate`, including
all 18 outputs. `Paid` requires the first passing trial and charges
machine steps, input length and the sum of all candidate lengths
through acceptance against `Q(B + dateBits(T) + p + 1)`. The date
size is the binary size of the reduced numerator magnitude and
denominator plus one. No intervening state array is a machine input.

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
2. [Grid](../ThreeBody/PredictionFamily.lean). The v1 fourth-power
   transfer theorem does not by itself give the tracking estimate
   after linear drift. `of_horizons` uses `PlanetaryBlocks.fraction`
   directly at displacement `≤ 2⁻ᴮ`. Fix an integer unit cube, an
   integer confinement bound and a starting depth by countable cover.
   No measurable choice of torus, chart or approximant is required.
   The fraction is the real outer volume of the selected class in the
   unit cube. [The rational mesh](../ThreeBody/PredictionGrid.lean)
   counts distinct launches including those with reduced denominators.
   The predicate counted at each corner includes all dates and precisions.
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
4. [First acceptance](../ThreeBody/PredictionCells.lean). The successful
   index used in the existence proof may be later than the answer.
   Compare the signed trace of the ordinary arc from `BlockCheck.sound`
   to each exact lifted IVP on the theoretical mesh. Uniqueness on the
   compact union of the two path images suffices. The last cell may
   be partial, including a zero-length prefix or the full final unit.
   Thus an integer bound `C` on the lifted cells bounds the ordinary
   graph at the requested date. `trial_of_arc` reverses the tracking
   estimate to bound **any** passing trial's samples by `C+1`. Step 3
   then gives a real graph bound `C+2`. This induction is in `Prop`.

## From a physical torus to complex reference motion

Version 4 proves the patch construction and the exact reference
translation from [TB-71's `Physical`](../kam/Prediction.lean).
The next estimates concern departures from that translation.
Write `K` for the real five-angle parametrization, `w` for its frequency,
and `g` for the reciprocal graph of its centered state divided by
`M=2ᵏ`. All balls here use the maximum norm.

1. [Immersion](../ThreeBody/PredictionImage.lean). The lifted map
   is real analytic: squared gaps are positive, so the positive square
   root is locally the analytic inverse of squaring. Undo the scaling
   and subtract body zero in positions and velocities. This linear
   readout recovers `K`, so the lifted derivative is injective and the
   only coincidences are period shifts. Compactness gives `‖g‖ ≤ 1/2`
   for all sufficiently large `k`.
2. [Local inverse](../ThreeBody/PredictionPhase.lean). Project the
   immersion through a linear left inverse of its derivative and invert
   the resulting square map at the phase. To complexify this real
   analytic readout and the torus itself, [expand each multilinear
   coefficient](../ThreeBody/PredictionExtend.lean) in ordered coordinate
   tuples. Order `j` costs at most `dim^j` in norm. Shrinking the radius
   pays that loss; `analytic_series` sums the extensions.
3. [Patches](../ThreeBody/PredictionRetract.lean). The complex readout
   followed by the complexified torus fixes the nearby real image.
   Indeed every lift of the same point has the same local property by
   periodicity. The closed bad set on the fundamental cube has compact
   image missing that point, including at period seams. Compact induction
   supplies one dyadic radius and one threshold for any monotone family
   of bounds valid on local complex phase neighborhoods.
4. [Uniform phase radius](../ThreeBody/PredictionStrip.lean). For some
   `r>0` there are holomorphic maps `F_t(v)` on `‖v‖<r` for **every**
   real phase `t`, bounded by `3/4`, agreeing with `g(t+y)` at small
   real increments `y`. Use a Lebesgue number on the embedded real cube,
   then reduce arbitrary phases by periods. [Uniqueness](../ThreeBody/PredictionIdentity.lean)
   follows by applying the scalar identity theorem to `Re z + λ Im z`
   near zero and then the identity theorem on the connected ball.
5. [Translation](../ThreeBody/PredictionTranslate.lean). Write `S_h`
   for the exact complex cell map. For every safe signed step `h`,
   `S_h(M F_t(v)) = M F_{t+h w}(v)` by real agreement and uniqueness.
   Iterate to get the **same** `3M/4` bound for every number of cells
   on this fixed complex phase ball. No global complex solution or
   analytic continuation in time is assumed.

### First exit

[`LocalDynamics`](../ThreeBody/PredictionOffset.lean) asks for arbitrarily
large `k` and, for each such strip, arbitrarily fine depths `d`. At each
real phase `t`, find a single `b` and neighborhood of complex increments
`v=0` working for every `n ≥ b` and both `h=±2⁻ᵈ`. Put `H=2ⁿ/2ᵈ` and
`zⱼ=M F_{t+j h w}(v)`. For `i ≤ 2ⁿ` prove the implication

```
‖e₀‖ ≤ M 2⁻ᵇ H⁻³,
eⱼ₊₁ = S_h(zⱼ + eⱼ) − S_h(zⱼ) and ‖eⱼ‖ ≤ 1 for every j < i
    ⇒ ‖eᵢ‖ ≤ 1.
```

It concerns **all 21 complex coordinates**, including independent
reciprocal errors. Strong induction then gives `‖zᵢ+eᵢ‖ ≤ 3M/4+1 ≤ M`
for `k ≥ 2`. [The germ reduction](../ThreeBody/PredictionGerm.lean)
transfers these bounds to the ambient patches, allowing `b` to vary
with the phase before taking the compact cover. The other estimate
in `LocalDynamics` is `Tangent` below, at the chosen real launch only.

## Version 5: a one-cell test for both long estimates

The new question is whether every physical torus has
[`Geometry`](../ThreeBody/PredictionGround.lean). Use a chart `D_t` at
real angle `t`, with coordinates `(a,y,o)` of dimensions `8,10,3`.
The sliding layer `(a,0,0)` is the torus with its five angles shifted
and its three positions translated by the same vector. The ten middle
variables are intended for the five dual variables, two transverse
directions and three components of center velocity. The final three
coordinates are reciprocal offsets. The [atlas](../ThreeBody/PredictionAtlas.lean)
requires holomorphic `D_t` and local inverse `P_t` with uniform radii
and bounds, independent of the horizon. `Ground` and `Calibrated`
identify the layer and the last three coordinates on real germs.

For arbitrarily fine dyadic depths, both signs and every real `t`, put
`U = P_{t+h w} ∘ S_h ∘ D_t`. The additional test is

```
for all sufficiently small real a and all complex u with u.o = 0,
    (DU(a,0,0) u).y = u.y.
```

This is `MiddleTest`. It is a derivative identity at a real
point, with no bound over a growing interval. Compare the continuous
Hamiltonian frame in [Figueras–Haro Prop. 2.9](https://arxiv.org/pdf/2304.10205)
and the transverse rotation argument in [R16a §1](R16a.md). The
two other rows and the long estimates follow in Lean as follows.

1. [Independent offsets](../ThreeBody/PredictionBias.lean). For each
   pair let `q` be the bilinear squared separation, `wₑ` its reciprocal
   variable and `b` the initial `wₑ⁻²−q`. Along the actual real cell
   the polynomial defect `wₑ²(q+b)−1` has derivative `−wₑ² q′` times
   itself. It stays zero by Gronwall. Thus `wₑ` stays nonzero and `b`
   is conserved from **any** start with that reciprocal nonzero.
   [Analytic continuation](../ThreeBody/PredictionInvariant.lean) in
   initial state gives the same identity for the exact complex step
   near the reference. This proves [the last derivative row](../ThreeBody/PredictionRows.lean)
   and [zero offsets for graph tangents](../ThreeBody/PredictionAlignment.lean).
2. Translation invariance of the physical equations and `sample_orbit`
   prove `U(a,0,0)=(a,0,0)` for real `a` near zero. [RealFlag.extend](../ThreeBody/PredictionSlice.lean)
   continues all three identities on the same ball as the analytic
   step, including its derivative rows. Compactness of the state box
   gives one step radius. [Rebasing](../ThreeBody/PredictionRebase.lean)
   at small complex phase shifts costs a fixed factor.
3. [Normal expansion](../ThreeBody/PredictionFlag.lean). At the
   **current** `a`, set `b=max(‖y‖,‖o‖)`. For a fixed constant `C ≥ 1`
   the next sizes are at most

   ```
   ‖a‖ + C b,    ‖y‖ + C(‖o‖ + b²),    ‖o‖ + C b².
   ```

   Even a quadratic error in the final row is affordable. Expanding at
   the original phase would introduce an uncontrolled `‖a‖²` term.
4. [Weighted induction](../ThreeBody/PredictionWeights.lean). For
   `N=2ⁿ`, chart radius `R`, put `l=min(R/2,1/(4C))/N`. Start at
   norm at most `l³/2`. After `j ≤ N` steps bound the whole vector,
   the normal pair and the offset respectively by `p, l p, l² p`,
   where `p=l/2+2j C l² ≤ l`. The [initial radius conversion](../ThreeBody/PredictionMoving.lean)
   uses `H=N/2ᵈ` with depth fixed first. This proves `Excursion`.
5. [Linear shear](../ThreeBody/PredictionShear.lean). At zero offset
   the derivative preserves the middle coordinates and adds at most a
   bounded multiple of their norm to the sliding component per cell.
   [Differentiate the conjugacy](../ThreeBody/PredictionTransport.lean)
   and apply the uniform chart bounds to obtain `Tangent` with a
   constant times `H`. [CellFrames.dynamics](../ThreeBody/PredictionFrames.lean)
   joins the two arguments. The induction describes proof witnesses,
   not a step-by-step method of computing the requested state.

## Version 6: static coordinates suffice

Write `G_t(a)` for the translated sheet in version 5, `Ω` for the
mass-weighted position/velocity pairing and `J` for total angular
momentum. At `x=G_t(a)` record the following data about a real variation
`v` (the three independent reciprocal entries of `v` are ignored):

```
stamp(t,a,v) = (b ↦ Ω(DG_t(a)b, v), DJ(x)v).
```

[`StaticRows`](../ThreeBody/PredictionStamp.lean) asks for a single
readout from these data to the middle ten coordinates of `DP_t(x)`
on the corresponding **graph** variation. It must work for every
real `t` and all real `a` sufficiently close to zero. The intended
readout evaluates the first part on eight basis vectors and uses
two transverse components of the second part. There is no cell,
date or frequency in `StaticGeometry`.

1. [Joint series](../ThreeBody/PredictionJoint.lean). Insert `sʲ`
   in the divided Lie series. In the complex unit ball around any
   `s ∈ [0,1]`, `|s| ≤ 2` for the varying time, leaving the summable
   bound `R/2ʲ`. The real restriction is jointly twice differentiable.
   [Translate the remainder](../ThreeBody/PredictionPartial.lean) to
   `[1−s,1]` to identify every partial time with the real IVP. The
   polynomial defect in version 5 stays zero at every time; continuity
   selects the [positive graph](../ThreeBody/PredictionGraphFlow.lean).
2. [Variation](../ThreeBody/PredictionMixed.lean). Differentiate the
   time equation in a real launch direction and commute the two
   derivatives. `LaunchVariation.linear_rate` gives the full spatial
   force derivative, as in [Chenciner–Féjoz §1.1](https://arxiv.org/pdf/0807.0427).
   Divide the time variable by the nonzero signed step inside the
   cell and use `LaunchVariation.wronskian` there. Continuity gives
   [`step_symplectic`](../ThreeBody/PredictionWronskian.lean) at the
   endpoints for either sign. This applies to `realStep ∘ liftState`,
   not arbitrary directions of the independent reciprocal lift.
3. [Torque](../ThreeBody/PredictionTorque.lean). Opposite forces use
   the same reciprocal, so torque vanishes even off the graph.
   Differentiating its endpoint consequence gives the momentum rows.
   Differentiate translation of `G_t` to transport the first argument
   of `Ω`. Thus [both parts of the stamp](../ThreeBody/PredictionSheet.lean)
   agree before and after the step.
4. [Complex span](../ThreeBody/PredictionSpan.lean). Subtract the
   complex combination of two graph variations matching the real
   and imaginary parts of the physical entries. The difference has
   only reciprocal entries. If the offset derivative kills it, each
   entry vanishes because `wₑ ≠ 0`. [Atlas.middle](../ThreeBody/PredictionStamp.lean)
   uses the calibrated inverse and this span to prove `MiddleTest`.
    No reality of the middle basis is assumed.

## Version 7: deriving the coordinates from physical motion

[`Turns.static`](../ThreeBody/PredictionIntrinsic.lean) proves
`StaticGeometry`. It needs only positive mass scale, an analytic
period-one embedded five-torus carrying the Newtonian motion,
nonresonance and positive axial spin at one point. All are consequences
of the `Physical` conclusion of TB-71.

1. **Invariance.** Apply `Solves.conserved` to angular momentum and
   `step_symplectic` to each pairing of torus derivatives. For the
   latter, differentiate the equality of the physical step on the
   graph with translation in phase. Every sufficiently small positive
   dyadic step works. For each nonzero Fourier mode `k` choose one such
   step with `0 < |2⁻ⁿ k·w| < 1`. Translation preserves Haar measure and
   multiplies the coefficient by a nontrivial character. Thus the
   coefficient vanishes. [Fourier inversion](../ThreeBody/PredictionModes.lean)
   now uses a series supported at zero. No quantitative orbit density
   bound or minimum divisor goes into the cost.
2. **Exactness.** Let `g` be the graph parametrization and `A` the
   constant pullback of `Ω`. The one-form
   `Ω(g(t),Dg(t)·) − A(t,·)` has symmetric derivative. Integrate it
   [on the real cover](../ThreeBody/PredictionExact.lean). The potential
   difference across an integer translation `j` is a constant minus
   `A(j,t)`. Commuting two integer differences makes `A` symmetric on
   basis vectors, so skew symmetry gives zero. The [three translations](../ThreeBody/PredictionCenter.lean)
   preserve isotropy, rank and constant spin by the centered sums.
3. **Rank.** The [two infinitesimal rotations](../ThreeBody/PredictionPlane.lean)
   pair to the positive axial momentum. Pairing with them isolates
   their coefficients in any relation among the ten rows. The other
   eight are independent because the radical consists of reciprocal
   directions and no nonzero sheet tangent is vertical. The [common
   kernel](../ThreeBody/PredictionKernel.lean) has dimension eleven:
   eight sliding directions and three reciprocal directions. The actual
   [bias derivative](../ThreeBody/PredictionIsotropy.lean) removes the
   latter. [One readout](../ThreeBody/PredictionAxes.lean) works at all phases.
4. **Analytic atlas.** For a sheet `G`, local analytic phase readout
   `q` and ten rows `B(a)`, take the [middle coordinate](../ThreeBody/PredictionNormal.lean)
   `B(q(x))(x−G(q(x)))`. Its derivative along the sheet is exactly
   `B` since the displacement vanishes and `B DG=0`. Together with
   `q` and the actual biases, this gives a square invertible derivative.
   [Complexification](../ThreeBody/PredictionInverse.lean) preserves
   rank. Invert the [local germ](../ThreeBody/PredictionLocal.lean),
   [translate both maps](../ThreeBody/PredictionSection.lean) to nearby
   centers and take a [common radius](../ThreeBody/PredictionUniform.lean)
   on the real phase cube. The maps need not form one global inverse.

## From discrete bounds to signed flows

Version 3 replaces the long-flow and tracking assumptions with
[`PhaseBounds`](../ThreeBody/PredictionOrbit.lean) on the reference
torus. It also proves the v2 `JetLaw` using [TB-75](R16-jet.md).
The following is the intermediate criterion for the undamped lift
of [R16d](R16d.md).

Fix a reference `x` on a physical five-torus. Write `z` for its
centered 21-coordinate reciprocal graph and `G` for the whole graph
image divided by `2ᵏ`. Choose `k` before an arbitrarily fine dyadic
step depth `d`. Can we choose `a` and `C ≥ 0` so that for all large
`n`, both steps `h = ±2⁻ᵈ` and all `i ≤ 2ⁿ` the following hold?
Here `H = 2ⁿ/2ᵈ`, `Fᵢ(u)` is the `i`-fold iterate of the exact
divided-Lie series at `2ᵏu`, and `M=2ᵏ`, `A=2ᵃ`.

1. [`Patches`](../ThreeBody/PredictionPatch.lean): `G` lies in the
   half-unit ball. Around each point of `G` there is one holomorphic
   `P` on a neighborhood of the closed ball of radius `4/A`, fixing
   every point of `G` in the ball. For every `u` in that ball and
   `‖v-P(u)‖ ≤ 1/(A H³)`, `‖Fᵢ(v)‖ ≤ M`. This includes independent
   complex perturbations of the reciprocals. The map `P` must work
   for all `i` at the given horizon and sign.
2. [`Tangent`](../ThreeBody/PredictionChord.lean): let `R` recompute
   reciprocals from the positions, divide by `M` and embed into complex
   coordinates. For every real direction `u` require
   `‖DFᵢ(R(z)) DR(z) u‖ ≤ C H ‖u‖`. Only the physical graph derivative
   at `z` is involved. Translations and boosts are allowed. No linear
   bound on off-graph transport is assumed.

**What follows in Lean.**

- [Analyticity](../ThreeBody/PredictionSeries.lean). On a complex unit
  ball, scalar analytic maps with summable sup bounds have an analytic
  sum even for a normed complex source. Bound the order-`j` multilinear
  Taylor coefficient by the sup bound times `exp(1)^(j+1)` using
  `j` Cauchy estimates of width `1/(j+1)` and the factorial. Absolute
  convergence on radius `1/(2 exp(1))` permits exchanging the series
  and Taylor indices. Apply this to [each cell](../ThreeBody/PredictionStep.lean)
  using TB-74's bound `(M+1) 4⁻ʲ` on the larger box. The value bounds
  on earlier iterates justify composing the holomorphic maps.
- [Real realization](../ThreeBody/PredictionPath.lean). Picard–Lindelöf
  on `[-2,2]` supplies a solution differentiable through both ends of
  `[0,1]`. TB-74's time tail identifies the series sum at time one.
  Paste cells using the common field value at each join. The discrete
  cap suffices for this construction, including off-graph restarts.
  `sample_orbit` applies the same endpoint identity to the signed
  time changes of the actual TB-71 motion. Hence the scaled reference
  samples belong to `G`. These inductions supply witnesses only.
- [Tracking](../ThreeBody/PredictionDrift.lean). Write `S₀ = 2ᴮ` and
  `H=2^⌊B/5⌋`. The scaled launch chord `v` has norm at most `L/S₀`.
  Both endpoints are on the graph. Since `R` is `C²` at positive
  separations, its linear chord `w` satisfies `‖v-w‖ ≤ D L²/S₀²`.
  The first variation on `w` costs at most `C H L/S₀`. The remaining
  linear term costs at most `M A H³ D L²/S₀²` by Cauchy. For large `B`,
  `q = A L H³/S₀ ≤ 1/2`, so the full nonlinear tail is at most
  `2 M q² ≤ 2 M (A L)² H/S₀` by `H⁵ ≤ S₀`. Thus even this last term
  fits the same tracking scale. This is where the fifth power matters.
- [Assembly](../ThreeBody/PredictionStable.lean). The bound on `F₀`
  gives `‖P(u)‖ ≤ 1`; Cauchy and the mean-value theorem on the half
  patch give its Lipschitz bound. Increase `m` **after** estimating drift
  on the original disk, absorbing all constants and shrinking the tube.
  The learner's restart balls lie inside it, so the same cap supplies
  the real solutions from every required start.

## From two signed flows to one polynomial

[`RealTubes`](../ThreeBody/PredictionPhysical.lean) concerns exactly
two directions, independent of date and precision. At graph displacement
`≤ L/2ᴮ`, fix the input box exponent `k` before the dyadic step depth
`d`. Choose `R = 2ᵏ+1`; `Cell.depth` makes both signed steps safe.
Set `n = d+⌊B/5⌋`, `H = 2ⁿ/2ᵈ`. Since `H⁵ ≤ 2ᴮ`, tracking
`2ᵐ H/2ᴮ` fits [TB-68](R16-P.md)'s `2ᵐ/H⁴` clearance.

[`RealFlow`](../ThreeBody/PredictionMotion.lean) requires true
solutions in cell time from every start at distance at most
`2^(-(n+1)²)` from a mesh point. Their integer samples must be the
same real maps as in the complex tube. Uniqueness gives transport
on the mesh. The complex Lipschitz bound `2^(3n+2m+1)` keeps the
images of the much smaller learner balls within that restart radius,
so uniqueness also proves composition there. On the box of radius `R`
the step-scaled speed is at most `1/20` by `Cell.Safe`. The mean
value estimate up to first exit pays less than the one-unit margin.
This proves `Cell.Motion` without a separate bound on the paths.

[`Restart.nearby`](../ThreeBody/PredictionTubes.lean) takes `t ≥
(inputSize+4)²`, `u=t⁴`, reserve `t²`. For all sufficiently large `B`,
`(n+1)² ≤ t`. [TB-74](R16-cell.md)'s `Cell.learner` supplies both
`Analytic` and `Variation` on the same data. Its quadratic `P` is
fixed before launch and order. [`jetLaw`](../ThreeBody/PredictionPhysical.lean)
specializes [TB-75's `Cell.local_jets`](../ThreeBody/JetUniform.lean)
to `J=Cell.loss m n R` and `g=t²`, giving `Form.Local` in collected
coefficient norm with the same exponent for every sign and order.
[The range estimates](../ThreeBody/PredictionRange.lean)
use `P(n+4t⁴) ≤ 25 P(1)t⁸ ≤ t⁹` and `80t⁴+1 ≤ t⁹`.
Both `J ≤ 2^(7n+4m+8)` and a jet bound `2^(a(n+1))` fit `2ᵗ`
eventually for fixed `a,m`. Hence `Uniform.Horizon` has the same
exponents `9,2` at every reference, even with different thresholds.

[Cost](../ThreeBody/PredictionCost.lean). For a fixed cube and mass
scale choose `h` bounding the mass height and log box size. Reduced
dyadic denominators divide `2ᴮ`; the centered components have height
at most `3B+5h+4`. `Fixed.promised` reindexes [TB-70](R16-learn.md)'s
height parameter. `paid_search` identifies the first index in the
time and cumulative serialization theorems, adds the input charge
and substitutes `3X+5h+4` in their sum. The resulting single polynomial
is fixed before `B`. The uniform search theorem does not implement
the body of a trial.

## Version 8: closing the proof

[The optional bridge](../kam/Prediction.lean) applies the actual
[TB-71 `spatial_five_tori`](https://github.com/stefan-ernst/three-body/blob/a7f724994a24867128aaa0a77af48834bd93ec8e/kam/SpatialKAM.lean).
`of_normalization` uses `Physical.motion` for ordinariness and
translation, and its analytic immersion and fiber conditions for the
complex patches. The theorem chooses the rational mass scale and the
positive-volume family. Two constructions discharge its inputs.

**Binary machine.** [TB-70 v10](https://github.com/stefan-ernst/three-body/blob/79fe84dc57c06a72a1be09b6d4363f655865a1b0/ThreeBody/BlockComplete.lean#L44-L58)
proves `Trial.traces` by executing the adaptive construction from the
centered launch and its 21 perturbations. `Trial.from_traces` supplies
`Columns`. Together with `roundedReadout` and `checked_program` this
gives the trial used by the first-acceptance search above. In particular
`of_torsion_limits` has no machine, runtime or approximation hypothesis.

**Spatial normalization.** [TB-79's canonical change](https://github.com/stefan-ernst/three-body/blob/3e3098dc61228dd9de68be483144f511195ce587/research/R16-kam.md#from-the-coefficients-to-a-canonical-change)
requires seven analytic coefficients of the inclination correction
and one nonsingular torsion matrix. The following argument computes
them from the Newtonian potential, in the fixed unit Kepler convention
of the pinned cylinder theorem. Compare [Chierchia–Pinzari](https://www.mat.uniroma3.it/users/chierchia/REPRINTS/Invent11.pdf)
(7.17), (8.6–7), (B.31–32) and (B.41).

1. [Divide the potential difference](../kam/SpatialKAM/ProjectedJet.lean)
   twice along a slow ray. The fourth-order correction splits into an
   eccentricity Hessian of a projected planar average, explicit drift
   from the two orbital spins, and a pure inclination square. The
   [last term](../kam/SpatialKAM/VerticalEntry.lean) uses only modes
   zero and two of the fifth-power kernel and the known first harmonic
   of the inverse cube. At actions `(r,1)` it gives `β₂₂/r² → −3/4`.
2. [Complexify the projected mean](../kam/SpatialKAM/ProjectedAnalytic.lean)
   on LeanPool's separated polydisc. Rotate the pole onto the first
   axis and reflect the second coordinate. This splits the Hessian
   into parallel and transverse quadratic forms. Polarization after
   the canonical eigenframe gives [all seven Gram coefficients](../kam/SpatialKAM/ProjectedGram.lean)
   for every slow direction. Their [analyticity](../kam/SpatialKAM/AnalyticTilt.lean)
   is local at positive actions. It alone gives no limit at zero.
3. For the two mixed entries, summing both projections replaces their
   numerator by a dot product. Set `a=r²` and write the planar positions
   as `a x,y` with unit-axis orbits. The [dipole](../kam/SpatialKAM/UnitOrbit.lean)
   `(x·y)/|y|³` has zero mean: at fixed `x`, eccentric longitude
   turns the weighted integrand into the derivative of a periodic
   quotient. The [rationalized kernel](../kam/SpatialKAM/Quadrupole.lean)
   `(x·y)(|a x−y|⁻³−|y|⁻³)/a` extends jointly `C²` to zero ratio,
   with value `3(x·y)²/|y|⁵`. Compact integration gives a continuous
   horizontal Hessian `B(a)`.
4. At zero ratio, take one eccentricity direction at a time. Integrating
   the circular orbit gives `3/2` times the mean of `|x|²` or `|y|⁻³`.
   Kepler substitution changes the exponents to `3,−2` on the Jacobian
   `1−e cos F`. Both have quadratic coefficient `3` in `e cos F`.
   [RadialTrace](../kam/SpatialKAM/RadialTrace.lean) keeps the remainder
   smooth and proves the unnormalized second derivatives are `6π`.
   Thus [both diagonal values](../kam/SpatialKAM/TraceHessian.lean) of
   `B(0)` are `9/2`.
5. For each eigenframe column `v`, [restore the original scales](../kam/SpatialKAM/MixedTrace.lean).
   Its mixed entry is

   ```
   (r+1)/(2r) · r⁴ B(r²)[(v₀/√r,v₁)] +
   (v₀²/(2r²) + v₁²/2) · firstMode(r,1).
   ```

   [LeanPool's spectral projector estimates](../kam/SpatialKAM/FrameLimits.lean)
   give `c² → 1`, `s²/r → 0`, `cs/√r → 0` for first column `(c,s)`;
   `firstMode(r,1)/r⁴ → 3/2`. The unknown cross value drops out.
   The two scaled entries tend to `9/4+3/4 = 3` and `9/4`.
   With the planar block, [the determinant divided by `r⁸`](../kam/SpatialKAM/SpatialTorsion.lean)
   tends to `−27/16`. Select a small positive action with nonzero
   determinant. `Hierarchy.spatial_quartic` constructs `QuarticStep`,
   and `Hierarchy.five_tori` supplies the physical family for arbitrarily
   small positive rational planetary mass scales.

## Reproduction

From this version with the ordinary Mathlib cache (Lean 4.36 and
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):

```sh
lake build
lake env lean Play.lean
sh kam/fetch.sh
lake -f lakefile.kam.toml build
lake -f lakefile.kam.toml env lean kam/Check.lean
lake -f lakefile.kam.toml env lean kam/Prediction.lean
```

This uses the checksum-pinned LeanPool
[`44167a34`](https://github.com/LeanPool/lean-pool/tree/44167a341e1a72c107bf50790045832b41a12247/LeanPool/FixedSunPlanetaryKAM).
The root build has no LeanPool dependency. The optional build exports
`import Prediction`. The last command prints `R16c`, `Predicts`, `Paid`
and the theorem's type and axioms. The default optional build
[audit](../kam/KAMAudit.lean) rejects
the upstream challenge module and audits the visible declarations of
LeanPool, SpatialKAM and Prediction. The theorem depends only on
`propext`, `Classical.choice` and `Quot.sound`.
