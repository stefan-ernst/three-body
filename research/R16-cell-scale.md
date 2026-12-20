# R16-cell-scale · Inverse-mesh long maps

Version 1, 20 December 2026 · TB-153 · [contract](../scripts/contracts/CellScale.lean)

**Question.** For the spatial tori of [R16-integration](R16-integration.md),
can a physical launch error of order `1/L` support `L` signed cells
and the [common polynomial](R16-P.md) for all eligible restarts?
Yes, including independent perturbations in all three reciprocal
coordinates at restart. The moving-frame step must preserve their
offsets exactly. A bound on just its last derivative row loses the scale.

## 1. Physical statement

Use masses `(1,μ,μ)`, `μ` positive rational. Let `K` give two relative
positions and two relative velocities in three dimensions as an analytic
function of five angles in turns. Assume full rank everywhere, period
fibers exactly the integer translates, nonresonant `ω`, positive third
component of angular momentum at angle zero, and ordinary Newtonian
motion for every `K(θ+tω)` in centered coordinates, for all real `t`.
These are inputs, not tests to be performed on the launch.

[CellScale.physical](../ThreeBody/CellScalePhysical.lean) gives a box
exponent `k` and, above any requested minimum depth, a depth `d`,
`m ≥ max(d,k)` and a single polynomial `q` over the naturals of degree
at most two. For **every** `n ≥ 20m+10`, put `L = 2^n`. Take any
`θ` and real relative launch `y` with `‖y−K(θ)‖ ≤ 2^−m/L`. Use
the exact centered graph lift of `y` as the initial state and either
step `h = ±2^−d`. Write `zᵢ` for the resulting exact mesh, `φⱼ` for
the duration-`j` map on the polynomial lift. All norms are max norms.

* For ordinary launches, `Result.orbit` identifies `zᵢ` with the
  position, velocity and positive reciprocal graph at time `ih` of
  a Newtonian solution throughout `0 ≤ t/h ≤ L`. It rescales the
  lifted solution to the unit interval, applies `path_graph`, then
  returns to signed physical time.
* For all `0 ≤ i,j ≤ L` the complex extension of `φⱼ(2^k ·)` is
  analytic on a neighborhood of the **closed** ball of radius
  `2^−m/L²` about `zᵢ/2^k`, bounded by `2^k`. There is no `i+j`
  restriction here. At every real start within `2^−((n+1)²)` of
  `zᵢ` the same maps sample an actual lifted solution on `[0,L]`
  in cell units. Off the graph its equation uses the supplied
  reciprocals, not recomputed ones.
* For every `s ≥ (n+1)²` and `j ≤ L` there is one vector of 21 real
  polynomials of total degrees ≤ `q(n+s)` and coefficients bounded by
  `2^q(n+s)`. Its value at `a/2^k` differs from `φⱼ(a)` by at most
  `2^−(4s)` for **every** `i+j ≤ L` and `‖a−zᵢ‖ ≤ 2^−s`. Only the
  budget, not the polynomial itself, is uniform over launches.

`inverseMesh` takes any fixed positive launch prefactor `C`. Choose
`2^j ≥ C`, `b₀ = j+m+d`. For all large `B`, `n=d+(B−b₀)` works for
all `‖y−K(θ)‖ ≤ C/2^B`, simultaneously for both signs. Thus the
duration is `2^(B−b₀)`. Compactness was applied to the local Lipschitz
estimates of the physical graph **before** choosing a phase or launch.
The independent contract `Review.CellScale.signed` uses Cartesian
Newton equations, writes out the lifted vector field, and checks the
same mesh in the disk, enlarged zone and polynomial conclusions.

## 2. Why the scale survives

1. **Conservation.** [Atlas.frozenGerm](../ThreeBody/PredictionRows.lean)
   combines `step_bias` with the two calibrations. [exactStep](../ThreeBody/CellScale.lean)
   continues this identity on the connected complex transition box.
   For the inverse chart, [calibration](../ThreeBody/CellScaleRun.lean)
   first continues `wₑ²(oₑ + gapₑ) = 1`, with the bilinear squared
   distance `gapₑ`. This excludes zeros before dividing. The true
   final row is `o′=o`, even away from the graph.
2. **Summation.** Put `a=ε/L`, `A=‖slide‖`, `Y=‖middle‖`,
   `O=‖o‖` and `b=max(Y,O)`. Expand at the current slide, using
   [Flag.step](../ThreeBody/PredictionFlag.lean). For `Y₀≤a`,
   `O₀≤a²` and `b≤2a`, the increments are at most `2Ca` and
   `C(O+b²)≤5Ca²` in the first two rows. `Exact.run` inducts with
   `A₀+2Cia`, `a+5Cia²`, `o₀`. Require `5Cε≤1`, `2a≤min(1,R/2)`
   and `A₀+2Cε` within the reserved margin. The result applies from
   every phase. `Control.enter` uses the calibrated last row rather
   than paying for it by the full displacement.
3. **Real tracking.** At the current slide, discard the other rows.
   [Patches.rephase](../ThreeBody/CellScalePhase.lean) centers this
   possibly complex point by subtracting the mass-weighted position
   mean and scaling. This removes the translation on the real layer.
   The real solution stays centered by the exact first-moment and
   momentum updates. A local phase retraction maps real points into
   the real torus by construction from an immersion readout. The
   fixed-point identity after centering extends in all eight **slide**
   coordinates. It therefore fixes the complex comparison point.
   The triangle inequality and the uniform Lipschitz bound charge
   only the dropped rows, `O(ε/L)`. Reality of the inverse moving
   frame is unnecessary. Compact phase patches have an outer radius
   `4r`, inner radius `2r` and Lipschitz price at most `1/r`.
4. **Restart.** In unscaled coordinates write `p` for the lifted
   retraction, `v=x−p` and `β` for the offset. For `4‖v‖≤R` and
   `|λ|≤2`, [chord](../ThreeBody/CellScale.lean) gives

   `‖β(p+λv)−λβ(p+v)‖ ≤ 12(‖v‖/R)²`

   when `β(p)=0` and `‖β‖≤1` on the analytic ball of radius `R`.
   Subtract the linear Taylor formulas at `λ` and `1`; the linear
   terms cancel. [Control.restart](../ThreeBody/CellScaleRestart.lean)
   pays the remaining first-order term using distance to a zero-offset
   point, not distance to `p`. In scaled coordinates the two admissible
   distances are `η/L²` and `η/L` respectively. First choose `η` for
   restart, then track with `τ` satisfying `2τ≤r/4` and
   `(1+r⁻¹)2τ≤η`. On each overlapping patch the true mesh point
   supplies the zero offset. The chord itself need not have zero offset.
5. **Two radii.** [disks](../ThreeBody/CellScaleDisks.lean) uses
   `2^−m/L³` around the retraction of every point of the fixed
   complex patch for coefficient growth. For accuracy only, apply
   [two_radius_line](../ThreeBody/ChartNormal.lean) on the bounded
   analytic scalar disk just proved. [common_on](../ThreeBody/ChartCommon.lean)
   glues on the actual union of required launch balls, with the same
   degree, height and localization costs. [promise](../ThreeBody/CellScalePromise.lean)
   chooses `q` before either signed patch radius. An ambient ball
   of order `1/L` would permit first-order reciprocal errors.

## 3. Learner checks and boundary

For [R16-learn §§1,8](R16-learn.md) use `R=2^k+1`,
`b=3n+2m+4` and `J=R·2^(2b)` as in [Cell.margins](../ThreeBody/CellVariation.lean).
When `(n+1)² ≤ 2u`, `J+1≤2^(2u)` and the inflated radius
`(J+1)2^−(4u) ≤ 2^−(2u)` fits the inner half of the independent disk.
[Tubular.zones](../ThreeBody/CellScaleZones.lean) proves the box
and `J`-Lipschitz bounds there, using the sharper scaled complex
Lipschitz price `2^(2n+2m+1)`. `Tubular.stencil` supplies the
`4·2^−b` complex line for every coordinate, polynomial label, mesh
index and duration. The extra factor four is inside the analytic
domain. For `u=t⁴`, `t≥(n+1)²`, the precision condition holds;
`log₂ J` grows only linearly in `n` with `k,m` fixed.

This resolves the **long-map and common-polynomial** question. It
does not assert a new binary running time. To transfer the horizon to
the machine, instantiate the local coefficient, variation and jet
interfaces on these disks, check the common schedule and transfer
the constants to the grid. The all-real certificate of [R16e](R16e.md)
also needs complex **physical launch** estimates. The already verified
machine result remains [R16c](R16-integration.md) at `2^⌊B/5⌋`.

Reproduce with `lake build`, `lake env lean Play.lean` and
`python3 scripts/audit_lean.py --claims main`. See the
[source comparison](../PRIOR_WORK.md#tb-153--inverse-mesh-cells-and-the-complex-chord).
