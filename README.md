# Three-body experiments in Lean

Newtonian gravity in three dimensions, with positive masses, `G = 1`, and
labeled bodies 0, 1 and 2. The proofs use real numbers. `Orbit.lean` is a
separate floating-point simulation.

**Can we predict one quantity at a distant physical time without tracing
the intervening orbit?** We study three questions: whether one finite
linear model can predict distances, whether choosing a different operator
for each launch helps, and how the cost of a prediction grows with the
time horizon. See [research priorities](PRIOR_WORK.md#research-priorities)
and the [comparison with published work and Lean proofs](PRIOR_WORK.md).

```sh
lake build
lake env lean Play.lean    # inspect theorem statements, axioms and worked examples
lake exe orbit aligned     # compare two initially identical lines of bodies
lake exe orbit breathing   # test a changing clock on an expanding/contracting triangle
lake exe orbit             # circular triangle with and without a vertical kick
```

The project pins Lean and Mathlib 4.36.0. On a fresh checkout with Elan installed,
run `lake exe cache get` before building to fetch Mathlib's precompiled files.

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
name. This workspace shares the root Mathlib cache. The default check builds
only the upstream dependencies used by the bridge. For additional checks,
build the specific module there (for example `lake build ThreeBody.SpatialSideInputs`)
and import it alongside `Bridge`. Collision continuation and bounds on series
evaluation require their own hypotheses.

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

Each circular orbit itself has an elementary formula. This explains the
scope of the proof: it does **not** rule out a formula with a frequency
computed from the initial conditions, a nonlinear readout, a different
clock, or approximation. It also does not settle a linear lift of the
**distances alone**: those are constant on these circular orbits.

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
`ThreeBody/Collinear.lean` checks the values and the impossibility of predicting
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
