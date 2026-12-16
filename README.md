# Three-body experiments in Lean

Newtonian gravity in three dimensions, with positive masses, `G = 1`, and
labeled bodies 0, 1 and 2. The proofs use real numbers. `Orbit.lean` is a
separate floating-point simulation.

```sh
lake build
lake env lean Play.lean    # inspect theorem statements, axioms and worked examples
lake exe orbit aligned     # compare two initially identical lines of bodies
lake exe orbit             # circular triangle with and without a vertical kick
```

The project pins Lean and Mathlib 4.36.0. On a fresh checkout with Elan installed,
run `lake exe cache get` before building to fetch Mathlib's precompiled files.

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
