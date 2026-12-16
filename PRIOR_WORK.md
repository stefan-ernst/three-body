# Three-body results: prior work and open questions

**No mathematical priority claim.** The ten-scalar reduction and equilateral
solutions are classical, and both have close Lean precedents. The most
specific results worth comparing further are the force commutator test and
the single-coordinate Koopman obstruction for every sampling interval.
Both follow from familiar mathematics. The contribution we can verify is
an explicit chain of Lean proofs from the same Newtonian equations.

This comparison covers [the proofs at `75063ae`](https://github.com/stefan-ernst/three-body/tree/75063ae/ThreeBody)
as of 16 December 2026. Section and equation numbers refer to the linked
preprints. We inspected the cited external Lean statements, without rebuilding
those projects. The [project README](https://github.com/stefan-ernst/three-body/blob/main/README.md)
gives our formulas and reproduction commands.

## TB-6 · Ten measurements and the entire distance history

Moeckel and Montgomery explicitly credit Lagrange with **ten** invariant
variables in any dimension in the [introduction to their reduction paper](https://arxiv.org/abs/1202.0972).
See also [Albouy and Chenciner, *Inventiones* 131 (1998), 151–184](https://doi.org/10.1007/s002220050200).
The direct equation-level match is [Chenciner, §2.2](https://arxiv.org/abs/1111.1334):
his Gram matrix has blocks `β, γ−ρ, γ+ρ, δ`. For three bodies the symmetric
blocks `β, γ, δ` contribute three entries each, the skew part `ρ` one.
Our `scalars_toTable` writes these in an edge basis. Differentiating this
Gram matrix gives the same closed system up to basis and transpose conventions;
compare [Dullin and Montgomery, §2 and §6.4](https://arxiv.org/abs/2504.01272).

There is also a **direct formal precedent**. In `flyryan/three-body-lean`,
[`ThreeBody.Space.Sides.inputs`](https://github.com/flyryan/three-body-lean/blob/f2ab5cf3a26169446382b120836a5f3cb050478e/ThreeBody/SpatialSideInputs.lean#L24-L69)
compares three rows `(edge², edge·velocity, velocity²)` and one signed cross
term. To translate conventions, write `a = AB`, `b = AC`, `u = a′`, `w = b′`.
Their consecutive edges are `a, b−a, −b`. Reordering the rows gives our
nine numbers, and the tenth agrees exactly:

```text
a·(w−u) − u·(b−a) = a·w − b·u.
```

Our `distances_unique` proves sufficiency on a common open connected
collision-free interval, including alignments. Their theorem gives an **iff**
for maximal flights from ordinary starts under their continuation rules.
When all three rows within a launch coincide, the skew values need not agree.
Their [distance-derivative test](https://github.com/flyryan/three-body-lean/blob/6ae5f73da9940d99f606b4f19049d8762ddc6be8/docs/SideRecord.md)
is a different measurement protocol. Neither counting ten entries nor bounding
the derivative order proves a minimum number of arbitrary smooth measurements.

## TB-3 · Recovering the spatial state

[Kol, *Natural dynamical reduction of the three-body problem*](https://arxiv.org/abs/2107.12372),
introduction and §2, explains the singularity of side coordinates at alignment
and the role of the rotating frame and angular momentum. Our `reconstruct_observe`
uses the orientation, mass-weighted position and both momenta in addition to
the side lengths and rates. It does not recover an absolute state from shape
alone. `Collinear.no_universal_bend` exhibits two states with equal readings
and equal energy but different second derivatives of half a squared distance.
The example makes a known degeneracy explicit; conservation of energy and
momenta and embedding planar motions in space are standard.

## TB-5 · Equilateral motion and the clock

[Kol, eq. (3.9)](https://arxiv.org/abs/2107.12372) gives `Ω² = GM/R³`.
[Qianli Ma's Lean theorem](https://github.com/hkjtsgmc79-boop/lagrange-three-body-lean/blob/b265d5560ef71e555b9666ff8d9becfb9c7cfd0f/LagrangeThreeBody/PublicStatement.lean)
constructs circular equilateral motion with arbitrary positive masses, `G`
and side length, including the period law. `Circular.solves` uses `G = 1`
and three real coordinates with the third identically zero.

For varying size, [Chenciner, §§3.4–3.5 and 4.2](https://arxiv.org/abs/1111.1334)
describes the Kepler reduction of homographic motions. With nonzero specific
angular momentum magnitude `h`, the angle satisfies `dθ/dt = h/r²`.
Thus `Δθ = h Δτ` and the classical orbit equation
`d²(1/r)/dθ² + 1/r = M/h²` gives our `Solves.inverse_radius`.
We assume an equilateral trajectory and a supplied clock `dτ/dt = 1/r²`;
the formula still requires a conversion to physical time.

## TB-4 · Commutators and changes of variables

The force block is a relative-coordinate version of the Wintner–Conley
operator ([Chenciner, §2.1](https://arxiv.org/abs/1111.1334)).
`generator_clock_iff` follows by multiplying the first-order block matrices
and recovering all three distances from the force block. For the force blocks
alone, `force_bracket` factors their commutator into a mass matrix times the
determinant of their two vectors `(r₀₁⁻³−r₁₂⁻³, r₀₂⁻³−r₁₂⁻³)`.
`Solves.no_commuting_clock` uses this when two equal sides have different rates
and the third side differs in length. This concerns a common dilation with
its associated clock and a fixed basis. A commutator between forces at **two
times** differs from the force–inertia commutator in reduction theory.
We did not locate the exact two-time criterion in the sources reviewed.

## TB-7 · A universal linear position predictor

- [Brunton et al., §3](https://arxiv.org/abs/1510.03007) describe finite
  Koopman-invariant spaces containing state variables. Their framework is the
  relevant comparison. Broad impossibility claims based on equilibrium counts
  have [counterexamples by Arathoon and Kvalheim](https://arxiv.org/abs/2306.15126).
- [Dylewsky et al., introduction](https://arxiv.org/abs/2005.14321) explain the
  frequency limit of a fixed finite linear operator. [Pan and Duraisamy,
  Theorem 1](https://arxiv.org/abs/1902.05198) relate exact delay prediction to
  Fourier support for a uniformly sampled periodic signal. [Lusch, Kutz and
  Brunton, pendulum example](https://arxiv.org/abs/1712.09707) instead allow
  frequency to vary with the orbit.

`Koopman.no_fixed_matrix` uses a **family** of pure tones, not a continuous
spectrum on one orbit. For each fixed positive mass triple, one common
matrix and linear readout would have to reproduce even just body 0's x
coordinate or the x component of edge 01. The features can be arbitrary;
no smooth embedding of the whole phase space is assumed. For every fixed
step `δ > 0`, we can choose arbitrarily many radii with distinct `Ωδ` in
`(0,1]`, preventing sampled frequencies from coinciding. `mode_bound` isolates
each orbit using only forward shifts, or second derivatives in continuous time.

This is an elementary application of the frequency restriction. We did not
find this exact Newtonian single-output statement in the papers checked.
It rules out neither all finite formulas nor orbit-dependent matrices. Each
test orbit has **constant distances**, so the proof does not decide whether
distances admit such a model.

## Open in this project

[Windshift epic TB-1](https://live.windshift.dev/workspace/TB/item/1) tracks
these questions. “Open” describes our work, not the state of the literature.

| Item | Question |
| --- | --- |
| TB-12 | Can a fixed linear model predict a distance or its square? |
| TB-11 | Does choosing the matrix once per orbit suffice? |
| TB-9 | Which restricted nonlinear readouts or clock changes permit direct prediction? |
| TB-8 | How many continuous or smooth measurements are necessary, generically and globally? |
| TB-10 | What counts as direct evaluation, and how does it relate to [Doron-Arad and Mossel, Theorem 1](https://arxiv.org/abs/2612.22767) on computational hardness? |
| TB-13 | Are there earlier exact statements of the two-time commutator or scalar Koopman results? |

For TB-8, [Poznanski's planar result](https://github.com/atp89/planar-three-body-order/tree/f651c449637b78189ca92971796cfe168d960858)
concerns the minimum polynomial differential order of **one squared distance**,
not the number of inputs for the three spatial distance histories. For TB-10,
the preprint's complexity claim is separate from our exact-real Lean proofs;
we have not independently checked its proof artifact.
