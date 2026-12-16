# Three-body results: prior work and open questions

**No mathematical priority claim.** The ten-scalar reduction and equilateral
solutions are classical, and both have close Lean precedents. The most
specific results worth comparing further are the force commutator test,
the single-coordinate Koopman obstruction and the uniform absolute-error
obstruction on a single parabolic orbit. The contribution we can verify is
an explicit chain of Lean proofs from the same Newtonian equations.

The initial comparison covered [the proofs at `75063ae`](https://github.com/stefan-ernst/three-body/tree/75063ae/ThreeBody).
It now includes TB-11, TB-12 and TB-18. Section and equation numbers refer to the linked
preprints. The initial comparison used the external Lean statements. For
subsequent checks [TB-17](https://live.windshift.dev/workspace/TB/item/17)
pins [flyryan's source at `dcfa48c`](https://github.com/flyryan/three-body-lean/tree/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec).
The [Lean bridge](https://github.com/stefan-ernst/three-body/blob/main/foundation/Bridge.lean)
compares the ordinary equations, including the mass normalization and
collision-free domain. This is a targeted check, not a full external audit.
The [project README](https://github.com/stefan-ernst/three-body/blob/main/README.md)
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

## TB-11, TB-12 and TB-18 · One parabolic launch

The orbit is a classical equilateral homographic solution (see Chenciner
above). [Weber, *Parabolic Trajectories*, equations 235–239](https://orbital-mechanics.space/time-since-periapsis-and-keplers-equation/parabolic-trajectories/)
gives Barker's equation and the real radical inversion, citing Meire (1985).
For unit closest approach and gravitational parameter `M`, the specific
angular momentum is `√(2M)`, so Weber's `2Mₚ` is our `√(M/2)t`.
[`Parabolic.solves` and `distance_formula`](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/Parabolic.lean)
check the three accelerations and direct distance formula in physical time.

Constant-coefficient recurrences and closure under pointwise multiplication
are standard in the theory of C-finite sequences; see [Kauers and Zeilberger,
*Factorization of C-finite Sequences*](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimPDF/Cfac.pdf).
Our [finite-shift argument](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/LinearPrediction.lean)
uses only injectivity of forward difference on a subspace with no nonzero
constants. For the exact test use sequences tending to zero. For the
[bounded-error test](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/UniformError.lean)
use sequences whose Cesàro means from every fixed offset tend to zero.
Differences of bounded errors belong to the latter space by telescoping.

Unlike the circular family in TB-7, **one launch per positive mass triple**
works for all steps. Both `r` and `Δ(r²)` diverge while their increments
vanish. A bounded error in `r²` gives a bounded error in `Δ(r²)`. Thus even
polynomials of finitely many linear model outputs have unbounded absolute
error for either target on every infinite forward grid. This does not cover
bounded orbits, relative tolerances, or predictors redesigned as the horizon
grows. The radical formula for this very orbit shows why an obstruction for
polynomial readouts cannot establish a general computational lower bound.

## TB-9 · Arithmetic and nested square roots

The classical constructible-root theorem says that a cubic over the
rationals with a constructible root has a rational root; see
[*Notes on Quadratic Extension Fields*](https://users.math.msu.edu/users/shapiro/pubvit/Downloads/QuadExtn/quadxtn.pdf).
[`SquareRoots.lean`](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/SquareRoots.lean)
specializes the conjugation argument to `x³ + 3x² = c` with odd natural
`c`. In a real tower starting at `ℚ`, a new root `a+bz` with `z²` in the
previous field forces a root `−3−2a` in that field. Descent and parity
exclude every such tower. The argument permits either real sign of a root.

For the unit-periapsis parabolic launch of total mass 2, the cubic has
`c = 4 + 9n²` at time `n`. For equal masses `2/3` the complete initial state
is in `ℚ(√3)`, so supplying those coordinates and velocities gives no escape
at odd natural times. Input constants matter: the total-mass condition
alone does not place arbitrary individual masses in a square-root tower.
The time here is physical; changing clocks (TB-4, TB-5) would still
require computing the clock value. The explicit radical inversion works,
as does certified approximation by TB-19 without evaluating radicals.
No orientation recovery is needed for a scalar distance. This algebraic
restriction and the linear-model restriction concern different languages:
linear models in TB-11 can use arbitrary real coefficients and initial states.

## TB-20 · Changing shape and a logarithmic correction

Chazy's expansion for hyperbolic escape has a linear term, a logarithm,
an offset and a decaying remainder. See Duignan, Moeckel, Montgomery and
Yu, [*Chazy-Type Asymptotics and Hyperbolic Scattering for the n-Body Problem*](https://arxiv.org/abs/1910.05871v2).
The logarithm and the isosceles reduction are classical. The pinned
flyryan examples have different goals: [MovingLineup](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/MovingLineup.md)
bounds an expanding motion through first alignment;
[AlmostSymmetric](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/AlmostSymmetric.md)
has a bounded pair and an escaping third body. Their
[escape observables draft](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/escape_observables.md)
discusses classification using limiting velocities.

Here the equal-mass triangle is exactly isosceles, all separations grow
without bound and the shape differs from the initial shape at every
positive time. [The forward construction](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/Escape.lean)
uses a bounded auxiliary field and proves the cutoffs inactive.
For the base, [subtracting the limiting linear trend](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/EscapePrediction.lean)
leaves unbounded logarithmic drift with vanishing increments, so the
TB-18 obstruction applies on every uniform forward grid.

[EscapeLog.lean](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/EscapeLog.lean)
proves a complementary positive result from the equations. Scaling the
two coordinates by `1+t` keeps them above 1, where an explicit force
estimate bounds the error in replacing them by their limiting velocities.
Two derivative comparisons give a base remainder at most
`96μ(2+log(1+t))/(1+t)` for **all** `t ≥ 0`. On a grid geometric in
`1+t` with ratio `r`, the ordinary annihilator `(X−1)²(X−r)` cancels the
three leading terms. The resulting jump bounds truncation and propagation
of errors in three measured inputs. This uses a different time grid and
an approximate identity, not an exact recurrence of the Newtonian flow.
[The launch-only bounds and costs](https://github.com/stefan-ernst/three-body/blob/main/COST.md#changing-shape-tb-20)
require no fitted constants but lose precision as time grows.

## Research priorities

[Windshift epic TB-1](https://live.windshift.dev/workspace/TB/item/1) asks
what it costs to predict **one output at physical time T**. Determining the
whole history uniquely does not tell us how to evaluate that output.

**Cost versus horizon.** [TB-10's cost contract](https://github.com/stefan-ernst/three-body/blob/main/COST.md)
defines the input classes, precision, collision promise and accounting
for a single certified pair distance. TB-19 uses the parabolic launch
as a control. Its [direct evaluator](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/DistanceCertificate.lean)
eliminates Barker's anomaly and bisects the resulting monotone cubic with
integers. The Lean proof covers the search, comparison budget and width;
the [bit-cost estimate](https://github.com/stefan-ernst/three-body/blob/main/COST.md#parabolic-control-tb-19)
uses ordinary schoolbook arithmetic. TB-16 compares against a validated baseline. Timing a
program and proving a bit-complexity bound are separate tasks.

Use `flyryan/three-body-lean` as a reference for [distance observations](https://github.com/flyryan/three-body-lean/blob/6ae5f73da9940d99f606b4f19049d8762ddc6be8/docs/SideRecord.md),
[continuation and series evaluation](https://github.com/flyryan/three-body-lean/blob/6ae5f73da9940d99f606b4f19049d8762ddc6be8/docs/Series.md)
and [forecast costs](https://github.com/flyryan/three-body-lean/blob/6ae5f73da9940d99f606b4f19049d8762ddc6be8/docs/Prediction.md).
Distinguish their checked bounds from proposed algorithms in the drafts.
TB-15 contributed the force commutation criterion in their coordinates as
[upstream PR #1](https://github.com/flyryan/three-body-lean/pull/1).

**Expression classes.** TB-21 asks what it costs to obtain the three
inputs of the changing-shape jump directly from the launch. Revisit measurement
minimality (TB-8) when a predictor needs it. TB-13
tracks prior art for the two-time commutator and scalar Koopman statements.
“Open” describes our work, not the state of the literature.

For TB-8, [Poznanski's planar result](https://github.com/atp89/planar-three-body-order/tree/f651c449637b78189ca92971796cfe168d960858)
concerns the minimum polynomial differential order of **one squared distance**,
not the number of inputs for the three spatial distance histories. For TB-10,
[Doron-Arad and Mossel, Theorem 1](https://arxiv.org/abs/2612.22767) varies
the input instance and reports hardness even at fixed prediction time.
It does not by itself give a lower bound as T grows for one fixed launch.
We have not independently checked its proof artifact.
