# R20d-tide · Which way is the tide changing?

Version 1 · 20 December 2026 · TB-179 · [Register](../RESEARCH.md) ·
[Prior work](../PRIOR_WORK.md#tb-179--a-curvature-test-on-a-bounded-variation)

**Question.** Could a measurement of the instantaneous tidal strength
alone give the almost preserved squared length required by [R20d §2](R20d.md#2-the-spatial-statement)?
Even on a bounded, periodic normal equation, **no**. In the same fixed
inertial coordinates, two phases with identical strength need different
forms. The signed radial rate restores an exact invariant here.

## 1. What is being tested

Use physical time, positive masses, `G=1` and distinct positions. With
mass matrix `M₀` and potential energy `V=−Σ_{i<j}mᵢmⱼ/|qᵢ−qⱼ|`,
the [Eisenhart lift](https://arxiv.org/pdf/hep-th/0512188) uses
`dqᵀ M₀ dq + 2 dt du − 2V dt²` (rescaled §5.1). The spatial geodesic
equation with time as parameter is `M₀ q″=−∇V`; varying at fixed time
gives `ξ″=−M₀⁻¹ Hess(V) ξ`. Each inverse distance is harmonic off
collision, so the tidal operator has trace zero. This does not make
individual directional tides vanish.

Test a **positive scalar** coefficient `k` on a closed normal mode
`z″=−kz`. Allow any quadratic form `G(k; z,w)` on height and physical
vertical speed `w`. The form may depend on the launch, step, date and
precision. It receives no additional phase information. Neither a
phase-dependent change of frame nor the full tensor is covered.

## 2. A genuine Newtonian quotient (paper)

Take the [TB-125 ellipse](R20a-ellipse.md#1-the-leaf-and-the-clock):
`m=(20,2,20)/7`, positions `(-X,0,X)`, velocities `(-V₀,0,V₀)`.
Launch at `X=(2/5,0,0)`, `V₀=(0,2,0)`. Write `e=3/5`, `b=4/5`,
`C=cos a`, `S=sin a`, `r=1−eC`, `t=a−eS`. Then

```
X=(C−e,bS,0),       V₀=(−S,bC,0)/r,       ṙ=eS/r.
```

Use the whole periodic curve as carrier. The following **weaker**
constraints retain a two-dimensional normal quotient. In the
[21-coordinate field](../ThreeBody/BlockArc.lean) impose the displayed
outer symmetry, stationary middle and reciprocals `(u,u,u/2)`.
These 14 independent linear rows are preserved: substitution gives
`X′=V₀`, `V₀′=−u³X`, `u′=−u³ X·V₀`. Add four rows

```
F=u²|X|²−1=0,             H=|V₀|²/2−u=−1/2,
A₁=e, A₂=0,               A=(|V₀|²−u)X−(X·V₀)V₀.
```

Modulo the linear equations `F′=−2u²(X·V₀)F`, `H′=0`, `A′=u F V₀`.
This gives polynomial cofactors: subtracting the linear substitutions
one at a time expresses every discarded term in their ideal. On `F=0`
near launch eliminate `u=1/|X|`. The `(H,A₁)` minor in `(X₁,V₀₂)`
has rows `(25/4,2)` and `(4,8/5)`, determinant 2. Both rows vanish
on the `X₂` column while `∂A₂/∂X₂=−5/2`. Rank 18 persists along
the carrier by the cofactor equation and invertible flow derivative.

The kernel consists of the phase tangent and the two free vertical
entries `(z,w)=(δX₃,δV₀₃)`, with zero reciprocal variation. They are
orthogonal to the planar tangent, and remain vertical since `δu=0`.
Thus the quotient really has `z′=w`, `w′=−r⁻³ z`. Fixing the entire
spin vector instead would remove the test. No transverse perturbation
of the exact launch is an algorithm input.

## 3. Two forward tests

All solutions in this plane have the form

```
Z(t)=(C−e)x+S y,       W(t)=(−S x+C y)/r.
```

The determinant is `(C²−eC+S²)/r=1`; the matrix and its inverse
are bounded and periodic. Put `τ=3/4`. At `t=τ` one has
`π/3<a<π/2` by the increasing clock. Put `u₁=√C`, `v₁=√(e−C)`.
Then `S²−(u₁v₁)²=r>0`, so

```
L=(S+u₁v₁)/(S−u₁v₁)>1.
```

For the amplitudes `(x,y)=(u₁,−v₁)` the pair at **+τ** equals the
pair at **−τ** for amplitudes `−L(x,y)`. Indeed the first is
`−(S+u₁v₁)(v₁,u₁/r)` and the unscaled second is
`(S−u₁v₁)(v₁,u₁/r)`. The tide `k=r⁻³` agrees as well.

Suppose a single short step of length `τ/m` at every phase costs
a factor `D≥0` in squared length, `m≥1` an integer. First use `m`
steps from `0` to `τ` on the first solution. Reuse the identical
reading at `−τ` on the second and use `m` forward steps to `0`.
The final squared length is `L²` times the initial positive one,
forcing **`D^m ≥ L`**. This comparison joins inequalities, not orbits.
It requires no bound on conditioning or regularity.

For R20d choose `T=(3/4)2ⁿ`, `m=2^d₀`, `N=m 2ⁿ`. The permitted
`D=1+1/(8N)` gives `D^m ≤ exp(1/(8·2ⁿ)) → 1`, contradicting the
fixed gap even if `m` varies. Thus a general theorem inferring this
restricted metric from bounded transport would be false.

## 4. A local correction and its limits

Here the [Ermakov–Lewis invariant, §4.1](https://arxiv.org/pdf/0803.1824)
has an available auxiliary solution: `r″+kr=b²/r³`. In fact

```
(bz/r)² + (rw − ṙz)² = b²x² + y².
```

The left side uses only local state data: `r=1/u`, `ṙ=u X·V₀`.
It is uniformly positive definite since the change of variables has
determinant `b` and bounded entries. It extends analytically on a
fixed neighbourhood and a constant rescaling covers the ambient
norm. The short-step loss is exactly one for both signs. On this
fixed carrier `r=1−e(X₁+e)`, so even division by `u` is unnecessary.
Evaluation takes a fixed number of rational operations on a rational
probe, hence polynomial bit work in its encoding. These are local
tests, not a request for the unknown radius at the target date.

[Lean](../ThreeBody/TidalTilt.lean) and the [independent contract](../scripts/contracts/TidalTilt.lean)
check the oscillator in the TB-125 clock, signed identity and uniform
loss over all subdivisions. The lift, identification of the quotient,
asymptotic comparison and cost interpretation are paper arguments.
The exact TB-125 predictor was already available. There is no general
date-cost improvement, lower bound on prediction, or exclusion of
metrics using the full directional tensor.

**Open.** On changing-shape recurrent carriers can a static function
of the local tidal operator and its signed derivative supply a
well-conditioned normal form satisfying R20d's defect and analytic
bounds? A construction must specify the surviving quotient and charge
the cost of finding and verifying the form. Solving an auxiliary
oscillator along the unknown flight would not suffice.

**Follow-up.** [R20d-frame](R20d-frame.md) treats all centered vertical
variations of compact planar motion, including changes of shape and
alignments, at zero spin and for a finite small-spin regime.
