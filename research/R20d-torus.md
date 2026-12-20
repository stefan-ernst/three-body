# R20d-torus · A bounded vertical response without a repeating shape

Version 1 · 20 December 2026 · TB-179 · [Register](../RESEARCH.md) ·
[Prior work](../PRIOR_WORK.md#tb-179--a-curvature-test-on-a-bounded-variation)

**Question.** Can the [cycle test](R20d-cycle.md) be replaced on
genuinely nonperiodic carriers at nonzero angular momentum? The two
rigid tilts are known. The issue is the other two vertical directions,
including on orbits that repeatedly pass through alignment.

**Answer on paper, using external computer-assisted inputs.** Set
`G=1` and all masses one. In any prescribed open neighbourhood of
the labelled planar eight and its planar rotations, there is a compact
set of launches of **positive eight-dimensional planar volume** with
the following properties. Use centered relative positions and velocities
in a fixed plane. On this set:

* The motions stay in the neighbourhood, with uniform clearance and
  positive spin bounded away from zero. They change shape and never
  repeat even modulo axial rotation.
* On each supporting analytic torus the four centered out-of-plane
  variations admit a positive invariant quadratic form analytic in the
  state on the torus. For every signed physical time `T`, the vertical
  transition has norm `≤C`, and the full centered spatial derivative
  has norm `≤C(1+|T|)`. These estimates also hold on a common complex
  phase strip. Constants depend on the selected set.
* In particular the spatial paired-block result applies around these
  **planar** launches, including sufficiently close nonplanar rational
  probes for finite dates (§5). No normal frame or frequencies are
  query inputs.

This is an existence argument for an analytic correction on selected
tori. It does not recover that correction from a bounded jet of the
tidal field. The gain over [R16-eight §5](R16-eight.md#5-a-planar-predictor-and-its-cost)
is control of spatial probes. The spatial tori of [R16-tilt](R16-tilt.md)
stay away from the planar pole and do not give this by restriction.

## 1. Two shape frequencies and one transverse angle

Use [R16-tilt §§2–4](R16-tilt.md#2-matching-the-two-finite-inputs),
including its orbit match, normalization and finite conjugacy. In
particular the inputs are [Kapela–Simó §5.2 and the associated archive](https://arxiv.org/pdf/1105.3235)
for the fast twist, and [Maissouradze §§12–12.4](https://arxiv.org/pdf/2612.29181)
for the three rotation responses. Work at the matched fixed negative
energy. Write `ρ=λ²`, body momentum `L=ρm` and fast Cartesian
coordinates `z=√ρ Z`. Use the section at a **noncollinear** point.
The return near a full labelled circuit has the expansion

```
R_fast ∘ (Id + ρ X_K + O(ρ^(3/2))),
K = ½ mᵀ diag(d₁,d₂,d₃)m + ½ Iᵀ A I,
d₃ < d₁ < 0 < d₂,      det A ≠ 0.
```

Here `I` are the two actions of `Z`; angles are in radians. The
absence of `m I` terms is the two-symmetry calculation in that note.
Both facts matter: ellipticity at an isolated periodic orbit is
insufficient to justify the following parameter choice.

Fix inertial angular momentum `ρu e₃`, with **variable** `1<u<2`,
and quotient by axial rotations. The scaled reduced space is the fast
four-space times `|m|=u`. The orbital-plane reflection acts on it by
`(m₁,m₂,m₃,Z) ↦ (−m₁,−m₂,m₃,Z)`: the frame of two independent
positions transforms by reflection on the left and reversal of its
normal on the right, and angular momentum is axial. This symmetry
is exact through the finite changes. Indeed in the cotangent section
it is linear in `m,Z`, commutes with dilation and fast rotation, and
fixes the shape variables. Average each eliminating Hamiltonian with
its pullback by the reflection; the same homological equation holds.
Thus the planar pole `m=u e₃` is invariant and the odd derivative
is a separate two-by-two map. Its determinant is one since the
reduced symplectic form there splits, with the same nonzero area
factor on the odd plane at source and target.

On the sphere the quadratic part at this pole in `(m₁,m₂)` has
coefficients `a=d₁−d₃`, `b=d₂−d₃`. The Poisson bracket of the two
coordinates at the pole is `±u`. A constant diagonal change of units
therefore makes the linearized top a rotation generator of speed
`νu`, `ν²=ab>0` (choose the sign for the orientation). This change
does not depend on `I` or `u`. The one-return map on the pole and
its odd block are consequently

```
I' = I + O(ρ^(3/2)),    θ' = θ + α + ρ A I + O(ρ^(3/2)),
B = Rot(ρνu) + O(ρ^(3/2)).
```

Use a closed box strictly inside positive fast actions and an interior
spin interval. These estimates hold on a fixed complex neighbourhood
by the scaled expansion, Cauchy estimates and the regular sphere chart
`m₃=√(u²−m₁²−m₂²)`. The planar map is exact symplectic: it extends
on a fast ball in Cartesian coordinates, and the symmetric primitive
becomes the action primitive in polar coordinates.

Choose small fixed `t>0`, recurrent integers `N→∞` with
`Nα→0 mod 2π`, and put `ρ=t/N`. After removing whole turns the
`N`-return map `f_u` and its odd derivative `B_u` tend to

```
f⁰(θ,I)=(θ+t A I,I),              B⁰_u=Rot(tνu).               (1)
```

Indeed at step `k≤N` action and angle errors are respectively
`O(kρ^(3/2))` and `O(kρ^(3/2)(1+kρ))`. The integrable imaginary
drift is at most `t‖A‖ |Im I|`, so smaller fixed domains suffice.
The normal factors have norm `≤1+Cρ` even at complex spin. Telescoping
their product costs `O(Nρ^(3/2) exp(Ct))`. These are analytic
estimates in `u` as well; derivatives converge on smaller domains.
All intermediate physical flights stay near the reference modulo
rotation by the section construction and ordinary dependence.

The limiting frequency map `(I,u) ↦ (tAI,tνu)` has determinant
`t³ν det A ≠ 0`. In particular we can prescribe the normal angle
while solving for the physical spin. Taking a third *polar action*
to zero in a full-dimensional twist theorem would lose its chart.
Below we choose **one finite** `N` after fixing all smallness
requirements. This is not a period of any target motion.

## 2. The planar embedding with a free spin parameter

Here are details of the map argument to specify the parameter
regularity needed for a volume conclusion. Compare
[Figueras–Haro–Luque Thm 2.5 and Lemmas 2.8–10](https://arxiv.org/pdf/1601.00084)
for the Lagrangian step and [Caracciolo–Figueras–Haro §§2–3](https://arxiv.org/pdf/2405.06432)
for fixing elliptic frequencies with parameters in a flow algorithm.
Reflection lets us solve two problems in succession.

Choose a closed rectangular box with interior in the image in (1),
with preimage strictly inside our action and spin domains. Retain
targets `(ω,β)` in that box satisfying, for `k∈ℤ²`,

```
|1−exp(i(k·ω+nβ))| ≥ γ (1+|k|)^(−τ₀),
n=0,2,−2,       (k,n)≠(0,0),             τ₀>2.                 (2)
```

These closed conditions have positive three-volume for small fixed
`γ>0`. Slice each excluded set along a largest coefficient: over
the bounded interval there are `O(1+|(k,n)|)` resonant multiples
of `2π`, each costing at most a constant times the tolerance divided
by that coefficient. Sum over `k,n`. In particular the constant
off-diagonal modes are tested. No normal *translation* equation
is needed since the pole is already invariant.

Use the sup norm on a complex phase strip plus the Lipschitz seminorm
in the real targets on this closed set. Use a common complex `u`
neighbourhood until the end of the planar solve. Write `+` for
translation by `ω`. In this norm the following operations cost at
most `Cδ^(−q)` on losing strip width `δ∈(0,1)` for fixed exponents:

1. A phase derivative or a variable shift by `ω` (Cauchy for the
   extra difference of shifts). Products are bounded by products
   of norms. Inversion with a uniform inverse bound uses the
   difference-of-inverses identity.
2. Fourier division by any allowed divisor in (2). Its reciprocal
   has size `≤γ⁻¹(1+|k|)^τ₀` and Lipschitz constant at most
   `Cγ⁻²(1+|k|)^(2τ₀+1)`. The input coefficient and its differences
   gain the strip exponential by contour shift. Summing on the
   smaller strip costs at most `Cγ⁻² δ^(−2τ₀−3)` with `|k|=|k|₁`.

Solve `f_u(K)+(0,σ)=K₊` for a lift `K=(q,p)` near
`K⁰=(θ,(tA)⁻¹ω)` and a constant action translation `σ`, initially
zero. Keep periodic corrections to the lift. For residual `E`
(left minus right) of norm `ε`, put

```
D = DK,   P = [D, (0; (Dq)⁻ᵀ)],   J = [0,Id;−Id,0].
```

Then `PᵀJP=[S,Id;−Id,0]`, `S=DᵀJD` of zero mean by exactness
of the form. From `Df_u(K)D=D₊+DE` and symplecticity,
`S−S₊=O(δ^(−q) ε)` and hence `S=O(δ^(−q') ε)` by (2).
In what follows `q` in a loss exponent may increase finitely many
times. In `P₊⁻¹ Df_u(K) P` the first columns are `(Id;0)` up to
this order. Pairing them with the last columns gives the lower
right block `Id` up to the same order. Call the exact upper right
block `T`; its mean stays close to `tA`, invertible.

For `η=−P₊⁻¹ E` solve for corrections `P(ξ,ζ)` and `Δσ`:

```
ζ−ζ₊ + (Dq₊)ᵀ Δσ = η₂,        ξ−ξ₊ + Tζ = η₁.
```

Take `Δσ=mean η₂` since `mean Dq₊=Id`. Solve for zero-mean
part of `ζ`, use its free constant and `mean T` to annul the
remaining mean in the second equation, then solve for zero-mean
`ξ`. The correction and its first derivative cost `Cδ^(−q)ε`;
the unused frame error times the correction and the Taylor
remainder cost `Cδ^(−q)ε²`. These estimates use the same Lipschitz
norm: for the Taylor remainder integrate the second derivative
against two corrections, using a bounded third derivative on
fixed interior domains. Shifted frame norms without loss can
also be kept bounded by retaining two phase derivatives of the
corrections, at the cost of increasing `q`.

For both iterations in this note allocate a total step loss
`δ_i=δ₀ 2^(−i)` split into a fixed number of sublosses, with
`2δ₀` smaller than the available width. With constants enlarged
the estimates are `ε_{i+1}≤D₀ 2^(qi) ε_i²` and correction at
most `D₀ 2^(qi) ε_i`. Thus `b_i=D₀ 2^(q(i+1)) ε_i` satisfies
`b_{i+1}≤b_i²`. Sufficient initial smallness keeps all corrections
summable and as small as required for the domain and inverse margins.
This also proves convergence in target Lipschitz norm on a narrower
strip. The initial errors tend to zero in that norm by (1) and
Cauchy. All operations are holomorphic in `u` and real on real
data. In the limit `σ=0`: pulling back the action primitive by the
two sides and taking periods gives `2πσ=0` by exactness of `f_u`,
degree one of the angles, and translation invariance of periods
of the closed pullback (the limiting `S` is zero).

We now have an exact planar `K_{ω,u}` for every `u` in the family,
arbitrarily close to `K⁰` with the stated norms. The odd cocycle
`B(θ,u)=B_u(K_{ω,u}(θ))` is in `SL(2)` and arbitrarily close to
`Rot(tνu)` also with `u` derivatives on smaller fixed domains.

## 3. Cancelling the mean rotation error

Seek a real `u` near `β/(tν)` and a matrix function `P` near the
identity with determinant one such that

```
P₊⁻¹ B(θ,u) P = R,         R=Rot β.                           (3)
```

Here `P` is a new two-dimensional frame. Start at the model
solution. Put `E=log(R⁻¹ P₊⁻¹ B P)` using the series near identity,
and `G=P⁻¹ B⁻¹ (∂_u B) P`. Both have trace zero; the derivative
includes motion of the planar embedding. Under `P ↦ P exp X`,
`u ↦ u+Δu` the equation to cancel terms of first order is

```
X − R⁻¹ X₊ R + G Δu = −E.                                   (4)
```

Indeed the new product inside the log is
`exp(−R⁻¹X₊R) exp(E) (Id+GΔu+O(Δu²)) exp X`. In a fixed complex
eigenbasis of rotations let `R=diag(l,m)`, `l=e^(iβ)`, `m=l⁻¹`.
The first diagonal entry of `mean G` stays near `i tν ≠ 0`.
Divide the first diagonal entry of `−mean E` by it to get `Δu`.
This quotient is real: the diagonal entries are conjugates with
zero sum. Set the free diagonal mean of `X` to zero. For each
mode `d=e^(i k·ω)` divide the first diagonal, upper right and
lower left entries of `−E−GΔu` respectively by

```
1−d  (k≠0),                 1−d m²,                1−d l².
```

The other diagonal is the negative of the first. In particular
the off-diagonal mean uses the corrected right side too.
Conjugation back gives a real solution on the real torus by
uniqueness in this gauge and reality of (4).

By §2 the correction costs `Cδ^(−q)‖E‖` in the same Lipschitz
norm. The mean derivative has fixed slack because `P` stays near
identity and `B` is close with derivatives. On a smaller strip the
product expansion and log leave at most `Cδ^(−q)‖E‖²`: all linear
terms cancel, and the holomorphic `u` margin controls the remainder
and its differences. Keep one phase derivative of `P` bounded for
variable shifts. Thus the same schedule proves (3), with the
correction to `β/(tν)` small also in Lipschitz norm. The initial
log residual tends to zero in that norm by §2. The fixed smallness
requirements in both steps are therefore compatible with (1).

The map from `(ω,β,θ)` to `(u,K_{ω,u}(θ))` differs from the
invertible affine model by an arbitrarily small Lipschitz perturbation
in local angle boxes. For the composition use Cauchy in `u` on
`K−K⁰`, since `K⁰` is independent of `u`. It is bi-Lipschitz on
the retained compact set times a small closed angle box, hence gives
positive five-volume at fixed energy including spin. Undoing the
fixed scaling and section charts preserves this. Restore a small
elapsed-time interval and a planar rotation interval. Finally vary
the Newtonian length scale `s` near one, multiplying velocities by
`s^(−1/2)` and times by `s^(3/2)`. The energy becomes `h₀/s`,
with nonzero derivative. The resulting local flow box is nonsingular
by transversality, free rotation and independent spin level. This
gives positive eight-volume; restrict patches as needed. No claim
is made for every spin in an interval or every nearby planar torus.

## 4. Physical time and all four vertical directions

Use [R16-eight §3](R16-eight.md#3-one-physical-torus-including-rotation)
with `ω` converted to turns. The `N`-return roof `r` and axial
increment have real periodic analytic lifts (sum the local flight
times and angle lifts). By (2) their zero-mean parts are translation
differences. In particular `r=τ+h₊−h`, `τ>0`. The suspended
four phases translate uniformly in time and under axial rotations;
the joint action is dense, with at most finite translation fibres by
immersion. Hence even a relative period would force a nonzero integer
multiple of `ω` to vanish modulo `2π`, impossible. The tori are
Lagrangian in the planar eight-space by exactness and joint density.
Shape still changes by the transverse alignment and noncollinear
arcs of the reference. Only the section chart needs noncollinearity.

For an inertial vertical vector `x`, use the tilt columns `F` and
momentum rows `W` of [R20d-cycle §1](R20d-cycle.md#1-slide-the-return-with-the-starting-point).
With `j>0`, put

```
L=(WF)⁻¹,                y=x−F L W x.
```

`W y=0` and this projection commutes with the vertical transition
since `UF=F₊`, `W₊U=W` and `WF` is constant. At a section hit
`ker W` is exactly the odd plane of the reduced derivative:

* Vertical variations have zero energy and axial-spin derivative;
  their two horizontal momentum derivatives are `W`. The transverse
  section condition is even under reflection, so its time correction
  vanishes on these variations.
* The removed axial direction is even, so no nonzero odd vector
  projects to zero. Both spaces have dimension two. Reflection
  equivariance identifies the image with the tangent plane of the
  momentum sphere at pole 3. Axial rotation of the representative
  acts trivially on vertical entries.

Write `C_θ` for this identification followed by `P(θ)⁻¹`. By (3)
it sends the odd return to `Rot β`. For a flight time `s` from
that section and vertical transport `U_s` define on `ker W_s`

```
C(θ,s) = Rot(β(s+h(θ))/τ) C_θ U_s⁻¹.
```

The two expressions at `(θ,s)` and `(θ+ω,s−r)` agree since
`β(s−r+h₊)/τ+β=β(s+h)/τ`. This gives an analytic frame on
the suspended cover. Only bounded flight segments enter its
construction (use overlapping flow charts). Along time `T` the
readout turns by `βT/τ`. Thus

```
Q_z(x) = |W_z x|² + |C_z (x−F_z L W_z x)|²
```

is positive and exactly invariant. If the cover has finite fibres,
average the forms over the translation group of the fibres: translation
commutes with the flow, so the form descends without loss of positivity
or invariance. This gives the vertical condition of [R20d §2](R20d.md#2-the-spatial-statement)
after constant rescaling. The formula uses inverse spin; this argument
has no uniform limit as the selected band approaches zero.

The bounded **complex** estimate does not follow from real positivity
alone. On the cover the combined four-row readout `(W,C(Id−FLW))`
has an analytic inverse on a narrower strip by compactness. Transport
is conjugate there to `diag(Id,Rot(βT/τ))` by analytic continuation
of the infinitesimal identity along real phase translations. This
matrix has norm one for every real `T` in either direction. The
planar block has a transported Lagrangian frame of phase tangents;
the symplectic dual gives only an integral of a bounded shear, as in
[R16-eight](R16-eight.md). Reflection makes the full derivative
block diagonal. This proves the asserted complex estimates.

In fact the **whole** normal quotient of R20d with just the graph
and center rows has an invariant form here. Pair a planar variation
symplectically with the four transported phase tangents. This is
unchanged by adding a tangent, and its kernel is exactly the tangent
space by the Lagrangian property. The sum of its squared components
and the vertical form descends through the graph identification;
the phase columns agree under the finite translations. Real
positivity and fixed analytic chart margins follow by compactness.
State width also follows by composing the local inverse phase chart,
a real translation and the embedding on a fixed strip, then using
Taylor truncation on smaller boxes. This does not put a rational
launch on the torus or make its static neighbourhoods computable.

## 5. Cost and limits

Uniformize as in [R16-eight §4](R16-eight.md#4-eight-volume-with-uniform-constants).
In its countable compact classes retain a positive lower spin bound
and the four-row readout on the cover, with fixed integer bounds on
it and its inverse on a strip, and bounded real rotation speed.
Require its infinitesimal transport equation there. These data pass
to normal-family limits on smaller strips, including the inverse
identity. The same closed phase, chord, divisor, shape and clearance
tests give a compact class of positive planar volume with common
analytic charts. Alternatively all constructions above use a fixed
iterate on compact target sets; the countable refinement avoids
assuming a common fibre group in advance.

Apply [R16c §§2–5](R16c.md#2-common-bounds-without-a-measurable-choice-of-tori)
to the centered **spatial** 21-coordinate lift. The real and
complex linear bound just proved gives its transport hypothesis:
choose the physical sign before damping the nine graph and centering
rows. Their decay and convolution with the physical bound still cost
`O(1+|T|)`. The local phase inverse now uses four independent
coordinates instead of five. Chart dimension, probe dimension and
the number of rows remain fixed. In particular the complex tube
radius is of order `H⁻³`; an initial displacement costs at most
`O(H)` times its size before restart, for dyadic `H≥max(1,|T|)`
chosen least possible. Thus for some fixed `ε>0` the same learner
and independent stopping test work for exact rational relative
launches `y` with

```
H⁴ dist∞(y,S) < ε
```

where `S` is this compact planar set in the spatial launch space.
The lift is uniformly Lipschitz there; rational bit lengths replace
the grid length in launch arithmetic. By the cited paired-block
argument the cost to joint error `2⁻ᵖ` in the eighteen centered
entries is polynomial in `1+bits(y)+bits(T)+p`. The fixed successful
budgets are dovetailed. No recognition of the Cantor set or effective
construction of its analytic charts is used. For example one can
round the planar coordinates to mesh `2⁻ᴮ` and add a single vertical
relative velocity of that size for dates through `2^⌊B/5⌋`. In a
noncollinear launch patch these probes cannot be planar. This is a
shrinking spatial neighbourhood, not positive twelve-volume at
infinite time or nonlinear stability of each torus.

**Checks.** [Lean](../ThreeBody/TidalTorus.lean) and its
[independent contract](../scripts/contracts/TidalTilt.lean) verify
the rank test, the two Fourier solves including the mean derivative,
the reciprocal loss, the clock identity and the positive invariant
lift from the momentum kernel. The matching inputs are external;
the return expansion, analytic convergence and volume, physical
identification and algorithmic implication are paper arguments.

**Open.** Can one certify a comparably short normal metric from
launch on carriers for which (2) is not available? A near-resonant
mode in (4) cannot simply be discarded. Even here, the analytic
frame is an existence witness, not a supplied local tidal formula.

**Follow-up.** [R20d-resonance](R20d-resonance.md) retains the
base divisors alone. The spatial probe bound still applies outside
uniform hyperbolicity, with at most linear vertical growth.
