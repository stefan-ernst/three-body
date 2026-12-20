# R16-tilt · A spatial KAM region near the equal-mass eight

Version 1 · 20 December 2026 · TB-171 · [Prior work](../PRIOR_WORK.md#tb-171--the-spatial-pair-near-the-eight)
· [Interval check](../scripts/eight_match.py) · [Lean](../ThreeBody/EightTilt.lean)
· [Independent contract](../scripts/contracts/EightSuspension.lean)

**Question.** Can the planar volume in [R16-eight](R16-eight.md)
become positive spatial volume without separating the bodies into
two distance scales? Rotating a planar open set supplies only ten
of the required twelve dimensions.

**Conditional paper result.** The [Python match](../scripts/eight_match.py)
uses Maissouradze's contraction and the Kapela–Simó archive. It does
not establish the response or twist data. The weighted normalization,
symmetry argument, KAM, spatial volume and cost transfer are on paper.
The relevant coefficients are the *reciprocals* of the three angular
momentum responses. At small spin the missing mode is an Euler top.
Two symmetries rule out its leading coupling with the planar actions.
Both extreme **reciprocal** axes give nonzero twist. Use the in-plane
extreme to keep the motions genuinely spatial.

## 1. Statement

Set `G=1`, all masses one. Use the twelve relative positions and
velocities of bodies 1 and 2 with respect to 3; subtract one third
of the sum of the two differences to center each triple. Fix any open
neighborhood of the full labelled figure-eight cycle and its spatial
rotations at the normalization below. One can prescribe any fixed
Newtonian rescaling of this reference. There are an integer translate
`D` of the half-open unit cube, a compact `S⊂D` of positive
**twelve-dimensional** volume, constants `η,d,M>0`, one algorithm
and a polynomial `Q` such that:

* Every launch in `S` has global ordinary, nonperiodic motion not
  contained in a plane. Given any dyadic sup-error oracle for this
  launch, signed rational physical date `T` and integer `p≥0`, joint
  Euclidean error `≤2⁻ᵖ` in all eighteen centered entries costs at
  most `Q(1+bits(T)+p)` bit operations including oracle traffic.
* At each sufficiently large `B` at least `η 2^(12B)` distinct exact
  dyadic launches in `D ∩ (2⁻ᴮℤ)^12` work for all `|T|≤2^⌊B/5⌋`
  and all `p`. The cost bound is `Q(1+B+bits(T)+p)`.
* Throughout the indicated real intervals all states stay in the
  neighborhood, have norm at most `M` and pair distances at least
  `d`. The grid conclusion only needs finite-time existence.

These are promise bounds. No period, spin, neighboring orbit, KAM
data, membership test or section map is an input. The fixed
calculations below establish the supply of launches, not a table
used by the predictor.

## 2. Matching the two finite inputs

Use [Maissouradze (M), Thms 2, 5, 7 and §12.4](https://arxiv.org/pdf/2612.29181)
and [Kapela–Simó (KS), §§3, 5.2](https://arxiv.org/pdf/1105.3235)
with their [CAPD archive](https://ww2.ii.uj.edu.pl/~kapela/papers/KAM/KAMstability.tar.gz).
The archive `data/eight.txt` uses `h₀=−1.292970857122000`, slightly
different from the preprint. The two proofs start with different
sections, and coincidence to six decimal places would be insufficient.

### Orbit and orientation

In M (3)–(4) write the initial data as `(p,−p,0; w,w,−2w)`,
`T₀=12s`, `w=(u,v)`. Its energy is `E=3|w|²−5/(2|p|)`.
Use length scale `l=E/h₀>0`, time scale `l^(3/2)` and velocity scale
`l^(−1/2)`. Rotate `p` to the positive horizontal axis, interchange
labels 2 and 3 and reverse time. Put

```
r=l|p|,       U=(p·w)/(|p|√l),       V=(p×w)₃/(|p|√l)>0.
```

The outer bodies now have velocity `−(U,V)` and the middle one
`2(U,V)`. This is the positive KS crossing. Their `q₁,q₂` are
the length of 31 and the longitudinal component of 32; at alignment
`p₁,p₂` are the two absolute longitudinal momenta. By M (5) and
the absence of intermediate syzygies the successive positive
crossings are one third-period apart. In the instantaneous 31 frame
the three shots `(q₁,q₂,p₁,p₂)` are

```
(2r, r, −U, 2U),    (r, −r, U, U),    (r, 2r, −2U, U).
```

Indeed the reversed third-period permutation before relabelling
is `G`, and the 31 direction flips for the last two shots. The
third positive return is a **full** labelled period. One may use
the forward orientation in M throughout the spatial proof: reversal
conjugates to the inverse map by an antisymplectic change, preserving
nonresonance and twist rank. It also negates both spin and angle.
Equivalently M's time-reversed orbit is a rotated, relabelled eight
by (5). Label changes and rotations are isometries of the centered
problem. Transport the conclusion back to the original labels.

### A bounded identity check

Run `python3 scripts/eight_match.py`. This is a small interval
proof using the published contraction, not a numerical integration
test of stability. M §7.1, Cartesian rows, gives on `B` the
sup-norm contraction `b ↦ b−WΦ(b)` with constant `<7·10⁻⁶`;
the order and signs are those of
[`response.cpp`](https://arxiv.org/src/2612.29181v1/anc/response/response.cpp).
Starting at its decimal center, take three rounded midpoint updates
and enclose `WΦ` once more. Only the **last** residual matters;
all points are checked inside `B`. It is `<10⁻²⁹` in sup norm,
so the true root differs by `<10⁻²⁸` from that last point.

All interval endpoints are integers in units `10⁻⁸⁰`. Products,
positive reciprocals and integer square roots round outwards. On
each of 64 cells in `[0,s]` put the current positions and velocities
in component boxes enlarged by `1/32` and `1/4`, respectively.
Check that the initial state plus `[0,1]` times the scaled field
on this box lies strictly inside, with positive squared distances.
This proves enclosure by first exit. In step fractions form jets
by convolution; for `R=d·d`, `g=R^(−3/2)` the identity
`2Rg'=−3R'g` gives

```
gₙ = − Σ_{k=1}^n (2n+k) Rₖ g_{n−k} / (2n R₀).
```

Coefficients through 31 use the left endpoint, order 32 uses the
entire tube for Taylor's remainder. The reported twelve entries are
within `10⁻²⁵` of the above triples evaluated at
`r=0.9954918848649716279625529523`,
`U=0.3479019649795153371327436572`. Each such interval lies
strictly inside the corresponding `X` in `result/eight.txt`
(even the narrowest half-width exceeds `10⁻²⁴`). `Proof.h` uses
`ParallelMap.computeCn` on those boxes, with `MinusPlus` in
`BasicEightMap.h`. Thus the parallel derivative calculation applies
to this particular orbit. No spatial twist is taken from KS.

### Data used

1. The four-dimensional reduced zero-spin section has two simple
   elliptic pairs `exp(±iα₁), exp(±iα₂)` with no nontrivial integer
   resonance of length through four, and nonsingular first twist
   `A` in real canonical actions. This is KS §5.2, not the plot
   or the two isolated nonzero levels of §5.3. As in
   [R16-eight §2](R16-eight.md#2-a-positive-four-volume-on-each-of-an-open-set-of-levels),
   use **rank** only: the missing common factor of `i` in a
   logarithm convention and nonzero eigenvector scalings do not
   change it. The real determinant part in `result/eight.tex`
   is in `[−15.413,−15.332]`. The canonical twist is symmetric.
2. M's `e₁` is along `q₁(s)`, `e₂` its positive in-plane quarter
   turn and `e₃` normal. These are the reflection axes of
   [Chenciner–Féjoz–Montgomery §§4.3–4](https://www.ceremade.dauphine.fr/~fejoz/Articles/rotatingEights.pdf),
   identified by the plane reflection and the sixth-period
   reflection, not by the initial syzygy. M's `(X,Z,−Y)` convention
   in §12 gives the same ordered axes. For angular momentum per
   **radian over one period**, M §12.4 gives even with the wider
   enclosures

   ```
   −.225 < χ₁ < −.223,    .603 < χ₂ < .605,    −.062 < χ₃ < −.061.
   ```

   Under the stated similarity multiply `χ` by `√l`; neither angular
   speed nor single-body action curvature is used. Write
   `dᵢ=1/(√l χᵢ)`. Thus `d₃<d₁<0<d₂`.

## 3. Fixed energy and the unreduced return

Take a noncollinear point shortly after a syzygy with changing shape
(the oriented area crosses zero transversely). In a neighborhood of
its whole rotation orbit, oriented frames of the two independent
relative positions give configuration coordinates `SO(3) × shape`
by Gram–Schmidt. Choose their constant reference axes to agree with
M. The cotangent lift gives the primitive
`L·(g⁻¹dg) + p·dq`, with body spin `L` and inertial spin `gL`.
Use `Ω=−d(primitive)` and `ι_X Ω=dH`. Fix one changing shape
coordinate and solve the energy equation for its momentum. On
this section the remaining form is the product on
`T*SO(3) × ℝ⁴`, the last variables denoted `z`, centered at the
orbit. This avoids using a configuration frame at collinearity.
Only the endpoints require that chart.

The analytic return near a full period is symplectic on this
section since the variable time correction pairs with `dH=0`.
It commutes with left rotations and preserves their momentum:

```
P(g,L,z) = (g h(L,z), h(L,z)⁻¹ L, f(L,z)),    h(0,0)=1, f(0,0)=0.
```

At `L=0` the shape quotient is exactly the local planar zero-spin
problem: the in-plane angular momentum rows force the two independent
vertical momenta to vanish. Fixing the oriented plane by rotations
leaves just the planar angle quotient locally. Transport between
transverse sections is symplectic after reduction. Thus `f_z(0,0)`
has the KS data. Choose linear symplectic fast coordinates so this
derivative is the two-plane rotation `R`.

**Which response survives fixing energy?** In M §12.4 let `M₀`
be the full-period derivative, `G₁,G₂,G₃` the infinitesimal rotations,
`G₄` the time field. There are vectors

```
(M₀−1)Wᵢ = Gᵢ,    Ω(Gₖ,Wᵢ) = diag(√l χ₁,√l χ₂,√l χ₃,2h₀/(3T))ₖᵢ
```

at the rescaled period `T`. The mixed entries vanish exactly by
the zero-spin scaling family and symmetry of the response pairing;
the [ancillary program](https://arxiv.org/src/2612.29181v1/anc/response/returnmap.py)
checks the minor and numerical enclosures, not these exact zeros.
Transport the vectors along the orbit. Each rotational `Wᵢ`
already has `dH=0`; add a multiple of the time field to put it in
the section. Its increment is still `Gᵢ`, already tangent there.
At spin zero `d(gL)=g dL`. Thus the derivative in unit body spin
direction `i`, **with the fast displacement solved out**, produces
rotation `dᵢ eᵢ`. This solution is unique modulo rotations since
`R−1` is invertible. No fixed-time to fixed-energy correction to
the diagonal survives.

## 4. The weighted return and the two symmetries

Set `L=λ² m, z=λ Z`. Pullback multiplies the whole section form
by `λ²`. The scaled return is analytic through `λ=0` by the
displayed form of `P`, with limit `R` acting only on `Z`.
The following finite conjugacy is made **before** fixing `|m|`:

```
Pλ = R ∘ (Id + λ² X_K + O(λ³)),
K = ½ mᵀ D m + Σᵣ Iᵣ bᵣ·m + ½ Iᵀ A I,         D=diag(d₁,d₂,d₃).
```

Here `I` are the two standard oscillator actions. The expansion
is in analytic charts with uniform errors on smaller fixed complex
domains for bounded `m,Z`. Here and below the first-order notation
for a map into a manifold means its displacement in a local chart.

To see this, after factoring off `R`, the first nonidentity
coefficient of order `λᵏ` is symplectic by comparison of forms.
Its contracted one-form is closed, left invariant and homogeneous
of weight `k+2` under `(m,Z)↦(a²m,aZ)` by the dilation identity.
Contract with the dilation field and divide by `k+2` to obtain
an invariant Hamiltonian. It is independent of `g` and polynomial
of that weight. Conjugation by the time `λᵏ` flow of another such
Hamiltonian changes the coefficient by a rotation difference.
These are actual analytic changes on smaller domains; equivalently
they are dilations of the unscaled homogeneous Hamiltonian flows.
They preserve inertial spin and fix the reference group orbit.

For `k=1` the terms `Z³,mZ` have no resonances. Remove all.
For `k=2` retain only the rotation invariants of `Z⁴,mZ²,m²`;
the KS divisors through four give precisely the displayed list.
This also shows why using the quadratic spin term **before**
eliminating `mZ` would be unsafe. The restriction to `m=0`
gives the usual planar normal form. In unscaled variables the
conjugated derivative now has no spin-to-fast or fast-to-rotation
block: these would have appeared at order `λ`. Its rotation
increment on a pure spin variation is the Hessian of the `m²`
term. The solved-out response of §3 is unchanged by these conjugacies
(they fix rotations and preserve `dJ` there). This identifies `D`.

**Vanishing mixed coefficients.** Two symplectic section germs
commute with `P`. Use reflection in the orbit plane, and the
time shift `2s` in M units followed by `R_ref G⁻¹` of M (5),
where `R_ref=1−2e₁e₁ᵀ`. For the latter, correct elapsed time
locally to hit the same section. Both operations fix the marked
point. Commutation follows because either order gives the same
orthogonal/permutation operation and flow to the unique nearby
section hit at the combined time. The time correction is symplectic
on fixed energy as before; neither operation reverses time.

An orthogonal matrix `U` acts on angular momenta by `C=det(U)U`
and intertwines left rotations by conjugation by `C`. Hence the
scaled germs have limits `(g,m,Z)↦(CgC⁻¹,Cm,BZ)` with `B`
symplectic commuting with `R`. This remains true after the near
identity scaled changes. Simple distinct elliptic pairs imply `B`
is a rotation on each plane (a commuting real matrix there is
complex scalar and has determinant one). So both fast actions are
fixed.

For clarity, a nonlinear symmetry cannot silently change the
resonant coefficient. Write the scaled symmetry as its limit
times `Id+λV₁+λ²V₂+…`. In the commutation equation with `Pλ`
the order-one term commutes with `R`; at order two the discrepancy
between `X_K` and its transform by the limit is a difference
`V₂−R⁻¹_*V₂` up to sign. Use product charts with `R` linear,
so no second derivative of `R` enters. Averaging over the compact
closure of the powers of `R` annihilates the difference and preserves
the discrepancy. Thus the limiting symmetry preserves `K`
(the additive constant vanishes at the origin). The two `C` are
`diag(−,−,+)` and `diag(+,−,−)`. Their fixed spaces intersect
in zero. Consequently **both `bᵣ=0`**.

## 5. Tilt twist without small tilt divisors

Fix inertial momentum of length `j=λ²>0` and divide by its axial
circle. In the scaled variables the quotient is a unit sphere
`|m|=1` times the fast planes. Indeed the fibre of `g m=n` for
fixed unit `n` is that circle; restriction of the cotangent form
gives the unit sphere area form up to orientation (pair rotation
vectors using the scalar triple product). Thus the slow field is
the Euler top with Hamiltonian `½Σ dᵢ mᵢ²`. At pole `i`, call the
other two entries minus `dᵢ` respectively `a,b`. The transverse
determinant is `ab`. Axis 1 is hyperbolic, axes 2 and 3 elliptic.
These signs also describe the nearby reduced fixed points: solve
the fast fixed point first by `R−1`, then divide the remaining
displacement by `j` and use the invertible top linearization.
The slow multipliers are `1+j eig(DX_top)+o(j)` by eliminating
the separated fast block. For `ab>0` the simple conjugate pair
is reciprocal by symplecticity. No nonlinear stability inference
is made from this linear test.

At an elliptic pole take plane coordinates `x,y`, `r²=x²+y²`,
with transverse components `(x,y)√(1−r²/4)` and polar component
`1−r²/2`, choosing signs to give canonical area (in polar form
the area is `d(r²/2) dθ`). Subtract the constant. The exact top is

```
½ (a x²+b y²)(1−r²/4).
```

Let `ν=sign(a)√(ab)`, `u=b/ν`, `v=a/ν`, so `uv=1` and both
are positive. Put `x=√u X, y=√v Y`, `J=(X²+Y²)/2`. The quadratic
part is `ν J`; the quartic minus `−(a+b)J²/4` is the derivative
of `(b−a)(X²+Y²)XY/16` along `X'=Y,Y'=−X`. Thus in the exact
one-degree action the Hamiltonian is

```
k(J) = const + ν J − (a+b)J²/4 + O(J³).
```

Indeed the derivative term can be removed by a quartic canonical
flow dividing only by the fixed `ν`. Equivalently solve for the
radial action on each energy oval and average it over the angle:
the enclosed area divided by `2π` has inverse with this same
quadratic coefficient. The analytic implicit solve is uniform in
angle near zero since `ν≠0`. On a small fixed annulus the primitive
of the radial action in the old angle generates the analytic
action-angle chart; its increment is `2πJ` and the new angle has
positive derivative close to one.

The Schur complement against `A` is `k''(0)=−(a+b)/2≠0`.
Fix a small compact action box strictly inside the three positive
actions with `k''` bounded away from zero. Use **pole 2** and keep
its sphere disk away from the two orbital normals. All these
domains have fixed complex margins after scaling.

### From the weighted expansion to an actual map test

In these variables write `F(I,J)=½Iᵀ A I+k(J)`. One return
changes the actions by `O(j^(3/2))` and adds to the angles
`(α,0)+j∇F+O(j^(3/2))`. The top angle commutes with the fast
rotation. No homological equation with a divisor of order `j`
has been solved.

Choose small fixed `t>0`, unbounded integers `N` with `Nα→0`
modulo turns, and `j=t/N`. The `N`-fold return converges, after
whole angle translations, to the exact twist
`(P,Q)↦(P,Q+t∇F(P))`. To check complex domains, the action error
through step `m≤N` is `O(m j^(3/2))`; inserting it into the
frequency gives angle error `O(m j^(3/2)(1+mj))`. The imaginary
drift of the model is at most `t sup‖F''‖ |Im P|`. Choose inner
margins and then `t` so these bounds exclude first exit. On the
real domain all intermediate full cycles stay near the eight modulo
rotation by the small physical `z,L` and compact ordinary dependence.

The reduced map is exact locally on a product of disks including
the pole and fast origins: it is symplectic there with image in
a larger contractible chart. Primitive differences are therefore
exact, and the annulus chart uses the same area actions, without
flux. This holds for the iterate by summing the one-step primitives.
As in [R16-eight §2](R16-eight.md#2-a-positive-four-volume-on-each-of-an-open-set-of-levels),
solve for old actions in terms of new actions and old angles.
The exact small differential after subtraction of the model has
a periodic primitive small on a smaller domain by bounded paths.
Divide by the **fixed** `t` to obtain (4.1) with `H₀=F` and
arbitrarily small perturbation in
[Ding–Shang, Thm 4.1](https://arxiv.org/pdf/1805.03425#page=6).
The Hessian is uniformly invertible on the box, giving index one
and a positive quantitative bound, and (4.2) by a complex derivative
bound. Fix exponent `>4`, `κ>1`, then small divisor constant `γ`
with positive measure in (4.5). Fix **one finite** `N` with strict
slack in (4.4). All data now persist on an open rectangle of
energy and positive spin magnitude about `(h₀,t/N)` by continuity
on finitely many compact charts. Use the same normalized sphere
and rescale the fast planes with the varying spin, so the reduced
form stays fixed. No uniformity down to zero spin is required.

We obtain positive six-dimensional section measure for every such
level, on analytic three-tori of the iterate with map Diophantine
vectors `ω` in turns. As in TB-150, the symplectic Whitney family
has nonsingular local extensions on the Cantor action set. The
angle-action product therefore has positive measure in the section.

## 6. Physical time, nonplanarity and cost

On the sphere disk choose a real analytic representative `g(m)`
with `g(m)m=n`, analytic also for `n` in a small direction patch.
The normalized changes in §4 were equivariant and preserve momentum,
so this choice works in the changed chart too. Restore the remaining
rotation about `n`. For one full return the axial increment has
a single real analytic lift: the return and representative change
are close to the identity on the disk. Sum these increments over
the finite iterate, using the same disk at intermediate hits.
This avoids assuming that a circle function on a KAM torus admits
a logarithm. The total physical flight time is analytic and positive.

Apply [R16-eight §3](R16-eight.md#3-one-physical-torus-including-rotation)
with three base angles. For roof and rotation increments of means
`τ,β` solve their two zero-mean difference equations over `ω`,
dividing by `exp(2πi k·ω)−1` on nonzero Fourier labels. The polynomial
loss leaves a narrower analytic strip. The resulting five angles
translate by `(ω,1,β)/τ` in physical time; axial rotation translates
the last one. Section rank, transverse time and free axial rotation
give immersion. Joint density gives finite translation fibres,
nonperiodicity and isotropy by the same exact-form argument. This
does not require an inertial five-frequency Diophantine assertion.
All phases have spin `jn`. At a section hit the physical body
momentum direction stays close to axis 2: the changes tend to identity
in scaled coordinates, with the reference axes fixed at the marked
noncollinear point. The direction is uniformly separated from the
normal line of the instantaneous triangle there. A motion in a fixed
plane would have spin normal to it. This proves genuine spatiality.

Use a small flow box in the variables

```
(energy, spin length) × (six section coordinates) ×
(elapsed time, axial angle, two spin directions).
```

Its Jacobian is nonsingular by section transversality, the energy
solve, polar coordinates at positive spin and the local rotation
trivialization. Shrink the original action domains, time and
rotation patches as needed. The same outer-measure slicing and
compact witness argument as [R16-eight §4](R16-eight.md#4-eight-volume-with-uniform-constants)
now gives positive twelve-volume. Retain the unit spin direction,
positive lower spin bound, five-dimensional chord bound modulo a
finite subgroup, joint equivariance, isotropy, three-dimensional
map divisors and closed margins on a noncollinear marked visit
where the spin is separated from the normal. Use a bounded time
to that visit in each class. These are closed under normal-family
limits on narrower strips; countably many budgets and integer cubes
suffice. This gives the compact class `S` in §1.

For clarity, the local estimates needed by the predictor are exactly
[R16c §§2–5](R16c.md#2-common-bounds-without-a-measurable-choice-of-tori):

* The five phase columns are isotropic. Their symplectic orthogonal
  contains the transported pair of transverse rotations, which pair
  to `j≠0` and are orthogonal to the phase columns because **all**
  spin components are constant on each torus. Thus in the remaining
  ten-plane the five columns are Lagrangian. The dual frame gives
  `O(1+|t|)` transport on a common strip. The only use of density
  here was replaced by joint time and rotation invariance above.
* Lift to **21** spatial variables and damp the nine graph and
  centering rows after choosing the physical sign. The full-rank
  graph derivative and the transverse decay give the same linear
  bound for independent probes. Countably refine the compact budgets
  as in R16c, or choose the damping and chart bounds uniformly by
  compactness. No spin constraint is imposed on the query.
* Consequently the paired-block construction applies for
  `H⁴‖y−x‖∞<ε` with the same polynomial bounds on the class.
  Use the next dyadic horizon `H≥max(1,|T|)`. In the exact grid
  mode `H≤2^⌊B/5⌋` and `‖y−x‖∞≤2⁻ᴮ`; every sufficiently fine cell
  meeting `S` qualifies at its lower corner. Volume counts at least
  `vol(S) 2^(12B)` such corners. The same uniform continuation bounds
  keep the states inside the chosen open neighborhood by initial
  slack.
* In oracle mode use [R16-eight §5](R16-eight.md#discovery-verification-and-real-input)
  with nine rows instead of seven. Train on the dyadic reply and
  enclose the entire uncertain initial lift in the Green test.
  With `n=log₂ H`, `E₁=2^(a(n+p+1))` bounding the kernel, horizon,
  quadratic remainder and lift width factor, use
  `r=2⁻ᵖ/(16 E₁⁴)` and `2p+12+10a(n+p+1)` requested bits.
  Initial, force and adjoint errors `≤r²` and diagonal error `≤1/2`
  suffice by the same first-exit inequality. Joint rounding uses
  the remaining half of the tolerance. Fixed dimension preserves
  polynomial feature counts, determinant-bounded splits and bit costs
  of the coefficient contractions. Dovetail the same finite integer
  budgets by bit work with unary precision requests and charged
  replies. One fixed successful index works on the class; all earlier
  failures and the single addressed readout are included. No search
  for an orbit on the section occurs in the predictor.

## 7. Proof boundary

The [Lean calculations](../ThreeBody/EightTilt.lean) check the pole
signs from the response order, the mixed-coefficient implication
given the two invariances, the polar identity, quartic derivative
and nonsingular block determinant. [EightSuspension](../ThreeBody/EightSuspension.lean)
now permits three return angles. The [contract](../scripts/contracts/EightSuspension.lean)
also checks the twelve-dimensional selection and grid bound **given**
the positive section slices, flow-box, compact cover and local estimates.
The Python identity check is separate from Lean. The published
response, planar twist and KAM theorem are external inputs; the
weighted normalization, symmetry argument, application of KAM,
physical transport and bit theorem are paper proofs. No uniform
neighborhood size or all-time rational launch theorem is asserted.
