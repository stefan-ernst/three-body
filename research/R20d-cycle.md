# R20d-cycle · A bounded return instead of an inverse-spin horizon

Version 1 · 20 December 2026 · TB-179 · [Register](../RESEARCH.md) ·
[Prior work](../PRIOR_WORK.md#tb-179--a-curvature-test-on-a-bounded-variation)

**Result (paper, with Lean reductions).** On the planar rotating
figure-eight branch of [Maissouradze, Theorem 7](https://arxiv.org/pdf/2612.29181),
in that paper's units, for all sufficiently small signed angular
momenta `j`, including zero, one bounded labelled return gives
[R20d §2](R20d.md#2-the-spatial-statement)'s vertical metric at
**every signed date**. In particular, fix a nonzero eligible `j`
*before* taking the date to infinity. The vertical linear response
in ordinary coordinates is then bounded independently of the date.

The previous [frame bound](R20d-frame.md) required `|j| max(1,|T|)`
small. Here the extra hypothesis is an exact bounded relative cycle
with a specified shear test. A single local probe now costs a bounded
time solve, not just evaluation of a rational expression. The cost
does not grow with the number of turns requested.

## 1. Slide the return with the starting point

Use centered, mass-normalized coordinates and the physical-time
vertical equation of [R20d-frame §2](R20d-frame.md#2-a-rotation-frame-in-phase-space).
Let `Ω((q,p),(y,w))=q·w−p·y` on the four vertical entries and
`J(q,p)=(−p,q)`. For clarity choose the columns `F` to be infinitesimal
rotations about the two **in-plane axes**. If the two horizontal
phase columns are `u,v`, this means `F=[v,−u]`, a constant proper
change of basis from the previous note. Retain

```
W=(JF)ᵀ,   Ω(Fa,x)=a·Wx,   K=WF=[ 0 j ; −j 0 ],
B=JF(FᵀF)⁻¹,     x=Fa+Bb,     a=Ax,     w=Wx=Ka+b.
```

Here `A` is the first block of `[F B]⁻¹`, well-defined on the
uniform frame margin `det(FᵀF)−j²>0`. At zero spin this follows
from compactness and the impossibility of an all-time rectilinear
ordinary orbit on a compact set. It persists on a small compact
branch. It does not require a noncollinear placement at every phase.

Suppose the base state returns after time `P>0` up to a rotation
by `β` around the normal, labels unchanged. Let `M_z` denote the
**inertial** vertical transition from the local state `z` over `P`.
Do not rotate the vertical perturbation: axial rotations act trivially
on these entries. The matrix of its equation depends only on the
labelled separations, hence is `P`-periodic. For any signed step
with base point `z₊` and vertical transition `U`, the two ways around
the time rectangle give

```
M_{z₊} U = U M_z,        W₊ U = W,        U F = F₊.
```

Periodicity is essential for the first identity. It would generally
be wrong to commute `U` with the same fixed matrix. Symplecticity
now gives the **exact conserved quadratic expression**

```
Q_z(x) = −Ω(x,M_z x) + 32 |W x|²,         Q_{z₊}(U x) = Q_z(x).
```

So far there is no positivity claim. The constant 32 is chosen for
the unscaled slope enclosures below.

## 2. Which sign, and which two directions?

At a fixed phase abbreviate `M=M_z`. An infinitesimal rotation about
a fixed inertial axis `a` at the turned configuration has the vertical
entries of the rotation about `Rot(−β)a` at the original configuration:
`a×(Rot(β)q)=Rot(β)((Rot(−β)a)×q)`. Thus

```
M F = F D,     D = Rot(−β) = c I + r K,    c=cos β,   r j = sin β.
```

The inverse is `c I−r K`. At `j=β=0` either identity holds for any
finite `r`; take the continuous limit on the branch. Reversing this
rotation sign reverses the shear comparison.

Write `s_z(b)=−Ω(Bb,M Bb)`. By symplecticity
`Ω(Fa,Mx)=(D⁻¹a)·Wx`. Expand the two cross terms and use `WB=I`
and `Kᵀ=−K`:

```
Q_z(Fa+Bb) = s_z(b) − r |b|² + (32+r)|w|².                 (1)
```

Consequently the following **bounded-cycle test** suffices:

```
−18 ≤ r ≤ −15,          s_z(b) ≥ −6 |b|²  for all b at every phase.
```

It implies `Q_z(x) ≥ 9|b|² + 14|w|²`. Only the proof uses `r`.
There is no small-spin division in `Q`. The sign test is sufficient,
not necessary; for instance changing units changes the constants.

## 3. Why the planar eight passes

Use the equal-mass orbit, axes, and fixed full period `P=12s` in
[Maissouradze §§12–12.4](https://arxiv.org/pdf/2612.29181), without
the energy rescaling of [R16-tilt](R16-tilt.md). Its Theorem 7 and
§12.2 supply an analytic branch with `b_frame=β e₃` that is planar,
`j=χ₃ β+O(β³)` and `χ₃≠0`. This is an external computer-assisted
input. Table 3 gives the following weaker bounds for momentum per
**radian per full period**:

```
χ₁ < −0.223,        χ₂ > 0.603,        −0.062 < χ₃ < −0.061.
```

Thus `−18 < 1/χ₃ < −15` and `1/χ₁,1/χ₂ > −6`. In particular
`r→1/χ₃` from both signs. A Morse index or an elliptic multiplier
alone would not establish (1) with uniform constants.

At spin zero let `Yᵢ` be the vertical projection of the full return
responses in §12.4 for the two horizontal axes. Projection commutes
with linearized transport by planar reflection. Their increments
are the two columns of `F`, and `W Yᵢ=χᵢ eᵢ` since the rotations
are vertical, with the mixed entries zero by the response identities.
These are `Ω(F_k,Yᵢ)` in precisely the sign convention above.
At zero spin `ker W=im F` by rank, and `M F=F`. Consequently
`B eᵢ−Yᵢ/χᵢ` belongs to `im F` and

```
(M−I)B = F diag(1/χ₁,1/χ₂),       s_z(b)=bᵀ diag(1/χ₁,1/χ₂)b.
```

This calculation holds at every phase: transport the two responses
by `U`, use the time rectangle, and allow the new `B` to differ
from the transported one by tilt columns. Rotating the entire state
conjugates the displayed diagonal in the horizontal axes and does
not change its lower bound. Compactness of the phase and orientation
circles, analytic dependence for the bounded cycle, and the strict
inequalities give the test uniformly for sufficiently small `|j|`.
The family keeps changing shape by continuity from the eight. No
numerical spin threshold or rational member is asserted.

## 4. Uniform date budget

For `H=max(1,|T|)` choose `R=64 C H`, with `C≥1` a fixed upper
bound as in [R20d-frame §3](R20d-frame.md#3-four-directions-with-a-quantified-spin-allowance)
so `‖A₊ U B‖≤C|h|` on each short step `h=T/N`. Use

```
G_z(x)=|A x|² + R² Q_z(x).
```

The shift in `a` equals `A₊ U B b`; its size is at most
`R |b|/(64N) ≤ R √Q_z(x)/(64N)`. Since `Q` is conserved, squaring
and using `2xy≤x²+y²` gives

```
G_{z₊}(U x) ≤ (1+1/(8N)) G_z(x).
```

Unlike the previous proof, this step uses no bound on `R|j|`.
The bounded frame and (1) give `|x|² ≤ C₁ G_z(x)`; the reverse
upper bound is `C₂ H² |x|²`. A fixed rescaling suffices. The
matrices extend analytically to a fixed neighbourhood because the
return lasts a fixed bounded time with uniform clearance, the
frame inverses have fixed margins and all squares continue
bilinearly. The log bound is `O(1+log H)`.

Iteration gives `‖U_T‖ ≤ C₃ H`. Independently, `|j||a|=|Ka|`
is at most `|w|+|b| ≤ C₄√Q`. Thus for `0<|j|` small,

```
‖U_T‖ ≤ C₅ min(1+|T|, 1/|j|).
```

This second bound uses conservation alone at the requested phase.
At `j=0` the unweighted charge vanishes on the tilts, and the
nonzero one-period shear actually gives linear growth on iterates.
One cannot infer a uniform-in-spin bounded physical response.

## 5. What computing the form costs

The formula uses a **bounded** return. It does not read a period's
worth of samples from the launch or take a return matrix as input.
For the fixed family, a coarse rational bracket for its full labelled
period is enough. Here is one way to refine it from the local state.
Along the horizontal base flow use `D_z(t)=F(t)F(t)ᵀ`, and solve

```
d/dt |D_z(t)−D_z(0)|²_F = 0
```

near `P` (Frobenius norm). At `P` the derivative of this scalar
test is `2|D_z′(P)|²_F>0`. Indeed `F` has full column rank;
`D′=0` implies `F′=F S` for a skew matrix `S`: project first
orthogonally off the columns of `F`, then apply its left inverse.
The physical field would be an infinitesimal rigid rotation of
the full state, hence by equivariance and uniqueness give a relative
equilibrium. This contradicts changing shape. Compactness gives
one fixed isolating interval with positive derivative margin.
No recognition of a relative orbit by a small residual is implied.

On this promised compact class, fixed rational margins and the
coarse bracket may be built into a local evaluator. Use a fixed
number of short analytic cells for the base and the four vertical
columns through the upper end of the bracket. The reciprocal lift
and the vertical equation are polynomial of fixed dimension.
Compact bounds give a fixed complex time radius and a fixed
contraction ratio for Taylor tails on smaller cells. Thus to `p`
bits use `O(p+1)` coefficients per cell with guard bits for the
fixed number of compositions. With rational cell centers in state
space, denominators through order `k` divide `k!` times a power
`O(k+1)` of a common input denominator (by the polynomial recurrence);
round between cells. Bisection takes `O(p+1)` evaluations: if a
sign is unresolved at the target tolerance, use the lower derivative
bound to terminate. Bounded derivatives transfer the time error to
`M`. To compensate `R²` use `p+O(1+log H)` bits. Total local bit
work is polynomial in probe length, date length and precision on
fixed margins. Real probes require corresponding oracle access.
The same computation is possible from the signed directional data
of [R20d-frame §1](R20d-frame.md#1-recovering-the-local-data) since
global inversion negates `W,A` and leaves the vertical equation fixed.

This is not a general algorithm for discovering the branch or its
static neighbourhoods. The exact cycle and bounds are proof
hypotheses, not consequences of observing an approximate return.
This removes a vertical obstruction on a changing-shape family;
an exactly planar prediction could already enforce planarity. It
does not supply the full planar certificate, nonlinear stability,
or a general spatial endpoint algorithm.

## 6. Checks and next question

[Lean](../ThreeBody/TidalCycle.lean) and the [independent contract](../scripts/contracts/TidalTilt.lean)
check the reciprocal margins, shear implication, rotating-frame
identity, exact conservation, coercivity on `b,w`, positivity and
the signed one-step gain from explicit linear hypotheses. The orbit
input is external. Its identification with these hypotheses, passage
to nearby spins, uniform analytic estimates and local bit cost are
paper arguments.

**Open.** Without a fixed labelled period the time rectangle instead
involves two different short transitions, one a return length later.
Can a static correction make their discrepancy small enough for the
same budget on genuinely nonperiodic carriers without paying for a
long approximate return?

**Follow-up.** [R20d-torus](R20d-torus.md) replaces the time
rectangle by a phase-dependent rotation frame on a positive-volume
set of nonperiodic planar launches. The frame is an analytic witness.
