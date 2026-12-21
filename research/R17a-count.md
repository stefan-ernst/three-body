# R17a-count · How many scalar dates?

Version 1 · 21 December 2026 · TB-204 · [Comparison](../PRIOR_WORK.md#tb-204--counting-fixed-scalar-dates)
· [Lean](../ThreeBody/LabelCount.lean) · [Contract](../scripts/contracts/LabelCount.lean)
· [Exact rank calculations](../scripts/label_rank.py)

**Question.** Can the eleven readings of [R17a-fixed §5](R17a-fixed.md)
attain [R17a-sharp](R17a-sharp.md) precision without the regular-chart
selection? Count point observations of the first relative position
component, with dates specified before receiving replies. The reader
gets the depth `B`, not a launch, tag, invariant or branch.

**Paper bounds: 12 to 23 in the worst case.**

* For **every** R17a-short family and **any** fixed `T₀>0`, there are
  **23 fixed rational dates** in `[0,T₀]` and `c>0` giving exact `j`
  from readings with arbitrary errors `≤c/H`, in polynomial bit work.
  Keep the old family, including its `h`.
* **Eleven do not always suffice.** There is an admissible positive
  grid fraction constructed exactly as in [R17a-label §3](R17a-label.md#3-encode-depth-and-center)
  and a fixed `T₀>0` such that for every `c>0`, at every sufficiently
  large `B`, **every** choice of eleven dates in `[0,T₀]` admits
  two different labels with a common noisy reply at error `c/H`.
  The dates may depend on `B`, even with unlimited computation.

Thus eleven can work on a particular selection but cannot be guaranteed
on the stated promise in arbitrarily short windows. [R17a-adapt](R17a-adapt.md)
gives 11–20 with adaptive timing. The optimal counts and the effect
of longer windows remain open.
These are frequency labels in a recurrent prediction problem, not the
full state or predictions for general launches.

Use `δ=2⁻ᴮ`, `d=2^(⌊B/2⌋−h)`, `H=Ld²`, `Δ=1/H`, `0≤j<d²`,
`λⱼ=λ₀+jΔ`. In particular `Δ/δ` lies between two fixed positive
constants. The line belongs to the old scaled witness. In the lower
bound the actual launch can be as far as `33δ` from it, even when
the permitted noise is much smaller than `δ`.

## 1. Twenty-three dates control the jet

Use the jet `J` of [R17a-fixed §1](R17a-fixed.md#1-a-uniform-finite-jet-with-a-bounded-next-derivative)
and the compact **physical** fitting region of R17a-sharp. Enlarge
to rotation-invariant bounded closed size and separation constraints,
semialgebraic with margin. All starts have a common short analytic
flight on a neighborhood of a compact interval inside `(0,T₀)`,
including the path back to zero. Use the positive inverse-length lift.

Each launch can be rotated about the observation axis to put the last
component of its first relative position at zero. This also works if
that position is axial. Use the whole slice `K`, of dimension at most
eleven. The output and `J` are unchanged. Take the closure

```
S = cl { (X,Y,(J(X)−J(Y))/‖J(X)−J(Y)‖∞) : X,Y∈K, J(X)≠J(Y) }.
```

It is compact semialgebraic of dimension at most 22: take a graph,
then its closure. For `s=(X,Y,v)` solve the companion linear system
of R17a-fixed (1) along the two flows, with initial vector `v`. Let
`g(s,t)` be its first component. It is jointly analytic locally,
and its time derivatives at zero through the jet order are **exactly**
`v`, of norm one. Thus even on the added boundary no member is
identically zero. On the original graph `g` is exactly the scalar
difference divided by the initial jet distance.

Almost every tuple of 23 dates avoids simultaneous zeros for **all**
`s`. Indeed stratify `S` into smooth semialgebraic manifolds. In the
incidence set of simultaneous zeros fix the 23 finite multiplicities
`m_i≥1`. The equations `∂_t^(m_i−1) g(s,t_i)=0` have invertible
diagonal date Jacobian there. Locally their solutions are graphs over
the stratum. Countably many such charts suffice, and each projection
to date space has measure zero by dimension. This is the dimension
argument of [Sontag](https://arxiv.org/pdf/math/0111135v2) applied
to **normalized** differences including their limits.

At a good tuple `min_S max_i |g(s,t_i)|>0` by compactness. The
property is open, so take distinct rational dates. Consequently

```
‖J(X)−J(Y)‖∞ ≤ C max_i |f_X(t_i)−f_Y(t_i)|.                    (1)
```

This also holds off the slice by independent rotations, and at zero
jet distance. No differential injectivity is assumed. Choose the
short interval inside the polynomial approximation radius of
R17a-fixed §2. With reading error `e`, polynomial approximation to
`e` and fit residual `≤2e`, every feasible physical trial before
rounding has sample discrepancy `≤4e`. Use (1) in place of the
stencil estimate in R17a-sharp §5. The same box search, derivative
tests and shared carriers work with a possibly smaller fixed rational
`c`. Only the fit uses these dates. This proves the first assertion
with `B+O(1)` bits per reply and existential fixed constants.

## 2. A singular direction which loses scale

We first work at unrounded launches. Write `X=(q,q′,r,r′)` for
the two relative positions and velocities in that order. In a frame
attached to the launch let `u` be the unit vector giving the laboratory
observation direction. Write `M_X(u)` for the eleven by twelve
derivative in `X` of the Taylor coefficients of `u·q(t)` of orders
zero through ten. The rows are linear in `u`. We also use the matrix
for **Newton divided differences** on successive prefixes of eleven
dates. These extend analytically to coincident nodes and converge
in every fixed local derivative to the Taylor version as the window
shrinks, uniformly in spacings. For instance integrate the analytic
signal divided by the product of `(z−t_i)` on a common complex circle
with factor `1/(2πi)`. Both versions have the following property.

Let `R_X u` rotate each of the four vectors infinitesimally by
`u×(·)`. Assume at least two are nonparallel, so `R_X` is injective.
By rotation invariance `M_X(u) R_X u=0`. Hence the signed vector of
maximal minors is

```
cof M_X(u) = F_X(u) R_X u,                                     (2)
```

with `F_X` homogeneous of degree ten. Indeed the vectors are parallel
where rank is eleven and the cofactor vector vanishes otherwise.
The linear entries of `R_X u` have gcd one, giving polynomial
divisibility. Coefficients depend analytically on the launch locally
by solving the injective linear multiplication map. For the Taylor
version, similarity `D_s(q,v)=(s²q,v/s)` rescales the rows by
`s^(2−3i)` and right-multiplies by `D_s⁻¹`. Thus it preserves the
zero curve, irreducibility and sign change. Rotating the launch just
rotates the argument of `F`.

Suppose the Taylor `F_X` is absolutely irreducible and has a smooth
real zero arc in an open patch of sight directions. Let `P` be
**any** hyperplane in the twelve-dimensional tangent space containing
all three infinitesimal rotations. Write it as `ker ℓ`. Somewhere
on that arc

```
rank M_X(u) = rank (M_X(u)|P) = 10.                             (3)
```

To see this, replace any one row by `ℓ`. The new cofactor vector is
again parallel to `R_X u`, now with a factor of degree **nine**.
If the restricted rank were below ten everywhere on the arc, all
these factors would vanish there. A degree-nine form vanishing on
such an arc is zero by Bézout and irreducibility. But at a direction
with `F_X≠0`, the rows form a basis of the annihilator of `R_X u`;
the nonzero `ℓ` can replace some row. This contradiction proves (3).
In particular the rank defect is transverse to the fixed-label
tangent, without any formula for its normal.

At a smooth zero with (3), the sign changes and a restricted minor
is bounded away from zero nearby. Thus for **every** sufficiently
short eleven-date design the divided-difference matrix has a zero
of (2) nearby with the same restricted rank: keep two nearby
directions of opposite signs and use a path between them inside
the minor neighborhood. This is uniform even for clustered dates.

## 3. Why the Newtonian family has such arcs

Take masses `(1,μ,μ)`. Here are the two finite calculations and
their role. Use `A(a)=a/|a|³`; the relative accelerations are

```
q″ = −(1+μ)A(q) + μ(A(r−q)−A(r)),
r″ = −(1+μ)A(r) − μ(A(q)+A(r−q)).
```

The script [label_rank.py](../scripts/label_rank.py) computes first
variations in dual numbers mod 101. For an edge with squared length
series `R`, generate `G=R^(−3/2)` by `2RG′+3R′G=0`, differentiating
also the initial inverse cube. Divide acceleration coefficient `i`
by `(i+1)(i+2)` for the next position coefficient. The degree in `μ`
at fixed physical start in order `i` is at most `⌊i/2⌋` by convolution
and induction, also after first variation. Thus the minor has degree
at most 25. All divisions in the recurrence and interpolation are
by units at the specified reductions.

**Irreducibility.** At

```
q=(3,0,0), q′=(2,−3,4), r=(0,4,0), r′=(5,1,−2), μ=3
```

omit the `q_y` column and set `u=(x,y,1)`. The omitted component
of `R_X u` is 3, so this minor `f` is up to a nonzero constant
`F_X(x,y,1)` of degree at most ten. Interpolate on `0,…,10` in
both variables. The total degree is ten and the linear map

```
(g,h) ↦ f(g_y−h_x) − g f_y + h f_x,       deg g,h ≤ 9
```

has rank **109** on 110 coefficients mod 101. This is a lower
bound in characteristic zero. The kernel contains `df` in coefficient
notation. If `f` had two distinct irreducible factors `p`, the forms
`f dp/p` for two such factors would be independent kernel elements
(divide by `f` and compare poles). For a pure proper power of `p`,
`f d(1/p)` also works independently of `df`. Hence `f` is absolutely
irreducible; full degree gives the same for the homogenization.
This is the elementary direction of the [Ruppert test](https://homepages.math.uic.edu/~jan/mcs563s14/lec30.pdf).

At the displayed launch a nonzero degree-ten coefficient and a
nonzero rank minor are polynomial in `μ`, so exclude at most finitely many
mass parameters. For each remaining `μ`, the same conditions on
`F_X(x,y,1)` hold almost everywhere by real analyticity. The ordinary
domain with two independent vectors among the four is connected:
the collision planes and rank-at-most-one matrices removed have
codimension at least three. Equivalently, generic two-segment paths
avoid them. We use genericity in the full launch domain, not on a
particular lower-dimensional torus.

**Sign change.** All six outer position and velocity columns have
a factor `μ`, since at zero mass `q` evolves independently of `r`.
Thus `F_X/μ⁶` extends analytically to zero. At the coplanar circular
Kepler data

```
q=(1,0,0), q′=(0,1,0), r=(0,4,0), r′=(−1/2,0,0)
```

the same omitted-column minor at `(2,3,1)` has coefficients of
orders zero through six **`0,0,0,0,0,0,10`** mod 101 by interpolation
at `μ=0,…,25`, sending `√17` to 44. This certifies nonvanishing
of the sixth coefficient over the reals. At planar data the minor
is even in `u_z` (four vertical columns change sign by reflection);
the omitted rotation entry is odd. Hence the reduced form changes
sign upon reflection at these nonzero values.

The nonzero circular coefficient persists somewhere inside **any**
open separated axis ranges: it is analytic in the two circular radii
`0<a₁<a₂` with speeds `a_i^(−1/2)` at the displayed longitudes,
and not identically zero. Fix a smaller open box of axes and longitudes
where both strict signs persist, with compact closure. The two signs
then hold in a fixed neighborhood of these circular launches for all
sufficiently small positive `μ` by the analytic extension.

Use [Chierchia–Pinzari §§4–5, 7–8 and Thm 11.2](https://www.mat.uniroma3.it/users/chierchia/REPRINTS/Invent11.pdf)
as in [R16c §1](R16c.md). Start with their well-separated ranges
from Props. 7.2 and 8.1. On the zero passive leaf, the smaller box
times the whole small secular ball in (7.28) lies in the sign
neighborhood for small radius and `μ`. Indeed the inverse element
map at zero secular variables and `μ=0` gives the two coplanar
circles. The diagonalizing rotation and finite Birkhoff map preserve
the secular origin, with longitude corrections vanishing there;
their bounds are uniform on smaller axis boxes by simple eigenvalue
gaps and the finite divisor bounds (7.3), (7.10). The physical velocity
conversion has an `O(μ)` correction. One may shrink the box first.
It occupies a fixed positive relative volume in the normalized domain
(axis-to-action Jacobians bounded above and below). Choose the secular
radius so the exceptional fraction in (11.2) is smaller, then a
sufficiently small rational `μ` satisfying (11.1) outside the finite
exception above. Suspend over a small passive disk as in R16c, retaining
the signs. This gives **positive twelve-dimensional volume** of spatial
witnesses. Discard the null exceptional launches for irreducibility,
zero vectors and zero derivative of the specified side ratio.

On each remaining witness the sign change gives a smooth real zero
arc: a plane irreducible projective curve has only finitely many
singular points, which cannot separate the sphere. On the arc avoid
`u·q′=0`; no line contains the arc. Hence some positive frequency
is visible there. Its coefficient stays nonzero in a neighborhood
of that direction.

## 4. One family with enough variations at fixed frequency

The choice of family precedes the dates and noise constant. We describe
it carefully because a derivative obstruction on an arbitrary continuum
need not survive sampling on a grid.

**Selection.** At each witness rotate into the laboratory with the
chosen sight direction, retaining a small open rotation patch whose
sight directions contain a smooth zero arc as above. Keep one visible
line and the usual uniform budgets of [R17a-short §1](R17a-short.md)
over the whole patch. This is possible pointwise: the vector profile
has an absolutely summable Fourier tail, and rotations only project
it; the analytic charts rotate with it. Choose the cube and similarity
margin of R17a before the band. If aligned cube faces matter, avoid
the countably many dyadic projections of the four nonzero vectors
on the arc (each level lies on a plane, meeting the irreducible arc
in at most finitely many directions unless it contains it; squaring
gives a homogeneous quadratic). Then rotate about the sight axis
to avoid the other faces, excluding parallel directions first.

More precisely, use a smooth local body frame and write each launch as

```
X = rotation · D_s Z(v),      v∈ℝ⁸,   s>0.
```

For example fix `|q|=1`, put `q` along the first axis and a second
nonparallel vector in the first two axes with positive second entry.
Use bounded coordinate neighborhoods with slack. By a countable
cover take one frame, a common open orientation patch in these
coordinates, cube, margins, line index, analytic budgets, rational
band origin and width as in R17a, retaining positive outer volume
of original launches. Require a smooth zero arc somewhere **inside**
the patch for every retained shape. Use all rotations in the patch
for each retained representative, transporting its same line and
frequency across the patch. The original parameter set projects
to a set `V` of positive eight-dimensional outer measure in `v`:
otherwise its product with the bounded scale and rotation parameters
would be null. Rotation saturation still gives positive outer volume
before frequency normalization, by the same product argument on the
projection to `(v,s)` (or cover the product by a measurable hull and
use sections). No measurable torus selection is needed.

**Normalized radius.** At line `λ₀` the normalized starts in this
frame have the form `D_{a(v)} Z(v)`. In fact `a` is single-valued
and Lipschitz. Here are details. Subdivide first by countably many
small intervals of possible normalized scales, keeping positive
outer volume, so any ratio is close enough to one that rescaling
preserves separation of the other retained frequencies from `λ₀`.
Use `V` for the resulting projection, still of positive outer measure.
For two starts use the same orientation. Change the second normalized
scale from `a₂` to `a₁`. The resulting points differ by `O(η)` for
`η=|v₁−v₂|`, while the two target frequencies are `λ₀` and
`λ₀(a₂/a₁)³`. Both are exact torus signals.

For small `η>0` their traces stay within `C(1+T)η` up to `T=κ/η`
for small fixed `κ`: in the first torus coordinates the other action
is `O(η)`, its derivative `O(|I|²)`, and the angle velocity error
`O(|I|)`; use first exit as in R17a-short (1). Choose `κ` small
relative to the common line floor. Average against `e(−λ₀t)` on
this interval. The first average is close to its coefficient; the
tails are small compared with the common floor (the original `1/64`
allowance, times at most four for similarity and a factor near one
for the extra ratio), and all other retained
lines cost `O(1/T)` by the gaps. Thus the second target term contributes
at least a fixed positive amount. Its coefficient is bounded, so
`T |λ₀(a₂/a₁)³−λ₀|` is bounded by the exponential integral formula.
At `η=0` use arbitrarily large `T`. This gives the assertion, using
bounded scales away from zero. The small intervals can be chosen
after fixing the gaps and line budgets.

Fix `K,P,L,h` as in the predecessors. Use the complete maximal-net
construction of R17a-label on these normalized starts. For **each**
`v∈V`, orientation in the patch and label `j`, the ideal start

```
rotation · D_{a(v)(λ₀/λⱼ)^(1/3)} Z(v)                           (4)
```

is within `Cδ` of a physical grid row of that very label. Use maximality
at `128δ`, the bounded similarity and `33δ` rounding allowance. This
also holds for the closure of `V` by continuity and finiteness at
each depth. The estimates do not assert a torus at a limit point.

## 5. Packing with the actual rounded rows

Extend `a` Lipschitz to a neighborhood, for instance by the infimum
of cones. Choose `v*∈V` at which it is differentiable and which is
a density point of `cl V`. Both exclusions are null by Rademacher
and the density theorem. Use a fixed interior frequency `λ*` of
the label band `(λ₀,λ₀+1/L)`. At this frequency (4) has a tangent
hyperplane `P` when all three rotations are included: it is a graph
in scale over eight shape and three rotation coordinates. In the body
frame it is independent of sight direction and contains all rotations.
Varying frequency adds a transverse scale direction. The Taylor curve
of §3 still has its smooth arc by similarity.

By §2 choose a sight direction on the arc satisfying (3). In the
laboratory drop the irrelevant rotation about the observation axis,
using a local smooth section of the orientations over the two sight
coordinates `w`. The lost tangent is `R_X u` in body coordinates.
Thus the eleven outputs have derivative of rank ten in `(v,w)` and
still only ten in `(v,w,λ)`. Fix a projection `π` to ten coordinates
invertible on the first derivative image. Take `T₀>0` small. For
each design in this window use its vector `G` of eleven divided
differences evaluated on (4), with continuous frequency `λ`. Choose
`w*` near the previous direction by the sign argument of §2. At
`p=(v*,w*,λ*)` the derivative `D G` has rank ten, and the derivative
`A=D_{v,w} πG` has uniformly bounded inverse. All choices stay inside
a compact subpatch. The constants can be uniform: the underlying
flight expressions are smooth on a common compact neighborhood including
confluent nodes, and only `a` needs differentiability at the single
point `v*`.

In a parameter ball of radius `O(ρ)` around `p` the image is within
`o(ρ)` of the affine ten-plane `G(p)+im DG(p)`, and has diameter
`O(ρ)`, uniformly in the design. For **each** label with
`|λⱼ−λ*|≤ρ`, the projected image of the closed `(v,w)` ball of
radius `ρ` at that label with `v∈cl V` has ten-volume at least
`c₁ρ¹⁰`. Indeed on the full ball subtract the affine center including
the linear shift in `λ` and apply `A⁻¹`. The resulting map differs
from the identity by `o(ρ)`, so covers the half ball by Brouwer
(for target `y` use `x↦y+x−map(x)`). The excluded part has volume
`o(ρ¹⁰)` by density, and its image also does by the uniform Lipschitz
bound. This step uses neither an open set of tori nor differentiability
on the whole ball.

For any fixed noise constant `c>0` choose `ε>0` so that an error
`ε δ` in the divided differences gives error at most `cΔ/2` in
the raw readings. Newton evaluation at the nodes has bounded norm
independent of their separation, including repetitions. The unused
half allows dyadic rounding of the common reply. For the ideal points
just considered, the nearby grid rows from §4 have divided differences
within `Rδ` for a fixed `R` by uniform smoothness in the physical
start. **Do not require `R<ε`.**

For each of `≳ρ/δ` labels take a separated subset of projected ideal
outputs with gaps `>2(R+ε)δ`. The volume bound gives `≳(ρ/δ)¹⁰`
such points per label by maximal packing, with constants allowed
to depend on `c`. Replace them by the actual nearby rows. Inside
one label no two fit in the same max-norm ball of radius `ε δ`.
But all actual outputs together can be covered by at most

```
C_ε (1+ρ/δ)¹⁰ (1+o(ρ)/δ)
```

such balls: cover the thin neighborhood of the ten-plane in orthogonal
coordinates, including the `Rδ` thickening. First choose `ρ` small,
then `B` large. This is strictly less than the number `≳(ρ/δ)¹¹`
of selected pairs. Some ball therefore holds two **different labels**.
Its center converted to raw readings works for both. The construction
is uniform over the designs, and fewer readings can be padded.

This proves the lower bound at the observation precision of R17a-sharp.
The Lean contract checks the compact normalized comparison and fit
budget, and the finite separated packing contradiction through the
forward observation map. The dimension argument, Newtonian rank and
family specialization, measure estimates and complexity reduction
are on paper. The two modular certificates are exact Python checks,
not Lean proofs.
