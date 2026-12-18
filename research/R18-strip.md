# R18 v2 · Finding the return after a long flight

[Event and first result](R18.md) · [Comparison](../PRIOR_WORK.md#tb-78--finding-the-last-return-after-a-long-excursion) · [Lean ingredients](../ThreeBody/ReturnStrip.lean)

**TB-78, 18 December 2026. Paper theorem.** There are fixed positive
rational masses `(ε,1,1)`, `G=1`, diameter threshold **3**, and the
following families of distinct rational Cartesian launches in space.
For all sufficiently large `n`, put `B=2^n`, `H=B²`. A grid of side
`N=H^k`, with a fixed integer `k`, gives `N^18` launches. One index
costs `O(log H)` bits and polynomial time in `log H` to turn into a
launch. The prediction algorithm gets **only the launch**.

* All start inside, have a close passage, go out to distance `Θ(H)`
  and come back to a second close passage at time `Θ(H^(3/2))`. At
  each passage the axial body's two distances are less than `3/2`
  and the base separation is between `3/2` and `5/2`. The term
  "axial" labels a body; generic launches have no such symmetry.
* On **at least 1/100** of the grid the algorithm certifies ordinary
  continuation, escape with a separated bounded binary and rational
  `0 < L ≤ τ₃ < U ≤ 2L`. It can abstain. Construction, search, precision
  and independent rechecking cost polynomially many bit operations in
  launch length plus log horizon. No list of the intervening turns is
  constructed. The output can in fact have bounded additive width.
* The denominator is an **outgoing** energy strip, with both binary
  angles free. It does not use a return phase, an ejection test, a
  time of escape or the predictor. It is thin, of order `1/H` in one
  energy coordinate. The unconditional fraction in a fixed macroscopic
  box is not the claim. Nor is there a claim for an unbounded number
  of close passages, typical chaotic lifetimes or all escaping inputs.

The constants below are chosen once by strict inequalities. This is
an existence and bit-complexity proof, not a tabulation of economical
constants or a working implementation. The two Lean reductions are
identified in §8. In particular this is a different prefix proof from
constructing the TB-69 arrays of v1.

## 1. Launch law

Use Jacobi variables: `x` is the base difference, `y` goes from the
base midpoint to the third body, `r=|y|`, `d=y/r`, `v=ẏ`, `u=ṙ`,
`J=y×v`, `m=2+ε`, `w=|v|²/2−m/r`. Thus

```
v = u d + J×d/r,       u² = 2(m/r+w) − |J|²/r².
```

Use both signs of the section `r=S`, with `S` a large **fixed** power
of two. Use the following ten coordinates `q` besides `w`:

1. first two components of the upward unit vector `d`; components of
   `J` in a smoothly chosen orthonormal frame of `d`'s tangent plane;
2. first two components of the upward unit normal of the inner orbit;
   semimajor axis `a` of `x` (Kepler parameter 2), eccentricity `e`,
   argument of periapsis in a smooth frame in that plane and mean
   anomaly `θ`. Frames can use the normalized projection of the first
   Cartesian axis and its positive quarter turn.

The six transverse components have common interval `[-δ,δ)`, `a,e`
have small intervals centered at `2,e₀>0`, and both angles run over
whole circles. Angle origins are arbitrary; for the incoming chart
measure `θ+τ(S)` in turns, where
`τ(s)=∫₀ˢ (1+t²)^(1/4) dt/4`. All intervals are normalized to `[0,1)`.

For a given sign let `W_B(q)` be the value of `w` at `S` that gives
`w(B)=0` on the outward leg (backward in time for the minus sign)
in `|rw|<1/4`. Existence, uniqueness and how to compute it are proved
below. The launch law uses **only the plus sign**:

```
w(S) = W_B⁺(q) − λ/H,               1 ≤ λ < 4.
```

Normalize `λ` by `(λ−1)/3`. From this outgoing state go back to the
central crossing `y₃=0` just preceding it, then a further time in a
small fixed interval `[b,2b)` with `b>0`. This is a bounded local
chart, independent of the length of the flight. Give the initial
center and its velocity any six coordinates in `[0,1)`. These seven
additional independent parameters make 18. Use the lower corners of
the uniform grid in the normalized parameters. Compute the launch
to error `≤ h/4` per coordinate, `h=H^(-k-3)`, and replace each
coordinate by a nearest **odd** multiple of `h` to that approximation,
breaking ties downwards. Use deterministic dyadic enclosures and
their midpoints. In particular the data have ordinary reduced rational
encodings of length `Θ(log H)`; no parameter or orbit oracle goes to
the predictor.

The proof order is: small `e₀`, large `S` (including the fixed
one-period bounds of §6 on the original compact sets), narrow intervals and small
`δ,b`, small **positive** `ε`, then large `k,n`. Use rational choices
for the fixed interval data and masses. Bounds involving `ε=0` refer
only to the smooth limiting acceleration equations.

## 2. An outbound ruler that survives phase shear

Work on nested compact Kepler neighborhoods about `a=2,e=e₀` with
`0<e<1`, all phases, and normals near vertical. In estimates `C` can
increase and depend on these neighborhoods. Allow `0≤ε≤ε₀` small.
The inner acceleration is `−2x/|x|³+F`, and the outer is
`−my/r³+Q`. Indeed with `g(z)=z/|z|³` the outer acceleration is
`−m(g(y+x/2)+g(y−x/2))/2`, and `F=ε(g(y−x/2)−g(y+x/2))`.
Taylor expansion on `|x|/r` small gives

```
F = O(ε r⁻³),            Q = O(r⁻⁴).
```

The same bounds apply to first derivatives in inner elements and
`d` at fixed `r`. The cancellation of the outer dipole matters.
Writing `A` for all inner elements except mean anomaly, we have
`Ȧ=O(ε r⁻³)`, `θ̇=ω(a)+O(ε r⁻³)`, `ω=√(2/a³)`, by differentiating
the smooth Kepler chart. The perturbations obey the same first
derivative bounds. Also the conserved energy is

```
−1/(2a) + ν w + V,       ν=2ε/m,     V=O(ε r⁻³)
```

with the same derivative convention (the inner reduced mass is `1/2`).
Use `r` for time in the corridor `|rw|≤1/4`, `|J|≤2`. Then
`|u| ≍ r^(-1/2)`, and primes give

```
w' = Q·(d + J×d/(ru)),     J' = r d×Q/u,     d' = J×d/(r²u).
```

Thus `|w'|≤Cr⁻⁴`, `|J'|+|A'|≤Cr^(-5/2)`, `|d'|≤Cr^(-3/2)`.
These integrable bounds close the compact-neighborhood assumption
by first exit for sufficiently large `S`. Use a slightly enlarged
starting box throughout.

**Slope estimate.** On any such segment starting at `S`, for unit
variations of the initial chart variables,

```
|Δw(r)−Δw(S)| ≤ C S^(-1/2).
```

Here `Δ` denotes differentiation, not finite differences. To see the
uniformity in the end radius, let `M≥1` bound on a finite prefix

```
|Δw|, (|ΔJ|+|ΔA|)/r, |Δd|/√r, |Δθ|/r^(5/2).
```

Then `|Δu/u|≤CMr`; differentiating the three displayed radial equations
gives `|Δw'|≤CMr^(-3/2)`, `|ΔJ'|+|ΔA'|≤CM`,
`|Δd'|≤CMr^(-1/2)`. These last two estimates alone would not absorb
`M`. First integrate the `w` bound to get `1+CM/√S` for `|Δw|`.
In `Δu/u`, the `J` term is only `O(|ΔJ|/r)`, so now
`|Δu/u|≤Cr(1+M/√S)`. Conservation gives
`|Δa|≤C(1+M/√S)` since `r⁻³ r^(5/2)≤1/√S`.
Differentiate `θ'=(ω+O(εr⁻³))/u`: its derivative in the variation
is bounded by `Cr^(3/2)(1+M/√S)`. Integrate to improve the last
entry of the maximum to `C(1+M/√S)`. In `ΔJ',ΔA'` the other element
and direction variations are only `O(Mr)`, so substitution improves
these two derivatives to `C(1+M/√S)`. Integrate and substitute in
`Δd'` to improve the remaining entry too. Taking the least such `M`
gives `M≤C(1+M/√S)`, hence the assertion. This works in both time
directions. Fix `S` so the slope in the initial `w` is in `[.99,1.01]`.

**Construction and uniqueness.** At endpoint `s=S` the zero is 0.
Continue it from `s` to `2s`, for dyadic `s`. Around the old zero
vary the initial `w` by `±D s⁻³` with `D` a sufficiently large fixed
constant. On `[S,s]` the old graph has `|w(r)|≤C r⁻³` by integration
from the end; the slope bound and first exit retain the corridor.
On `[s,2s]` the integrated drift is at most `C s⁻³`. The new endpoint
values therefore straddle zero. Increasing `S` absorbs all these
fixed constants. For uniqueness, any corridor solution with
`|w(2s)|≤D₀(2s)⁻³` has `|w(s)|≤D₀ s⁻³` for sufficiently large `D₀`
by the same integral. Induct from `S` that all solutions with
`|w(s)|≤D₀ s⁻³` lie in the single monotone branch, choosing `D` larger
than `2D₀` and the drift constant. This also includes the intermediate
intervals between these solutions. The same reasoning allows a terminal
error `c/B` at `B` with small fixed `c`: carry the extra `c/B` back
unchanged at each scale and enlarge the shooting widths by `2c/B`.
The corridor remains strict since `r≤B`. In particular it covers
every fixed multiple of `1/H` for large `n`.

The implicit function theorem gives smooth `W_B` with bounded first
derivatives. The dyadic increments `O(s⁻³)` give a uniform continuous
limit `W_∞`, including dependence on `ε`. That orbit stays in the
corridor with `w(r)=O(r⁻³)` and goes to infinity at zero speed.
Computing `W_B` needs only these dyadic brackets, not the limit.

## 3. A turn and a second encounter

Start in either sign chart, going toward larger radii, with
`1≤λ≤4`. At `B`, `−Hw(B)` is between `.99λ` and `1.01λ`. Up to the
next crossing of `B` the changes of `w,J,A` are respectively
`O(B⁻³), O(B^(-3/2)), O(ε B^(-3/2))`. Here are details to avoid
dividing by a vanishing speed. On a bootstrap interval keep
`1/2≤−Hw≤5` and the enlarged compact bounds. Then `r≤2mH`,
`|v|≤C/√r`, and

```
d²r/dt² = −m/r² + |J|²/r³ + d·Q ≤ −c/r².
```

The radius is strictly concave. In a dyadic shell `[s,2s]`, the
speed range `|u|≤C/√s` and acceleration bound give time `≤C s^(3/2)`
on at most two pieces. Integrate `|ẇ|≤Cr^(-9/2)` and the torque and
element bounds and sum the shells. This closes the bootstrap, forces
one turn and return in finite time, and at the turn the energy formula
gives `r≍H`. Crossing the upper half of this range costs at least
`c H^(3/2)` time. The two low legs take `O(B^(3/2))` each. For the
second low leg propagate the small endpoint energy inwards using
`|w(r)|≤C/H+C/r³` by first exit. In particular the minus and plus
strip coordinates of the same excursion satisfy

```
.99 λ₊ ≤ −H w₊(B) ≤ 1.01 λ₊,      H |w₊(B)−w₋(B)| = o(1)
```

and the corresponding inequalities for `λ₋`, by §2. When starting
at `λ₋∈[3/2,7/2]` these estimates put `λ₊` strictly inside `[1,4]`.
For the converse direction allow a slightly enlarged `λ` interval.

**Transverse control.** Let `Z` be the sum of the norms of the six
transverse coordinates. At `Z=0` the symmetry holds for every inner
phase: `d×Q=0`, the inner plane is fixed. Differentiating the smooth
perturbations, or applying the mean value theorem at fixed in-plane
elements, gives a bound `C(r⁻²+r⁻³)Z` for the norm of the time
derivatives of the six components, including frame changes. The
integral of the coefficient on the two low legs and the high arc
is `O(S^(-1/2))`. Gronwall bounds the change in **each** component
by `C S^(-1/2) Z(initial)`. Make it less than `.1δ` for a box of
half-width `δ`, however small `δ` is subsequently taken. The changes
of `a,e` are `O(ε S^(-3/2))`; choose `ε` last so these too are below
one tenth of their half-widths. No small change of mean anomaly is
needed.

## 4. Why a quarter of incoming phases suffice

We prove the finite-passage assertion rather than assume a distribution
of phases or a symbolic transition rule. The integral is the one in
[the pinned draft AI, (AI6)–(AI8)](../foundation/three-body-lean/docs/drafts/final_motions.md).
Here a strict sign at a finite time suffices, so we can first set
`ε=0` in the acceleration equations and later use continuity.

Take the axial incoming `W_∞⁻`, `a=2`. Write `s=|y₃|`, `R_s=√(1+s²)`,
`l=|x|/2=1−e cos θ+O(e²)`, with `θ̇=1/2`. On either side of the
central crossing, in the coordinate increasing away from it, set
`g=ṡ²/2−m/R_s`. Then

```
dg/ds = m s [R_s⁻³ − (s²+l²)^(-3/2)]
      = −3m e s R_s⁻⁵ cos θ + O(e² s R_s⁻⁵).
```

On the incoming side `g(∞)=0`; integration gives `|g(s)|≤Ce R_s⁻³`
all the way to zero. Indeed the speed cannot vanish on continuing
inwards. Thus if `φ` is the central mean anomaly, the past phase is
`φ−τ(s)+O(e)` uniformly even at `S`: the reciprocal speed error
integrates against `C e R_s^(-3/2)`. In particular every incoming
phase with `θ(S)+τ(S)` in `[π/4,3π/4]` has `sin φ>1/2` for small `e`.

On the future side up to any fixed `Z₀` the phase is
`φ+τ(s)+O_{Z₀}(e)` by ordinary continuous dependence. Subtract the
past integral from the future integral. At `Z₀` the resulting energy is

```
6m e sin φ ∫₀^∞ s R_s⁻⁵ sin τ(s) ds + O(e R_{Z₀}⁻³) + O_{Z₀}(e²).
```

The integral exceeds `1/300`: `τ(5)≤5·26^(1/4)/4<π`; on `[1/2,1]`
the sine exceeds `1/16` by the chord bound, the weight integrates
to more than `1/10`, and the entire tail after 5 costs at most
`1/(3·26^(3/2))`. Choose `Z₀` so even the full possible future energy
loss `C e R_{Z₀}⁻³` and the omitted tail together cost less than half
the leading lower bound, then choose `e=e₀` small. The future speed
stays positive and bounded below, by the same derivative estimate.
This order of choices is independent of `S`.

At a sufficiently late **fixed** time after the central crossing
the [six strict signs](../foundation/three-body-lean/ThreeBody/SpaceFlyoutSix.lean)
and `r>3` all hold with uniform slack. Indeed the elliptic base has
binding and squared spin bounded below, bounded size and speed, the
outer squared distance grows quadratically and the outer dot product
at least linearly. Evaluate the polynomial expressions at the limiting
masses; no zero-mass continuation theorem is being used. All close
passages at the zero-mass axial reference, favorable phase or not,
have the claimed strict distance margins at the center. This also
applies with the direction of time reversed. At a short fixed time
before the first center the diameter is still below 3.

Now fix the large `S` required by §§2–3. From that fixed section to
the center and through the finite test time, compactness, transversality
and continuity of `W_∞` preserve the conclusions on small closed
neighborhoods. First narrow `a,e` about `2,e₀` and the transverse
box about zero. Allow slight enlargements for passage in both
directions. Choose `b` small, and finally a sufficiently small
**positive rational** `ε`. The threshold changes continuously, and
`W_B−λ/H` converges uniformly to it. This proves both encounters for
the entire law and ejection with uniform slack for the incoming patch.
All fixed compact choices can use strict inequalities: for instance
the limit graph on a fixed section can be enclosed to any fixed
accuracy by the dyadic tail in §2 and finite flow, then boxes refined
on the compact passage. No sign at infinite time needs to be decided.

## 5. Count the preimages, not the oscillations

Take the following half-open rectangle `P` in the **incoming**
normalized coordinates:

* `1/8 ≤ (θ+τ(S))/(2π) mod 1 < 3/8`;
* `3/2 ≤ λ < 7/2`;
* the middle four fifths of each of the other nine intervals.

Every point has an outgoing preimage in the launch strip: run §3
backwards. The transverse and shape estimates keep its nonangular
coordinates inside, the two angles are free, and the two energy
estimates put it inside the allowed deficit interval. The time
orientation of `J` and the binary normal here is always that of the
physical state, even when solving backwards.

The forward crossing map preserves section flux. For clarity, in
`(x,ẋ,y,v)` the Newton vector field has divergence zero. Append the
field as the last column of a section tangent frame. Flow transports
this determinant unchanged by Liouville's formula; differentiating
the arrival time adds multiples of that last column. Its absolute
value on either section gives ordinary inner phase volume times

```
S² dΩ(d) · |u| du · d²J/S² = dΩ(d) · dw · d²J
```

as densities (`dΩ` is sphere area). In particular no factor depending
on the duration or on a derivative of the flight time remains.
Switching from `w` to `λ` multiplies by exactly `1/H` on **both**
sides, even though the two graphs differ. The inner Kepler volume
density is independent of both angles. Indeed, write `x=R h` and
`ẋ=p h+(j/R)k` in a positively oriented orthonormal orbital frame,
where `h` is the radial unit vector and `j>0` the inner specific
angular momentum. Spherical position and cylindrical velocity give
`j dR dp dj` times invariant frame volume: the factors `R²` and
`1/R²` cancel. Disintegrating the frame by normal gives sphere area
times uniform in-plane angle. Replacing that angle by periapsis
only shifts it at fixed `R,p,j` and normal. This proves independence
of periapsis. Kepler time evolution preserves the same volume and
acts by `θ ↦ θ+ω(a)t` with unit Jacobian, giving independence of
mean anomaly too.

The remaining positive density is continuous near the fixed shape
and directions. Narrow the widths in §4 so its max/min is below 2.
All affine normalization factors cancel. Thus the **absolute
Jacobian is at most 2**, even when individual derivatives are large.
Take `S₀` to be the preimage of `P` in the half-open parameter cube.
It is measurable by local smooth dependence and transverse crossing.
The target chart avoids both seams; lift source angles locally across
seams. The area inequality now gives

```
vol(S₀) ≥ vol(P)/2 = (1/4)(2/3)(4/5)^9 / 2 > 1/100.
```

This alone would not imply even one successful rational point.
We next give a uniform buffer and the cost of computing inside it.

## 6. Power a return map without following the revolutions

This part works without axial symmetry. In a shell `r≍s` use variables
`X=(x,ẋ,y/s,√s v,clock/s^(3/2))`, resetting the local clock at
each block. Constants are uniform on the enlarged elliptic compact
sets above. Set `dₛ=s^(-3/2)`. One map `M` is the **exact perturbed
flow** for the Kepler period `2π/ω(a)` of its input state, recomputed
at each application, with the clock increment included. Use the
negative period for backward queries.

On a complex ball of fixed radius about each allowed start,
`D=M−id` is holomorphic and `‖D‖≤C dₛ`. Indeed in physical time the
scaled outer and clock rates are `O(dₛ)` and the inner perturbation
is `O(s⁻³)`. In the unperturbed problem freeze all three slow entries:
the inner map is the identity for **every** nearby elliptic start.
This identity extends holomorphically. To justify the common ball,
rescale a period to `[0,1]` with the input period held as a parameter.
On the real reference arcs both inner separation and scaled outer
separations are bounded below. Inverse square roots of the bilinear
squared distances have bounded analytic branches on smaller complex
tubes. Finite Picard steps with uniform field and derivative bounds
cover the compact period; continuous dependence there costs `O(dₛ)`.
These estimates are effective, e.g. use the Kepler periapse and
apoapse bounds, a tube of less than a fixed small fraction of the gap,
and subdivide until field bound times step is less than half the tube
radius and derivative bound times step less than `1/2`. Scale factors
enter as bounded parameters `1/√s`. Work away from the boundaries of
these tubes. No complex estimate along an entire long flight is needed.

Choose block length `j≍c/dₛ` whole turns, with `c` small enough that
`2j C dₛ` is less than half the ball radius. Use `S` large enough
for rounding `j` to an integer. Set

```
M_z(X) = X + z D(X),                F(z) = M_z^[j](X) − X .
```

For `|z|≤2` the sum of the displacement bounds keeps every iterate in
the ball, also for starts in a smaller ball. Hence at `z=1` the
Taylor terms of degrees `<p` give the block displacement with error
`≤2 radius / 2^p`. This is [power_tail](../ThreeBody/ReturnStrip.lean).
The scalar homotopy occurs in [Gelfreich–Vieiro, proof of Theorem 1](https://arxiv.org/html/2411.03188v1).
We need the high power itself, to arbitrary accuracy.

**Finite construction.** With local variables `ξ,z` at `(X,0)`, form
the substitution

```
(ξ,z) ↦ (ξ + z D(X+ξ), z)      modulo total degree ≥ p.
```

It has zero constant term, so truncation commutes with composition:
each discarded monomial still has degree at least `p` after
substitution. Binary powering, `O(1+log j)` truncated compositions,
therefore gives the exact required coefficients at `ξ=0` if supplied
exact one-turn coefficients. Evaluate that polynomial at `z=1`.
The power uses no orbit samples. The clock must be powered with the
state; replacing elapsed time by `j` times the initial period would
not justify this step.

Here and below the following details specify the bit model of the
construction and its verifier.

1. One period's Taylor table in the fixed number of input variables
   can be enclosed to `2^(-l)` per coefficient in `poly(p+l+log s)`
   bit operations. For example sample the analytic map on a product
   of circles of fixed radius `ρ<1` with the doubled polydisc still
   inside the ball. Use `m₀` roots of unity per variable. A discrete
   Fourier coefficient at multi-index `α`, divided by `ρ^|α|`,
   aliases exactly the indices `α+m₀ β`, `β≥0`, `β≠0`, for
   `m₀>p`. Cauchy bounds their sum in norm by
   `C ρ^(-p)((1−2^(-m₀))^(-dim)−1)`. Take `m₀=O(p+l+1)`
   sufficiently large and `l+O(p+log m₀+1)` sample bits. The number
   of samples is polynomial since the dimension is fixed.
2. Each sample is a bounded-time analytic ODE computation. On the
   short steps above use the time Taylor recurrence (adjoin reciprocal
   gaps via `h' = −h³ q·q'` for `h=1/√(q·q)`), with a doubled time
   disc and a geometric tail. The initial period, square roots, `π`
   and roots of unity require polynomial work by bisection/Newton
   and convergent elementary series with bounded arguments. Exact
   branch selection is by proximity to positive real values. A fixed
   number of steps suffices; reset by an enclosure at each end.
   Computing order `l'` costs polynomially many arithmetic operations
   on a fixed-degree polynomial recurrence. Coefficients have
   `O(l'+1)` magnitude bits by Cauchy, and partial products and sums
   have polynomial magnitude bits by the bounded degree. This gives
   polynomial guard bits as detailed next.
3. For every intermediate power `≤j`, the **exact** table entries are
   `≤C₁^p` by the same common complex balls in `ξ,z`. Within one
   composition use ordinary convolution truncated after every product.
   Each coefficient is a sum of products of at most `p+1` such entries
   with at most `(p+1)^{O(p)}` terms, so even unsimplified partial
   sums require `poly(p)` magnitude bits. There are polynomially many
   gates by sequential polynomial products in fixed dimension. For
   either circuit, with `g` gates and exact intermediates bounded by
   `2^b`, while errors are below one each addition or multiplication
   amplifies the largest error by at most `2^(b+3)` plus rounding.
   Charge `O((g+1)(b+4))` extra fractional bits over the desired
   accuracy, including the input table. Induction keeps errors below
   one and covers the final sum. Divisions in the time recurrence
   are by positive integers. Dyadic outward rounding and rational
   upper bounds on all analytic tails suffice. In particular one
   need not expand the exact rational denominators of a tower of
   compositions.

**Stability and stopping.** Cauchy in the smaller start ball bounds
the Lipschitz constant of every such block, including every shorter
power, by a fixed constant in scaled coordinates. The clock derivative
is included. For a trajectory compared at the *same physical time*,
retain the time error separately: compare after the same number of
turns with each orbit using its own periods, then correct the total
time difference only at the requested endpoint by bounded physical
speed. A partial final turn is bounded-time flow. In particular one
does not pay the phase correction afresh at every block.

At a block start choose a dyadic `s` within a fixed factor of the
radius by overlapping inequalities. The physical duration is bounded
above and below by constant multiples of `s^(3/2)`; make `c` small
so the radius stays within a small relative band throughout. The shell
time estimates in §3 (on the low legs also by `|u|≍1/√r`) allow
only a bounded number of whole blocks per scale. Thus `O(log H)`
blocks reach the inward section, including the turn without finding
its time. Adjacent scale changes are bounded linear rescalings. Sum
local clock increments in physical units; unscaling costs at most
`O(H^(3/2))` **once** in the error sum. Products of the bounded
state factors over these blocks cost `H^C` for a fixed `C`. This
is a neighborhood bound: follow the reference scale and integer
choices on nearby starts. Induction up to first tube exit keeps all
starts inside for perturbations `≤H^(-C')` with sufficiently large
`C'`, also between endpoints by the shorter-power bound. Any
admissible choices work on the reference, so ties need no exact test.

For specificity, on return stop at a block end with inward velocity
in the band `2S<r<4S` (test a slightly narrower band with slack);
finish to the transverse section and the center by fixed compact
flow. Outward shooting queries to a specified large `s_*≤B` need
the variable end section too. Stop just short of it in a fixed
relative band. Here `|u|≥c₁/√s_*` even a little past the target by
the strict corridor, so powers with integer turn counts bracket it
monotonically. Bisect the count within the crossing block, or a
bounded number of nearby blocks. One whole turn changes radius by
at least `c₂/√s_*`. An ambiguous comparison at finer accuracy puts
the crossing within one turn; retain neighbors and finish by a
bounded-time transverse solve. Near the initial or final boundary
extend the safe band slightly, or use signed short steps. Inverting
the speed costs at most `C√s_*` in absolute error. For either type
of crossing, interval bisection of a monotone short piece can return
a time enclosure as soon as the value uncertainty divided by the
speed floor is small enough. No exact root or floor decision is used.

Consequently `p=O(l+log H+1)` with a sufficiently large constant
suffices for `l` final bits; the larger internal bit budgets above
are polynomial. One may use these bounds for both a priori trajectory
perturbations and accumulated numerical errors. In particular there
is a fixed power of `H` bounding sensitivity to initial conditions
through the second passage and any fixed compact extension of it.

## 7. From the continuum to a rational prediction

**Generation.** In §2 compute the zeros at dyadic radii successively, retaining
extra accuracy `o(B⁻³)` in bracket centers. Inflate the fixed bracket
constants slightly. Every query lies on the proved corridor. Use the
previous section's engine to evaluate terminal energy; if its sign
is ambiguous, the `.99` lower slope bounds distance to the zero.
There are `O(log B)` stages, `O(l+log H+1)` bisections per stage for
`l` output bits, and polynomial cost per evaluation. Kepler's equation
has derivative bounded away from zero. The transformation to launch
is otherwise fixed compact flow and Cartesian arithmetic. Thus the
outgoing law itself admits polynomial-time random access, including
the precision for rounding. Drawing one uniform index uses `18 log₂ N`
fair bits; the theorem counts the entire grid without random sampling.

**Buffer and distinctness.** The ideal launch map has bounded
derivative by §2 and fixed compact transversality. Conversely recover
the center data, nearby first crossing time and the first outward
`S` section by bounded-time flow. These crossings are unique in
the chart: at the axial references the axial coordinate is strictly
increasing up to the section, with a uniform positive minimum speed
on this compact segment. The same holds on the small neighborhoods;
the radius is strictly increasing near `S` and stays below `S` on
the earlier compact part. The inverse to `q` is uniformly Lipschitz
using circular distances; recovering `λ` costs at most `C H` by §2.
Uniform local radii follow by the same compact argument on the
enlarged family (use the unscaled `w` coordinate). Hence distinct
corners are separated by at least `c/(NH)` in launch space, including
across an angle seam. The rounding in §1 is much smaller.

Choose `k` larger than the fixed exponent needed in §6 with slack.
Every point of `S₀` transfers to the lower grid corner of its cell
**and** to the rounded launch there, since `O(1/N)` launch error
times the sensitivity bound tends uniformly to zero. Apply this
to the fixed compact extension with the signs of §4; the incoming
target rectangle can include its boundary because the margins are
strict there too. For the whole grid use just the uniform two-passage
bound. The same argument works for every choice of the seven extra
coordinates. Thus the count in §5 survives as `≥N^18/100` distinct
rational launches. No lattice discrepancy estimate for a rapidly
winding strip is assumed.

**Prediction and verification.** From the launch, take relative
coordinates, find the outward `S` crossing, use §6 until the inward
band, then find the second central crossing. Take a lower time bound
`L` for its clock and an upper bound `U` for the clock a fixed
rational time later as in §4. Use clock error below a fixed constant.
Require an inside reading at the central crossing, the strict signs
and `r>3` at the later reading, initial `D<3`, ordered positive
clocks and `U≤2L`. The **readings** can be at implicit times: the
inequalities required are `L≤t_inside<t_guard≤U`, not that `L,U`
equal those times. The pinned tidal implication gives `D(t)≥r(t)>3`
from the guard onwards, ordinary continuation, a bounded pair with
positive floor and both outer distances tending to infinity. Taking
the maximum of the closed visits gives `L≤τ₃<U`. The bounded extra
time and `Θ(H^(3/2))` clock guarantee the ratio test eventually.

For a finite certificate record the dyadic starts, scales, integer
counts, working precisions, time brackets and enclosures. A verifier
can simply recompute the tables, errors and comparisons. Check the
compact chart bounds with slack at each start, the displacement
budget for the chosen power, and propagate an error radius by the
uniform block Lipschitz factor plus tail and arithmetic errors.
The disk and one-period tubes prove ordinary continuation throughout
the block. Use the short-step bounds and transverse signs for local
flow and clock brackets. The fixed constants for these checks may
be conservative rational bounds on the enlarged boxes; they do not
require proving the sampling theorem for each certificate. Failure
of any guard gives no report. In particular this procedure does not
accept based on an assertion of family membership.

One can cap the procedure from the rational length alone: on the
family it is `Θ(log H)`. Use a sufficiently large fixed multiple
of this length for the block cap and Taylor order (including the
clock and error reserve), polynomial caps for arithmetic and
bisections, and abstain on exhaustion. Fixed compact searches can
use overlapping time boxes of constant size and refine only the
transverse bracket. The successful inputs have uniform slack in
all these checks. There is no exponential search over guesses of
return time, no count supplied by the generator, and no cost
proportional to the `Θ(H^(3/2))` binary revolutions.

## 8. Proof boundary and next question

`lake build` and `lake env lean Play.lean` at the root check
[ReturnStrip](../ThreeBody/ReturnStrip.lean):

* `turn_disk`, `block_add`, `power_tail`: confinement, holomorphic
  dependence, composition and the uniform Taylor tail for the true
  power given a small holomorphic displacement;
* `patch_grid`, `one_percent`: the Jacobian area inequality and
  exact mesh fraction from coverage, derivative bound and buffer.

The Newtonian hypotheses of these reductions, the power-table
algorithm and bit bounds, and their connection to the
[v1 tail](../foundation/WindowTail.lean) are paper arguments.
The five audited results use only `propext`, `Classical.choice` and
`Quot.sound`. There is no end-to-end Lean discovery theorem here.

The argument singles out what is needed for a longer chain. The
block method prices one high flight logarithmically, and the volume
argument spends a fixed fraction for **one** prescribed returning
patch. Iterating a lower fraction for individual flights does not
even prove the next conditional fraction. Can one control the
joint launch measure and the product of sensitivities for an
unbounded number of such returns at polynomial cost in log horizon?
