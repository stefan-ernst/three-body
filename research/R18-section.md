# R18 v6 · Exceptional incoming parabolic states

[Question and law](R18-counts.md#4-r18-p--a-null-set-on-an-incoming-section) · [Prior work](../PRIOR_WORK.md#tb-84--exceptional-sets-on-the-incoming-parabolic-graph) · [Lean reductions](../ThreeBody/ParabolicSection.lean)

**TB-84, 18 December 2026. Paper theorem.** Use the spatial problem,
positive masses, `G=1`, negative internal energy and the **ten** dimensional
incoming graph measure of v5, with all three choices of binary. Apart
from null sets, remember the limiting incoming Kepler ellipse (including
energy, orientation and sense of motion), outer direction and outer
specific angular momentum. These **nine** coordinates form the base.
The forgotten coordinate is a circle: binary phase in physical time.
This is an asymptotic phase, not the phase of an osculating ellipse
at an arbitrary finite distance.

For the full chart exhaustion in R18-P, almost-everywhere ordinary
strict escape is equivalent to the conjunction of:

* **R18-T (trapping).** The incoming states with an ordinary complete
  future which is bounded or oscillatory have measure zero.
* **R18-D (density).** In every nonempty open set of bases **some**
  base has **one** phase with ordinary strict escape.

In particular:

1. Finite collisions and positive-speed escape with zero limiting
   binary angular momentum cost zero on the incoming graph.
2. Positive mass of parabolic-to-parabolic passages would force an
   open family of **whole phase circles** going to parabolic ends,
   allowing isolated binary regularization in this continuation
   statement only. On these circles the outgoing ellipse, direction
   and outer angular momentum are independent of phase, and the
   incoming and outgoing binary periods agree.
3. For the v4 masses `(ε,1,1)` a change between a heavy-heavy and
   a light-heavy binary on such a passage is therefore null. An
   interchange of the two identical heavy masses is not excluded.
   In any open base region with a strict witness on each circle,
   **only R18-T** remains there, even on the other phases.

Neither T nor D is assumed in 1–3. The two conditions are open
questions globally. Together they give the [v5 conclusion](R18-counts.md#44-what-the-reduction-buys):
conditional certification tending to one for some unbounded minimum
return count. This note changes neither the sampling law nor the
denominator. There is no rate for that minimum or new point-grid
estimate here.

## 1. Which dimension to count

Work modulo translations and boosts, with labels retained. In each
Jacobi ordering let `x,y` be the inner and outer vectors, `μ,ν` their
reduced masses, `m` total mass, `r=|y|`, `d=y/r`, `J=y×ẏ`. On `r=R`
inward, drop `w=|ẏ|²/2−m/R`. On the incoming parabolic graph this
leaves exactly `ξ=(x,ẋ,d,J)` with measure `dx dẋ dΩ d²J`.
Smooth local coordinates have positive smooth density. In particular
**any** countable collection of smooth images of dimension at most
nine projected to these coordinates is null. There is no need for
transversality to the parabolic graph. Dropping `w` from an arbitrary
eleven-dimensional crossing-null set would not work.

The set of zero total angular momentum is null: at given inner state
and `d` at most one `J` solves `μ x×ẋ + ν J = 0`. By
[Sundman's theorem](https://doi.org/10.1007/BF02422379), at nonzero
total angular momentum the binary-regularized solution continues for
every finite time. See the pin's [spatial continuation](../foundation/three-body-lean/docs/drafts/spatial_certificate_continuation.md).
We use this fact for *limits of passages*. An actual finite collision
is a failure for ordinary prediction.

For a first binary collision, use a local Kustaanheimo–Stiefel (KS)
lift `x=Q(u)` as in [Zhao §3](https://arxiv.org/pdf/1308.2484) and
[AA9](../foundation/three-body-lean/docs/drafts/fast_forecast.md).
At `u=0` the regular velocity has fixed nonzero length, with a free
circle gauge. Its quotient contributes two parameters; add the inner
energy (one) and outer state (six). The gauge constraint is automatic
there. From these **nine** data go backwards to the specified transverse
ordinary crossing and drop `w`. The section fixes the time, not a
tenth parameter. Local maps are analytic by regularized flow and the
implicit function theorem, including when the colliding pair differs
from the incoming pair. Use countably many charts: the parameters
together with a possible hitting time form a second-countable space,
and each transverse hit is locally a graph. This is the section version
of the spatial collision count in [Saari](https://doi.org/10.1090/S0002-9947-1971-0295648-8).

On a complete future the negative-energy alternatives follow from
[AI1](../foundation/three-body-lean/docs/drafts/final_motions.md):
far away one pair is bounded and fixed, with negative inner energy,
bounded `J` and `−C/r² ≤ r̈ ≤ −c/r²`. Either the motion is bounded,
returns from unbounded excursions (oscillatory), or goes to infinity
with limiting radial speed positive or zero. For positive speed the
outer velocity has a limit, inner energy tends to a strictly negative
number and inner torque is integrable. If the limiting inner spin is
nonzero, all [six strict comparisons](../foundation/three-body-lean/ThreeBody/SpaceFlyoutEquivalence.lean)
eventually hold: binding, spin and radial speed have positive floors,
binary size stays bounded and `r→∞`. This also gives `r>3`. Conversely
the guard implies permanent positive-speed escape. It remains to
count the zero-spin and parabolic ends.

## 2. Analytic tail charts including radial binaries

Here are details of the regularity needed below. A Lipschitz graph
as in v5 alone would not justify the analytic zero-set argument.
Use compact ranges of strictly negative inner energy `h` (including
the reduced mass), and local charts at ordinary binary states away
from `x=0`. Estimate the **whole** subsequent tail in lifted variables,
without an inner gap assumption there. Outward time is used; reverse
velocities for an incoming tail.

Use [BW1](../foundation/three-body-lean/docs/drafts/family_positions.md):
with `ω=√(−h/(2μ))`, oscillator angle `θ` starting at zero,
`u=A₁ cos θ+A₂ sin θ`, `z=−A₁ sin θ+A₂ cos θ`, and
`dt/dθ=g=|u|²/ω`. Here `z` is regular velocity divided by `ω`.
Write `a=(A₁,A₂,h)`. Then

```
a' = F(a,θ,r,d) = O(r⁻³),       ÿ = −m d/r² + Q₁,   Q₁ = O(r⁻⁴).
```

Indeed the difference of exterior accelerations on the pair is
`O(r⁻³)` and the outer dipole cancels. The formulas are analytic in
fixed small complex tubes, with the same bounds for derivatives in
`a,d,log r` (squares extended bilinearly, branches from real data).
`g` and its derivatives in `a` are bounded. For frozen `a` the mean
of `g` is strictly positive uniformly by the lift energy equation.
These are real-angle estimates: no complex angle growing with time.

### 2.1. Positive speed

At sufficiently late `R`, localize to outward radial speed bounded
below and velocity bounded above. On a fixed small complex enlargement
of the initial inner state and outer velocity one has `|y| ≍ R+θ`,
with exterior squared gaps in a sector about the positive axis.
Indeed freeze `a,ẏ` at entrance, integrate `g` over full cycles with
bounded partial-cycle errors, and project `y` onto the initial real
outward direction. A small tube around the frozen data preserves a
positive mean projected increment and an arbitrarily small relative
imaginary part. In this tube integrated changes of `a,ẏ` are
`O(R⁻²),O(R⁻¹)` respectively, closing it by continuation. This is
the argument of BW2 with a fixed speed floor.

Thus `a∞=a(0)+O(R⁻²)` analytically, also in first derivatives on
smaller boxes by Cauchy's estimate. At angle zero the limiting
amplitudes give an ordinary Kepler state close in `C¹` to the input
inner state. The Kepler constraints pass to the limit by taking
angles `2πj`; its spin is the limiting spin since unforced rotation
preserves spin. Hence this map of six inner variables, holding
`d,ẏ` fixed, is locally invertible. Zero spin at a nonzero position
means momentum parallel to position, of codimension two. On this
eleven-dimensional outgoing section it costs **two** dimensions.

These charts cover even a radial limiting binary: the limiting
oscillator has nonzero amplitude and one can take arbitrarily late
crossings with `|x|` bounded below, using rational radii in ordinary
open intervals. For uniformity exhaust speed and energy by compacts
and impose a fixed positive lower bound at the chosen crossing before
increasing `R`. Pull the resulting nine-parameter charts back to
the initial section by finite flow as in §1. This proves nullity,
not impossibility of zero limiting spin.

### 2.2. Parabolic speed

Now localize also to bounded `J`. For a parabolic end, AI1 gives
`ṙ ≍ r⁻¹/²` by integration to infinity, so work gives `w=O(r⁻³)`
and `r ≍ (R^(3/2)+θ)^(2/3)` by the clock estimate. To justify the
latter without assuming convergence of the oscillator, first use
`dt/dθ` bounded and the energy constraint at each cycle start;
`a` changes by `O(r⁻³)` per cycle, so the integrated clock has a
uniform positive lower bound per cycle. Conversely the following
terminal-value construction gives an analytic graph for exactly
these ends.

Put `B=(R^(3/2)+θ)^(2/3)`, `l=r^(3/2)` and
`v=√(2m+2rw−J·J/r)`. Use the outward branch. Prescribe the initial
inner state, `d,J` and `r=R`. The integral equations integrate
the first four rows from zero and the last from infinity:

```
a' = F,                       l' = (3/2) g v,
d' = g (J×d)/r²,              J' = g r d×Q₁,
w' = g Q₁·(v d/√r + J×d/r),  w(∞) = 0.                         (1)
```

For clarity, the contraction is on the unbounded half-line. Center
`a,d,J` at initial values, `w` at zero, and `l` at
`R^(3/2)+(3/2)√(2m) ∫₀^θ g(a(0),s) ds`, comparable to `B^(3/2)`.
Use continuous functions, with sup norms `X` for the first three
centered entries together, `Y` for the `l` deviation divided by
`B^(3/2)`, and `Z` for `B³ w`. For differences of inputs the integral
operator satisfies, in these norms,

```
Xnew ≤ C R⁻¹/² (X+Y)
Ynew ≤ C (X + R⁻¹ Y + R⁻² Z)
Znew ≤ C (X + Y + R⁻² Z).
```

Indeed the first row of bounds integrates at worst `B⁻²`, the second
uses `δv=O(R⁻¹(X+Y)+R⁻²Z)`, and the last integrates `B^(−9/2)`
from `θ` to infinity. Work with `X,Y` small and `Z` bounded by a
large constant; the constants can be taken independent of that
bound once `R` is sufficiently large relative to it, since `rw`
is then small. The center errors are respectively `O(R⁻¹/²)`,
`O(R⁻¹)`, `O(1)`. In `max(X,δY,δ²Z)` take `δ` small, then `R`
large; this gives contraction on a closed ball of radius `Kδ²`
with `K` first fixed large enough for the center error. The ball
lies inside the tubes. Iteration with complex initial parameters
on smaller boxes gives a holomorphic limit by uniform convergence;
one can use the raw analytic field off the constraints. On real
physical data (1) preserves the constraints by the Jacobi and KS
equations. Any actual parabolic tail starting sufficiently far out
lies in this ball by the preceding work estimate and integration
of (1), increasing `K` first if needed. This identifies the graph
with v5's graph on its domain.

In particular, uniformly with first derivatives in entrance charts,

```
a−a∞, J−J∞ = O(B^(−3/2)),       d−d∞ = O(B⁻¹/²),     w = O(B⁻³).
```

The assertions follow by tail integration and Cauchy estimates.
They already exclude zero limiting spin and circular limiting
binaries up to null sets: at angle zero `a∞` gives a near-identity
Kepler state as in §2.1, now with `d,J` held fixed. Radial and
circular each impose two conditions (for circular, zero radial
speed and the Kepler circular speed). Project back as in §1.

### 2.3. The physical binary phase

For a nonradial limit we need the *clock* as well. Set

```
c = ∫₀^∞ [g(a(s),s)−g(a∞,s)] ds .
```

This converges analytically and is `O(R^(−3/2))`, with first
derivatives. In fact `h−h∞=O(B⁻³)` by conservation of energy,
`E=h+νw+O(r⁻³)`, and the lift relation fixes
`|A₁|²+|A₂|²` as a function of `h` alone. Thus the mean coefficient
of the clock difference is `O(B⁻³)`. The two double-frequency
coefficients are `O(B^(−3/2))` with derivatives in angle `O(B⁻³)`;
integrate those modes by parts. The constraints and energy identities
extend to the complexification of physical entrance charts. This
cancellation matters: integrating the absolute amplitude error
alone would give a logarithm.

Take the Kepler state of `a∞` at angle zero and flow it for time
`−c`; call the result `b`. Then the true inner state at physical
time `t` from the crossing is asymptotic to `Φ^K_t b`. For incoming
ends reverse the construction, including reversing the final
velocity. In both cases `b` is the asymptotic binary at the **time
of the section**, with physical forward velocity. Its energy is `E`.
The map

```
                  ξ ↦ (b,d∞,J∞)                                  (2)
```

is analytic and `C¹` close to identity on every compact nonradial
range as `R` increases. It supplies actual coordinates around entire
phase circles: take compact target circles in a slightly enlarged
ordinary domain, use the local inverse on fixed small balls by
`C¹` closeness, and `C⁰` closeness to preclude two distant preimages.
The inverse covers the smaller compact by the same ball argument.
In particular a chosen compact family of ellipses gives a uniform
gap at all phases in the high tail. For two different section
radii the base is identical: changing the time origin just flows
`b` along its Kepler ellipse. This follows also from uniqueness of
the asymptotic binary at fixed energy, since two such Kepler motions
have a common period. The coordinate construction gives both signs
and every ordering. We may enlarge either radius to work in these
charts, using ordinary finite section transport on a nonradial tail.

## 3. Positive mass would imply open coincidence

Restrict first to ordinary doubly parabolic trajectories with
nonzero total angular momentum and nonradial noncircular limits.
The omissions are null by §§1–2. Choose sufficiently high transverse
entrance and departure sections, and a particular finite passage
between them. Locally its outgoing `w` minus the outgoing graph
value is a real analytic function of the ten incoming coordinates.
Use countably many convex open chart pieces, allowing all passage
times and all orderings as in §1. By the analytic zero-set theorem
([Mityagin](https://arxiv.org/pdf/1512.07276)), on each piece either
the zero set is null or the function vanishes identically. This is
an assertion about **one finite passage**. A different passage may
have a different zero set.

In the latter case the section diffeomorphism takes an open piece
of one parabolic graph onto an open piece of the other. Shrink to
the nondegenerate ranges above. We next show that these coincidences
cannot occupy just short arcs in incoming phase.

## 4. The characteristic and the time of flight

Use canonical internal positions and momenta `q,p`, and the one-form

```
β = p·dq − 2 d(q·p).
```

By homogeneity `β(X_H)=−2H`, since `(q·p)̇=2K+V` for signed
potential `V`. Also `ι_X dβ=−dH`. Hence on a fixed energy `E` the
flow preserves the restricted form and a section map `F` of signed
flight time `t` satisfies

```
                 F*β = β − 2E dt.                               (3)
```

This holds for analytic section passages through isolated regularized
binaries as well. The finite passage and clock between ordinary
transverse sections are analytic in the KS charts (join finitely
many ordinary and regular steps). Use continuity from ordinary
nearby passages on the **ambient** fixed-energy section: the collision
count in §1 loses one more parameter when energy is fixed, since
at collision the inner energy is determined by the outer data and
`E`. Thus those passages are dense. Equivalently apply (3) before
restricting energy, on tangent vectors annihilating `dH`.

On either parabolic section, in coordinates (2) at fixed `E`,
the restricted form is exactly

```
       β_K(b) + ν (J∞ × d∞)·d(d∞),                               (4)
```

where `β_K` uses the inner canonical variables. To check this take
the endpoint at a common large **oscillator angle** in (3), so
its physical time varies. On the fixed-energy family the inner
endpoint agrees with `Φ^K_t b` up to an error tending to zero in
`C¹`: use §2.3 at that angle, noting that the growing linear term
in the Kepler clock has constant coefficient at fixed energy.
In particular `dt` along the section is bounded there. Applying (3)
also to Kepler cancels `−2E dt`. For the exterior, writing `u_r=ṙ`,
the radial terms divided by `ν` are

```
 u_r dr − 2 d(r u_r),       r u_r = ±√(2mr + 2r²w − |J|²).
```

The leading `dr` terms cancel. The remainder tends to zero since
`dr=O(r)`, `dw=O(r⁻³)`, `dJ=O(1)` at fixed angle; the angular term
converges to that in (4). This proves (4) also for signed backward
passages.

The exterior derivative of (4) has a **one-dimensional kernel**:
the outer term is the canonical cotangent form's primitive on the
sphere in invertible momentum coordinates, and the inner symplectic
form on the regular Kepler energy level has kernel the Kepler flow.
Consequently an open coincidence, by differentiating (3) at fixed
energy, takes binary phase arcs to binary phase arcs, with all
outgoing base data constant on an arc. Use increasing Kepler time
`s` on the incoming circle and lift the outgoing phase to time `f(s)`.
If `D(s)` is the passage duration, evaluating (3) on the phase
direction gives, since `E≠0`,

```
              f(s)−f(a) = s−a + D(s)−D(a).                      (5)
```

The symplectic kernel alone would not bound the flight duration.

## 5. Closing the circle

Fix a point of open coincidence. Use two fixed radii sufficiently
large for whole circles on the two bases, moving the initial
passage endpoints if necessary. Continue the open-coincidence germ
in incoming phase, allowing KS passages. Let `P,Q` be the respective
binary periods. On any continued interval shorter than `P`, no
two outgoing phases can agree modulo `Q`. Indeed (2) gives the
same outgoing section state in that case, hence by uniqueness the
same trajectory and same original incoming section state. Its
inward crossing with a monotone parabolic past is unique. Likewise
there is only one outward crossing with a monotone parabolic future.
These statements concern the chosen high radii and orderings.

Thus `|f(s)−f(a)|<Q` for `|s−a|<P` on the interval, by the intermediate
value theorem. By (5) the time to the prescribed outgoing section
stays bounded. At a putative endpoint take a subsequence of times
and outgoing phases converging in a compact interval and circle.
The limiting incoming state has the same nonzero total angular
momentum (a function of the base). Sundman continuation and continuous
dependence through isolated binaries give the limiting finite
passage: on any compact time interval there are finitely many
events, and the strictly increasing continuous KS clocks have
continuously varying inverses. The limiting outgoing point is
ordinary and transverse by the uniform chart at that end. One
can use radii so large that the two endpoint sets are disjoint
(different far pairs, or opposite radial signs).

In a neighborhood of this passage the analytic graph difference
vanishes on an open subset: use a nearby continued germ in the
same transverse hitting-time chart. It therefore vanishes on the
whole smaller connected neighborhood. This continues the germ
past the endpoint, including at one full turn by the same uniform
bound. This argument rules out loss of the branch through an
unbounded waiting time, even if the intervening orbits have close
encounters.

After one turn the incoming state and duration repeat. Equation
(5) gives `f(a+P)−f(a)=P`, a positive multiple of `Q`. A shorter
`Q` would repeat the outgoing state strictly inside the turn.
Hence `P=Q`, and the map covers the whole outgoing circle once.
For binary masses `m_i,m_j`, at common energy `E` the period is

```
   2π (m_i m_j / (−2E))^(3/2) / √(m_i+m_j).
```

Its strict increase in either mass proves the exchange exclusion.
The argument applies to each base in the open projection of the
coincidence, using local phase trivializations. Allowing KS here
does not label any collision a prediction success.

## 6. What remains

If T and D hold, no open coincidence is possible by §5. All other
failures are null by §§1–3 and T. Conversely almost-everywhere
strict escape implies T, and every open set of bases supports an
open set of section states of positive measure by (2), giving D.
One may omit zero total momentum and limiting circles of eccentricity
zero when testing density. The base condition concerns all phases
over the open set, even if the initial local chart saw only an arc.

There are nonempty regions where the density test is already met.
For the heavy-heavy pair use [v3 (1)](R18-chain.md#1-sections-and-the-central-crossing)
and openness. For unequal inner masses the planar mixed motions
of [Guardia et al., Theorem 1.3](https://arxiv.org/pdf/2207.14351)
include parabolic past and hyperbolic future with a near-circular
binary; a finite strict witness persists in the spatial graph.
An open patch from either construction does not prove density.
For T the issue is recurrence on the **incoming graph**. The
disjoint-volume argument of v4 controls ambient launches, and
no invariant finite volume on the forward images of this particular
ten-dimensional graph has been established.

**Checks.** [ParabolicSection.lean](../ThreeBody/ParabolicSection.lean)
proves `thin` (countable differentiable images), `sheet` (analytic
null alternative by lines and Fubini), `obstruction` (a positive
excess over trapping forces an open base obstruction given the
saturation input), `arc`, `period_le` and `circle` (bounded duration,
continuation and period equality given the clock and passage hypotheses).
The KS estimates, geometry of the sections, verification of the
dynamical hypotheses and Newtonian application are paper arguments. Root commands:
`lake build` and `lake env lean Play.lean`.
