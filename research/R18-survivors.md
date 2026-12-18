# R18 v4 · A fixed scattering law and all late visits

[Event](R18.md) · [Flight algorithm](R18-strip.md) · [Axial sections](R18-chain.md) · [Comparison](../PRIOR_WORK.md#tb-81--physical-time-survivors-without-an-itinerary) · [Lean](../ThreeBody/Survivor.lean)

**TB-81, 18 December 2026. Paper theorem.** There are fixed positive
rational masses `(ε,1,1)`, gravity 1, diameter threshold **3** and a
fixed uniform spatial launch law `P` on a finite union of rational
boxes of positive volume. It is an incoming scattering ensemble:
`D(0)<3`, the internal energy is strictly negative and in the distant
**past** the third body is outside and escaping in reverse time.
There is no condition on future encounters, their phases or their
durations in the law.

Let `A(T)` mean that at **some** physical time `t≥T` an ordinary
solution from launch has `D(t)≤3`. Include even a tangency, an
unending sequence of returns or a visit followed by a collision.
On the escaping futures of [v1](R18.md) this is `τ₃≥T`. Let `G(T)`
denote launches for which the algorithm below certifies such a
visit and a rational bracket `T≤L≤τ₃<U≤2L`, ordinary continuation,
and escape with a separated bounded pair. For all large integer `T`,

```
c T^(-2/3) ≤ P(G(T)) ≤ P(A(T)) ≤ C T^(-2/3),          0 < c ≤ C < ∞.
```

Thus **at least `c/C` of all physical-time survivors** under this
law admit fast discovery. The constants do not depend on `T`; they
are not fitted percentages. This is a two-sided order estimate, not
an asymptotic equivalent or a density estimate. Neither independence
of phases nor an assumption that one long excursion dominates the
tail is used. The lower bound uses one such excursion. The upper
bound counts **all** histories.

In particular `P(qualifying escape and τ₃≥T)` has the same order:
this event lies between `G(T)` and `A(T)`. Thus restricting the
denominator to the v1 domain can only improve the conditional bound.

One can also require at least `k` returns separated by departures
outside diameter 4, for **any fixed** `k≥1`, in both events, with
the same law and constants allowed to depend on `k` (§6).
This does not give a uniform rate as `k→∞`.

The algorithm reads a dyadic box containing the launch to `O(log T)`
bits per coordinate, and uses `poly(log T)` bit operations including
verification. It certifies the **whole box**, in particular its
exact rational representative. Section 7 specifies the discrete
denominators and the distinction between predicting a given survivor
and obtaining one by rejection sampling.

## 1. Packing the entire survivor set

Work first with the twelve relative position and velocity coordinates
in any fixed Jacobi ordering. Linear changes of ordering have constant
Jacobian. Ignore free center motion. The following upper bound works
for any compact launch region `B` avoiding collisions, with

```
D(0)<3,   −E₂ ≤ internal energy ≤ −E₁ < 0,   |total internal spin| ≤ J₀,
D(−t)>3 for all t≥Δ on an ordinary past,   Δ a fixed positive integer.
```

Use a bounded density. Section 5 constructs such a region containing
the lower-bound family. At times `0,Δ,…,(N−1)Δ`, `N=floor(T/Δ)`,
the transported copies of `B∩A(T)` are **disjoint**. If the copy at
`i` of `x` equals the copy at `j>i` of `y`, uniqueness gives
`y=flow_{−(j−i)Δ}(x)`, impossible inside diameter 3. Each copy has
the same relative volume by zero divergence of the Newton field.
Only ordinary arcs through the sampled time enter. The event is
measurable: take a countable union over rational end dates `b>T`
of the open ordinary domains through `b` restricted by
`min_[T,b] D≤3`, a relatively closed condition. An ordinary
endpoint extends slightly. The fixed-time maps on their ordinary
domains are diffeomorphisms onto open images.

It remains to fit these `N` copies into volume `O(T^(1/3))`.
This is the step that changes a dwell-volume identity into a tail
bound. It is not enough to use the unrestricted volume out to the
largest reached distance.

**Core.** In bounded relative position space write `U` for the
positive Newton potential. At fixed positions the six velocities
lie in a kinetic energy shell `[U−E₂,U−E₁]` clipped at zero.
Its volume is bounded by `C(1+U²)`: the sublevel volume is a
constant times the cube of the kinetic energy. The singularity is
integrable, since `U²≤C∑ |x_i−x_j|⁻²` and each three-dimensional
gap can be used as a linear coordinate. This includes close binaries
and simultaneous small gaps. A ball up to the maximum kinetic energy
instead of the shell would not give this argument.

**Far field.** Follow [the pin's AI1](../foundation/three-body-lean/docs/drafts/final_motions.md).
Negative energy forces a pair gap `|x|≤l` for a fixed `l`. Far out
it is unique. Let `y` be the Jacobi vector from that pair to the
other body, `s=|y|`, `u=ṡ`. Above a fixed large radius the pair
cannot switch, and its internal Kepler energy is negative (the
exterior potential is less than `E₁/2`). Thus `|ẋ|≤C/√|x|`,
so the inner spin is bounded. Subtract it from total spin to get
`|y×ẏ|≤C`. The inverse-square force and centrifugal term give

```
−C₁/s² ≤ s̈ ≤ −c₁/s² < 0,                  |ẏ_perp| ≤ C/s.
```

Every high arc containing one of the sampled states started inside
and **must come down** before the promised visit. Integrate from
its maximum `K` on either side: `u²≤2C₁(1/s−1/K)`. On the outward
leg integrate `ṡ≤C/√s` from the fixed cutoff. On the inward leg
the maximum has already been reached. Hence at the sampled dates

```
s≤C(1+T)^(2/3),                         |u|≤C/√s.
```

For each ordering, the inner variables occupy bounded volume
(`∫₀ˡ r² r^(-3/2) dr<∞`). In the outer variables the two-dimensional
transverse disk cancels the area factor from the position sphere:

```
volume ≤ C ∫^{C(1+T)^(2/3)} s² · s⁻² · s^(-1/2) ds ≤ C' (1+T)^(1/3).
```

Sum the three orderings and the core. Divide by `N` to get the upper
bound. This argument permits arbitrarily many visits, changes of
binary, and arbitrary sensitivity on the intervening compact arcs.
It needs neither almost-sure escape nor a uniform collision margin.
[Survivor.packing](../ThreeBody/Survivor.lean) proves the finite
measure implication, and `rates` gives the exponent and conditional
ratio at cubic sample counts.

## 2. Reference passages and choice of law

Use the fixed masses and the axial reference of
[v3 §§1–2](R18-chain.md). In the equal-base ordering put `x` equal
to the base difference, `y` from its midpoint to the third body,
`m=2+ε`, `s=|y|`, `J=y×ẏ`. The base Kepler parameter is 2, and
`a,e,θ` denote its osculating semimajor axis, eccentricity and mean
anomaly. The reference asymptotic elements are `a=2,e=e₀>0` and
the normal is vertical. Use a large fixed section `S₀` of v3.

On the incoming parabolic graph at `S₀` choose a closed phase interval
strictly inside the favorable arc of v3 (1), with nonempty interior.
There is a transverse central passage, then after a bounded time the
six strict escape signs and `s>3`, uniformly. The construction uses
the signed work integral in [v2 §4](R18-strip.md) and continues a
finite strict inequality to positive mass. On the outgoing graph
choose the corresponding interval by time reversal: mean anomaly
changes sign, and a reflection restores the normal. Both choices
allow all azimuths of the base.

Follow the latter outgoing parabolic states backwards to a short
fixed interval of times **just before** their central crossing.
Choose this interval of length `b>0` sufficiently short that `D<3`
and the two outer distances are below `3/2`. These are reference
launches. They have a uniform strict **backward** escape test at
a fixed time `−Δ`: increase the integer `Δ` if necessary, since
on the reference escaping past the radial speed has a positive
floor, the binary is elliptic with nonzero angular momentum and
the six signs hold eventually with slack. Equivalently retain the
earlier strict guard and use its tail. These statements hold on
a compact neighborhood by ordinary continuous dependence and the
[tidal implication](../foundation/WindowTail.lean).

Fix once and for all a finite union `B` of equal-size dyadic
relative-coordinate cubes with disjoint interiors, covering these
reference launches in its interior, with closures in that neighborhood.
Take **uniform volume** on `B`, optionally times a fixed six-dimensional
center position and velocity cube. This is an ordinary full-dimensional
spatial law in Cartesian data by a fixed rational linear transformation.
No curve or energy surface has positive sampling mass. One may, for
example, take a sufficiently fine mesh and retain all cubes meeting a
small fixed closed neighborhood of the compact reference set. Only
the past guard and initial bounds are required on the enclosing
region. Enlarging `B` while retaining those properties works too.
The construction of `B` uses no `T`, future word, or selection of
the lifetime of a sampled orbit. The fixed boxes and constants in
this existence theorem are not numerically optimized.

## 3. Two independent endpoint phases from an apocenter

To lower-bound the mass under this fixed law, parameterize a subset
of trajectories at a **maximum** of `s`, writing

```
s=K,     u=0,     y=K d,     ẏ=J×d/K,      |d|=1,   J⊥d.
```

Use an open box of `d` near vertical and small `J` in its tangent
frame. Use elliptic base elements near the asymptotic reference,
with free phase `θ_*` and periapsis angle, and small tilt. All
nonangular widths below can be small **fixed** positive numbers.
The maximum section is only for measuring the successful subset;
neither the launch law nor the prediction algorithm is supplied `K`.

Choose a fixed large `S≥S₀`, and let `K` tend to infinity. Write
`a_*` for the base axis at the maximum, `ω_* = √(2/a_*³)`. On both
half-flights between `S` and `K` one has

```
c(1/s−1/K) ≤ u² ≤ C(1/s−1/K),       |ẏ| ≤ C/√s,
|J(s)−J(K)| ≤ C s^(-3/2),            |a(s)−a_*| ≤ C s⁻³.       (1)
```

For detail, on enlarged compact element and angular-momentum sets
the Jacobi perturbations are `O(ε s⁻³)` in the inner acceleration
and `Q=O(s⁻⁴)` beyond the outer monopole. The second bound uses
the dipole cancellation. Radial concavity gives the first estimate
by integration and costs at most `C r^(3/2)` time per shell `[r,2r]`,
including the turn. Thus the changes of `J` and the non-phase
elements from the apex are `O(s^(-3/2))`, by their `O(s⁻³)` rates;
the direction changes by `O(s^(-1/2))`. These close the compact
bootstrap on both sides for large `S` and force transverse crossings.
For the sharper axis estimate use

```
w=|ẏ|²/2−m/s,     ẇ=ẏ·Q=O(s^(-9/2)),
internal energy = −1/(2a) + (2ε/m)w + O(ε s⁻³).
```

Sum shells and use conservation. Merely integrating the absolute
inner perturbation for `a` would give a logarithmic phase loss.
Instead (1) gives `θ̇=ω_*+O(s⁻³)` and total angular error `O(S^(-3/2))`
relative to a constant-rate clock on either half.

**A common Kepler clock.** Compare with the Kepler orbit of parameter
`m` tangent at this same apex. Put `j=|J(K)|` and let `v` be its
positive radial speed magnitude at level `s`. Since the radial
accelerations at equal radius differ by at most

```
C s⁻⁴ + ||J(s)|²−j²|/s³ ≤ C' s⁻⁴,
```

integration of `d(u²)/ds=2s̈` **from the same zero** gives

```
|u²−v²| ≤ C s⁻² (1/s−1/K).
```

For large `S` both speeds in magnitude exceed `√(1/s−1/K)` since
`m≥2`. The time error is at most

```
C ∫_S^K ds / (s² √(1/s−1/K)) = 2C √(1/S−1/K).
```

The bound goes to zero with the **cut** `S`, uniformly in the
possibly arbitrarily late turn. [Survivor.clock](../ThreeBody/Survivor.lean)
checks the comparison by Cauchy's mean value theorem, allowing a
singular derivative at the endpoint.

Let `P(K,j,S)` denote this Kepler time from `S` to apocenter
(distinct from the launch law `P`). Then, in
the order first outgoing and next incoming,

```
θ_out = θ_* − ω_* P(K,j,S) + O(S^(-1/2)),
θ_in  = θ_* + ω_* P(K,j,S) + O(S^(-1/2)).                     (2)
```

Moreover `P≍K^(3/2)` and `∂_K P≍√K` for fixed `S`, uniformly in
bounded `j`. Indeed the outer ellipse has axis
`A=K/(2−j²/(mK))`, pericenter `p=2A−K`. Subtract from
`π A^(3/2)/√m` the time from `p` to `S`. Since
`v²=m(K−s)(s−p)/(A s²)`, substituting `s=p+z²` gives the latter
as the integral of `2s√(A/(m(K−s)))` from 0 to `√(S−p)`.
It is smooth with bounded first derivative in `1/K` at zero, also
at `j=0` by the same formula. No continuation through a radial
Kepler collision is used.

## 4. Keeping the target arcs when the cut moves

There is a subtle order of choices in (2). The desired end states
are at `S₀`, not at `S`. A shrinking phase target at `S` could
invalidate the clock estimate. We give the transport argument.

On the axial parabolic graph of either sign with fixed internal
energy `−1/4` and spin as in v3, the phase map `θ₀↦θ_S` along
increasing height is a circle diffeomorphism with derivative bounded
above and **away from zero** independently of `S`. In `(θ,w)` the
section determinant is `Ω_S/Ω₀sec` by v3 §1. The derivative of
terminal `w` at a larger height `b` tends to a row
`a=(a_θ,a_w)=a_w(−W',1)` along the graph, with `a_w` between
`.9` and `1.1` by [v3 §2](R18-chain.md), also when starting at `S`.
The chain rule gives `a₀=a_S Dflow`. In the two bases formed by
`(1,W')` and `(0,1)`, the transfer is triangular with bottom-right
entry `a₀,w/a_S,w`. Its top-left entry is therefore bounded above
and below as claimed. The map has degree one by periodicity of
the lifted equations. Thus each prescribed fixed open arc at `S₀`
contains the pullback of an arc at `S` of a fixed positive length.

Use slightly smaller closed arcs in §2. Choose `S` sufficiently large
that the errors in (2) are less than a tenth of the transported
widths. Choose the **ideal** pair of phases in (2) in still smaller
arcs. Then for all sufficiently large `K`, on small fixed open
boxes of apex shape, tilt, direction and `J`, both crossings enter
the required finite-passage neighborhoods at `S₀`.

To justify the last uniformity, otherwise take a sequence of widths
going to zero and `K→∞` violating it, at this **fixed** `S`.
In the axial limit the direction and orbital plane have the required
alignment and `J(S)→0`: the transverse rates vanish on the invariant
axis, and their Lipschitz bounds integrate to `O(S^(-1/2))` as in
v2 §3, in either direction. The limiting energy and spin are those
of v3 since at the apex `w→0`, `a_*→2`, `e_*→e₀`. Take subsequences
of the compact section data. At every larger fixed height the limit
lies on the corresponding upward leg with `w(s)=O(s⁻³)` by (1)
and its work estimate. Hence it lies on the unique parabolic graph
of that sign by v3 §2. Its phase at `S` is in the interior of the
transported target. Finite flow back to `S₀` now contradicts the
failure. This argument permits **fixed positive widths**, not
widths decreasing with the delay.

## 5. The successful volume

Take `H=A₀ T^(2/3)` with `A₀` a sufficiently large fixed constant,
and `H≤K≤2H`. For each fixed choice of other elements, write
`ψ=ω_* P(K,j,S)`. The map

```
(θ_*, ψ) ↦ (θ_*−ψ, θ_*+ψ) mod 2π
```

is onto the two-torus. A product of two angular intervals of fixed
positive widths in `(θ_*,ψ)` fits inside the two ideal target arcs:
halve the sum and difference of their centers and reserve margins.
Over the height band `ψ` increases by `≍H^(3/2)` with derivative
between positive multiples of `√H`. In every complete turn its
chosen interval costs at least its width divided by `C√H` in height.
Discard the two partial turns. Thus acceptable `(K,θ_*)` have
area at least `c₁ H` uniformly in the other coordinates. This is
deterministic coverage, with no averaging hypothesis on a trajectory.

In outer variables the volume element is
`dK dΩ(d) du d²J`: the two transverse factors of `K` cancel. At
`u=0` contraction with the field gives absolute flux density
`|u̇|≍K⁻²` against the other coordinates and inner phase volume.
The inner Kepler element density is positive and bounded on our
compact charts. Consequently the acceptable apex flux is at least
`c₂/H`. Flow these states backwards to the full launch-time
interval of §2. The volume factor is its length `b` times flux:
append the vector field to the section frame, use Liouville, and
note that a variable time shift adds only multiples of that last
column. There is no multiplicity: from the resulting launch the
first high excursion to `S` has just one apex by strict concavity.
The short initial arc stays below `S` until that outward crossing.
The finite return is an inside visit at a time in `[2T,C₃ T]`
by (1)–(2) and the choice of `A₀`; it has a strict forward guard
a fixed time later. Backward escape put the launch in the fixed law.

This proves a successful mass `≥c₂ b/(H vol(B))` before numerical
transfer. All constants are independent of `T`. For example one
may take `c₂` to be the product of a lower density bound for the
other element box times its volume, a lower bound on `K²|u̇|/4`,
the retained phase width and a lower bound on the retained height
fraction. The latter can use `width_ψ min ψ'/(4π max ψ')` on the
band. The upper constant comes from §1 divided by `vol(B)` with
the sampling interval charged. These constants can be very poor.

## 6. Any fixed minimum number of returns

For definiteness count a return by witnesses `D>4` and subsequently
`D≤3`, in alternating chronological order starting inside. Require
the last inside witness to be at or after `T`. Denote the resulting
event with at least `k` pairs by `A_k(T)`. It is contained in `A(T)`.
The same construction even gives `k` such pairs with all the inside
witnesses after `T`.

Keep the launch law and its outgoing target at `S₀` unchanged. On
the incoming graph at `S₀` we need an open interval leading to a
central visit, then `k−1` further returns and a strict guard.
For `k=1` use §2. For larger fixed `k`, use the finite site equations
of [v3 §4](R18-chain.md) for `k−1` sufficiently long **fixed** joins,
now with both first-site coordinates free. Add `L(c₀)=0` at the
first site and replace the terminal row by `R(c_last)=r₀` for a
small fixed `r₀>0`. Here `L,R` are the incoming and outgoing
energy offsets of v3 §1. The limiting site Jacobians are all
invertible. The same maximum-norm contraction works by choosing
`r₀` inside the image slack, then taking the joins sufficiently
long. It produces an incoming parabolic point, not a requirement
on the sampled prefix.

For clarity, a small positive terminal offset really gives a
strict escape. On the outgoing corridor its energy excess over
the parabolic solution at fixed initial phase stays between
`.9r₀` and `1.1r₀` by the radial derivative estimate of v3 §2.
Continue to height `a/r₀` for a small fixed `a`: the corridor
inequality follows by first exit since the parabolic energy is
`O(s⁻³)`. At that height the energy is positive of order `r₀`
and the remaining possible change is `O((r₀/a)³)` by the axial
work bound `|dw/ds|≤Cs⁻⁴`. The speed stays positive and the binary
remains elliptic by the fixed energy and spin equations. Thus the
strict guard holds at a finite time. All the close visits and
departures have slack, so a closed subarc of positive length on the
incoming graph works with a uniform finite extension. The initial
reference and the law in §2 do not depend on this subarc.

Now repeat §§3–5 with that incoming arc, increasing the comparison
cut `S` (not `S₀`) if needed. The resulting mass is `≥c_k T^(-2/3)`.
This use of a finite witness orbit is **only a lower bound** inside
the same fixed distribution. The denominator includes every sequence
of `k` or more returns, including those where elapsed time is spent
almost entirely in the core. The constants, starting horizon and
bounded extension cost need not be uniform in `k`.

## 7. Cost, certificates and rational sampling

**Algorithm.** Use [v2 §§6–7](R18-strip.md) from the initial data.
Find the first outward high section by a bounded compact extension.
Choose scales from the current enclosures, take blocks of order
`s^(3/2)` binary turns in a shell of radius `s`, and stop in an
inward band at a fixed large radius. A block uses the one-period
displacement with a formal scalar multiplier, truncated substitution
by repeated squaring, and an additive physical clock. The
[power tail](../ThreeBody/ReturnStrip.lean) applies on the enlarged
complex balls. No value of the apocenter or the returning phase
is needed. From the inward band search a bounded extension for
inside, outside and guard readings with interval slack. Fixed
subdivision suffices on the compact good extensions of §§2 and 6;
for example use a sufficiently fine rational time mesh in elapsed
time from the band to hit the open witness intervals. Count all
attempts. Outside these tubes and on exhaustion return inconclusive.

Require ordered clock intervals for the counted readings, an inside
reading at time at least `T`, and the six signs with `s>3` later.
Take a lower bound `L` for that last inside clock and an upper bound
`U` for the guard clock, and require `T≤L≤U≤2L`. The v1 implication
gives `L≤τ₃<U` on every accepted input. On the lower-bound family
the inside clock is at least `2T` up to bounded errors and the gap
to the guard is bounded, so these checks succeed for large `T`.
All enclosures can be recomputed from rational data, with rational
upper bounds on the analytic errors.

The shell count in §3 gives `O(log T)` blocks. The enlarged-ball
stability estimate in v2 §6 bounds the product of state error factors,
the reciprocal starting tube radius and the absolute clock loss by
fixed powers of `T`. Fixed compact pieces cost constant factors.
Hence a launch enclosure of diameter at most `T^(-d)` for sufficiently
large fixed `d`, and `O(log T)` target bits per block, retain strict
margin on the whole good set. Internal table bits, construction and
rechecking are polynomial in `log T`. The conclusion is an algorithmic
bound with fixed constants, not an implemented numerical predictor.
The horizon sets the budget and the survivor test only. For discovery
without a supplied horizon, try doubling budgets in the date scale,
omitting `T≤L`; summing through the first sufficient scale still costs
`poly(log T)`. An earlier sound bracket is already valid.

**Four different sampling statements.**

1. For an exact draw under `P`, read a dyadic cell with `O(log T)`
   bits per coordinate. Run the verifier on the entire closed cell.
   Every cell meeting the good family passes after the stated
   precision increase, including its rational center. The probability
   of success **given** `A_k(T)` is at least `c_k/C`. There is no
   test of `A_k(T)` used to generate the draw or to guide the algorithm.
2. For exact rational inputs, subdivide all equal cubes equally and
   take one rational center per cell. Call a cell a robust survivor
   if **all** its launches belong to `A_k(T)`, independently of any
   algorithm. Its total count divided by grid size is at most
   `C T^(-2/3)` by §1. The accepted cells are robust survivors
   and have fraction at least `c_k T^(-2/3)` by the previous paragraph.
   This gives the same conditional guarantee on robust cells at
   logarithmic coordinate length. A uniform index takes `O(log T)`
   random bits in expectation (a fixed finite cube choice and uniform
   dyadic digits). The inverse Jacobi transformation is rational.
3. For **pointwise** survivors on rational center grids we also get
   the conditional bound up to a constant in the fine-mesh limit
   for each fixed `T`. Indeed, take the closure of `B∩A(T)` and
   discard launches singular through the last sample date of §1.
   These form a null set by the three-body collision alternative
   and [Fleischer–Knauf, Thm 2.5](https://arxiv.org/pdf/1802.08564)
   integrated in energy. On the rest, all sampled maps are continuous
   and all their images lie in the closure of the bounding region
   of §1. Its volume bound is unchanged: use closed inequalities
   away from zero gaps and add the zero-gap null sets. The same
   packing proof bounds the volume of the closure. Weak convergence
   on this fixed closed set bounds the limsup of the pointwise
   survivor fraction. The lower bound already holds for all fine
   grids. This argument gives **no logarithmic mesh threshold** for
   the raw pointwise upper bound. It would be invalid simply to apply
   Liouville volume to a discrete set.
4. The work above is per launch. For independent unconditional draws
   the success probability is `Θ_k(T^(-2/3))`, so waiting for one
   certified example by rejection takes `Θ_k(T^(2/3))` draws in
   expectation. There is no claim of a polynomial-in-log-time
   rejection sampler for the conditional law.

## 8. Checks and remaining question

`lake build` and `lake env lean Play.lean` at the root check
[Survivor](../ThreeBody/Survivor.lean): disjoint-image packing,
conversion to a conditional fraction, and the clock comparison
including the turning endpoint. The Newtonian hypotheses, construction
of the distribution, phase and volume estimates and bit algorithm
are paper arguments. No lifetime measurements are used.

Physical-time survival and survival for many encounters can behave
very differently. The next question is a uniform estimate under this
**same law** as the required return count grows with the horizon.
The constants `c_k` above could tend rapidly to zero. The conditioned
grids of v3 resolve a different denominator. A second open issue is
an effective raw rational grid estimate at logarithmic input length.
