# R18 v7 · Capture from the positive-speed side

[Question](R18-section.md) · [Prior work](../PRIOR_WORK.md#tb-89--capture-as-an-incoming-flux-limit) · [Lean reductions](../ThreeBody/CaptureTrace.lean)

**TB-89, 18 December 2026. Paper results.** R18-T asks whether
ordinary bounded and oscillatory futures have zero measure on the
incoming parabolic graph. We obtain an exact test using only
positive-speed incoming flux and a necessary instability estimate
on that graph. Neither requires R18-D.

* Measure the total time in a fixed bounded region, with a smooth
  cutoff and a regularized clock as specified below. At positive
  incoming speed this residence is finite for almost every arrival
  in volume. As the incoming speed tends to zero, the **mass escaping
  to infinite residence** is exactly the parabolic capture mass.
  In particular an open family of parabolic-to-parabolic passages
  would not contaminate the test. Either complete future residence
  or observations stopped at **any** diverging horizon give the same
  iterated limit.
* At almost every captured graph point the inverse sensitivity to
  a normal perturbation is integrable over the times spent in the
  core. For bounded capture, even a bound `C(1+s) log(2+s)` on the
  response at core visits is impossible, outside a null set. Here
  `s` is regular time and the response includes finite perturbations,
  not just the derivative at zero. A separate sufficient test uses
  only variational matrices on the graph orbit.
* A transverse family of stable plaques with absolutely continuous
  holonomy rules out capture almost everywhere on that part of
  the graph. We give the precise hypotheses in §6.

The missing estimate is **uniform tightness near zero** in (4).
Finite mean over the full incoming volume does not supply it.
This is a test for a research hypothesis, not a proposed last-exit
algorithm or a replacement for the fixed launch population of v4.

## 1. Open parabolic passages preserve the escape side

Use the full spatial problem at negative internal energy, positive
masses, `G=1`. Work in the charts of [v6 §§1–2](R18-section.md#1-which-dimension-to-count).
Take a compact piece `X` of incoming coordinates
`ξ=(x,ẋ,d,J)` with positive `dξ` measure, in a slightly larger
nondegenerate chart. Require nonzero total angular momentum and
nonradial, noncircular limiting binary, using countable exhaustion.
Take the section radius `R` sufficiently large. Set

```
 q = w − W_R(ξ),        w = |ẏ|²/2 − m/R .
```

At fixed `ξ`, vary only radial velocity on the chosen sign branch.
Section flux is a constant times `dξ dq` by v5 (7). `q` is a
finite-section coordinate, not the exact asymptotic energy.

For small `q>0` the tail towards infinity (past for an inward
crossing) is ordinary, monotone and has positive limiting speed.
Here is a justification of the side convention. Follow the outward
equations on a high leg, reversing velocities on an incoming end.
On a returning leg with top `K`, radial concavity AI1 gives
`ṙ² ≥ c(1/r−1/K)` on ascent; on a nonreturning leg use `K=∞`.
Thus the integral of `r⁻³ dt` is `O(R⁻³/²)` uniformly, by splitting
at `K/2`. This retains the enlarged elliptic compact by the tidal
bounds; equivalently first use AI1 for the regularized flow and
then this estimate up to any possible exit. Throughout the high
leg the pair is fixed and `J` is bounded by total momentum and the
inner energy bound. A turn is open by strict concavity, and positive
limiting speed is open by AI2. Only the unique graph in between can
have zero limiting speed. At `w=c₀/R` for fixed small `c₀>0`, positive
speed follows by work: as long as `w≥c₀/(2R)`, `|ẏ|/ṙ` is bounded
and the remaining `w` change is `O(R⁻³)`. At `w=−c₀/R` there must
be a turn, since on any infinite outward leg the same work bound
holds by AI1. The alternatives and graph uniqueness prove the claim
on each side, uniformly after shrinking the collar. In particular
the `q>0` incoming crossings occur at most once per orbit.

Now take an open coincidence of incoming and outgoing parabolic
graphs as in [v6 §§3–5](R18-section.md#3-positive-mass-would-imply-open-coincidence).
For a finite passage map `F`, define `q₋,q₊` using the relevant
incoming and outgoing orderings. Then along this piece

```
          d(q₊ ∘ F) = N dq₋,               N > 0.               (1)
```

Proportionality with nonzero coefficient follows from the two
defining functions and the local diffeomorphism. The sign needs
more than that. Fix the total energy `E` at the point. On either
section let `Z` be the phase direction of (2) in v6, increasing
in **forward Kepler time** even at the incoming end. Let `Y` be
tangent to this energy level with `dq(Y)=1`. With
`Ω=d(p·dQ)` in canonical internal coordinates,

```
               Ω(Z,Y) = ν + o(1) > 0                           (2)
```

as the section radius increases; `ν` is the corresponding outer
reduced mass. Indeed the section primitive is
`p_x·dx + ν (J×d)·d(d)`, with no radial term on either sign.
Take `Y` with `d,J` fixed, varying inner energy `h` in a smooth
Kepler chart and varying `w`. From `E=h+νw+V`, `V=O(R⁻³)` in
`C¹`, and `W_R=O(R⁻³)` in `C¹` by v6 (1), we get a bounded `Y`
with `dh(Y)=−ν+O(R⁻³)`. The vector `Z` is the inner Kepler field
plus `o(1)` by v6 (2); contraction of that field with the inner
two-form is `−dh`. This proves (2). The value is independent of
the chosen `Y` because `Z` spans the kernel on the fixed-energy
parabolic graph.

By v6 the map carries `Z₋` to `f' Z₊` where `f` is a phase lift
on a whole circle, with `f(s+P)=f(s)+P` and no repetitions modulo
`P` inside a turn. Hence `f` is increasing and `f'` is positive
by local invertibility. Choose the cut of the lift away from the
point. The fixed-energy map preserves `Ω` by v6 (3), so

```
         Ω₋(Z₋,Y₋) = f' Ω₊(Z₊,Y₊) N .
```

This proves (1); see `CaptureTrace.side`. We can use larger radii
for (2) and the whole circles: finite transport along the high
legs preserves the escape side by the first paragraph. Restriction
to fixed energy here determines the sign also in the full section,
since `dq` does not vanish on the fixed-energy tangent space.

In particular, for each ordinary point of open coincidence, all
sufficiently small positive normal perturbations leave on an
ordinary monotone high leg after a continuously varying **finite**
passage. The time to a strict guard on that high leg need not be
bounded. A proof requiring uniform guard time would fail precisely
at this step.

## 2. An integrable clock for measuring returns

Shrink the positive collar to `0<q<q₀`, keeping a fixed compact
negative energy range and lower and upper bounds on nonzero total
angular momentum. We describe the observable explicitly because
both near collisions and large excursions matter.

Use the pin's [simultaneous spatial lift](../foundation/three-body-lean/docs/drafts/global_flow.md),
equations (2)–(3), in regular time `s`. Write `P₀` for the physical
perimeter, `r_i` for the three distances, `ρ_i=r_i/P₀` and `h_*`
for the lift's positive velocity factor (its `h`, distinct from
binary energy). The 27 core coordinates `z`, including `h_*`, solve
a polynomial field `z'=p(z)` on a common bounded box. Locally one
can make smooth choices of entrance lifts. The scalar `h_*` is gauge
independent. The clock and [G1–3](../foundation/three-body-lean/docs/drafts/global_budget.md)
give, with uniform positive constants on the collar including `q=0`,

```
 dt/ds = C P₀^(3/2) h_* ρ₁ρ₂ρ₃,     c ≤ h_* √P₀ ≤ C',
 P₀ ≥ c,       ds/dt ≤ C'' / min r_i     off collisions.
```

For clarity, choose the isolation length `b` of G1 small uniformly
on the initial compact. When a gap is below `b` the third body has
bounded relative exterior velocity by the convex speed-excursion
bound there. The inner energy is then bounded on both sides, even
at binary contact. The weighted momentum variance in the lift
identity (3) stays bounded since the singular momenta carry the
small weight. This gives the lower bound on `h_* √P₀`; the upper
uses energy separated from zero. The last clock bound follows
since the two largest `ρ_i` are bounded below by the triangle
inequality. The regular clock runs to infinity, and `dt/ds` is
bounded above since negative energy bounds the shortest gap.

AI1 gives a common perimeter cutoff `B` visited at arbitrarily
late times by **every** bounded or oscillatory future in the collar.
Indeed above a fixed high cutoff one pair is fixed and the exterior
radius strictly concave; remaining there forever implies escape.
Choose `a>0` so small that `P₀≤B` implies `h_*≥4a`. Fix a smooth
function `χ:[0,1]→[0,1]` zero below `a`, one above `2a`, and put

```
 A_H(ξ,q) = ∫₀ᴴ χ(h_*(s;ξ,q)) ds,       A = A_∞ .
```

Use the regularized flow to define the statistic everywhere.
Both in the collar and on its graph, actual finite collisions are
null: use the nine-dimensional section count of v6 §1. Only ordinary
trajectories are counted as evidence for R18-T. Since `h_*'` is
bounded, arbitrarily late visits to `h_*≥4a` give infinite residence.
On either escaping end `h_*→0`. Thus `A=∞` is precisely capture
up to those null sets.

There is a finite **ambient** budget

```
               ∫_X ∫₀^q₀ A(ξ,q) dq dξ < ∞.                     (3)
```

Indeed on the support of `χ` perimeter is bounded. Push the ordinary
section times physical time into phase volume. Its Jacobian is
the constant flux density from §1, and the map is one-to-one by
the unique incoming high leg. It suffices to integrate `C/min r_i`
over the accessible bounded region. Away from short pairs this
is immediate. At `r_i<b` both outer velocity and inner energy
are bounded as above; the three-dimensional inner velocity shell
has volume `O(1+r_i^(-1/2))` by subtraction of kinetic balls.
The remaining radial integral is bounded by a constant times
`∫₀ᵇ r² r⁻¹(1+r⁻¹/²) dr`. An unrestricted six-velocity shell
estimate multiplied by `1/r` would instead give a logarithmic
divergence. This proves (3) without a minimum binary gap.

## 3. An exact positive-side test for R18-T

For almost every `ξ` on the parabolic graph,

```
              A_{H(q)}(ξ,q) → A(ξ,0)       as q ↓ 0,
```

in the extended half-line for **any** `H(q)→∞`, including `H=∞`.
At a capture, continuity of each finite prefix gives arbitrarily
large lower bounds. At a strict escape take an ordinary finite
extension to a guard sufficiently high that the remaining leg is
outside the support of `χ`, with slack. At a parabolic escape use
v6 §3: outside a null set the finite passage belongs to an open
coincidence. Take a departure radius above the support with room
to spare and use (1). All nearby positive-side orbits again have
no further contribution. Regular time to the finite transverse
departure varies continuously. The v6 exceptions also discard
radial limiting binaries and zero-spin hyperbolic escape. This
proves the claim; finite-time continuity alone would only give the
lower bound for uncensored residence.

Write `b(u)=u/(1+u)` with `b(∞)=1`, and `m_T` for the unnormalized
capture mass on `X`. Then

```
 m_T = lim_{k→∞} lim_{δ↓0}  1/δ ∫_X ∫_δ^{2δ}
                            b(A_{H(δ)}(ξ,q))^k dq dξ .           (4)
```

Use `q=δv`, `1≤v≤2`. Apply bounded convergence first in `δ` along
any sequence and then in `k`; the limiting integrand is the indicator
of `A(ξ,0)=∞`. This is `CaptureTrace.mass`. The same argument works
with a bounded density continuous at the graph. The strips are
auxiliary section fluxes, not selections from the v4 sampling law.

Equivalently R18-T holds if and only if the complete residence
distributions on these strips are asymptotically tight on every
compact:

```
 lim_{M→∞} limsup_{δ↓0}  1/δ ∫_X ∫_δ^{2δ} 1{A > M} dq dξ = 0.   (5)
```

In fact the left side equals `m_T`: bracket the strip limits at
fixed `M` by graph masses of `A>M` and `A≥M`. Equation (3) gives
tightness also away from zero. For the complete-residence version
of (4) the **opposite** order of limits always gives zero by (3).
Thus the remaining issue is a precise interchange of limits.

Here is a marginal regularity criterion. Write
`I_k(q)=∫_X b(A(ξ,q))^k dξ`, with the actual one-sided limit
`I_k(0)` just proved. By the geometric series and (3),
`∑_{k≥1} ∫₀^q₀ I_k(q) dq < ∞`. Since the terms decrease in `k`,
for any fixed `c>0` the average of `I_k` on `[0,c/k]` tends to
zero. If the functions have a common modulus at zero in the
variable `kq`, i.e. `|I_k(q)−I_k(0)|≤ω(kq)` for small `kq` with
`ω(r)→0`, then `m_T=0` by taking `c↓0`. More generally if `m_T>0`,
the lengths of `{0<q<q₀ : I_k(q)>m_T/2}` are summable in `k`,
though each contains an interval at zero. Finite mean alone cannot
exclude this: the abstract profile `A(q)=q⁻¹/²` has that property.

In fact the following **R18-W** problem is equivalent to R18-T.
For every `ε>0`, can one find widths `0≤w_k≤q₀` with divergent
sum such that for all sufficiently large `k`

```
         ∫₀^{w_k} I_k(q) dq ≥ w_k (I_k(0) − ε) ?
```

Indeed the implication to zero capture follows from summability
over the whole collar (`CaptureTrace.noSpike`); the converse is
immediate from `I_k(0)→0`. Only one-sided averages matter, and
widths such as `c/(k log(2+k))` suffice. A useful route is to
estimate the change of this scalar flux moment without tracking
each orbit to the time it escapes.

## 4. Separating bounded and oscillatory capture

There is a single-scale finite test for the bounded part. The
polynomial core on its bounded box and smooth entrance lift give

```
      sup_{s≤n} |h_*(s;ξ,q)−h_*(s;ξ,0)| ≤ C exp(Ln) q.
```

Take `δ_n=2^(−dn)` with fixed `d log 2>L` and measure
`m_n(ξ,q)=min_{0≤s≤n} h_*(s;ξ,q)`. Uniformly for `1≤v≤2`,
`m_n(ξ,δ_n v)` tends for each `ξ` to `inf_{s≥0} h_*(s;ξ,0)`.
This infimum is positive exactly for bounded future by the two
perimeter bounds. Hence for any `η>0` which is not an atom of
that graph infimum, the normalized strip mass with `m_n>η` tends
to the graph mass with infimum above `η`. Take `η↓0` through
continuity values for the bounded mass; subtract it from (4) for
the oscillatory mass. No recurrence rate for oscillatory motion
is used. These are measure identities, with no effective convergence
rate for the outer limits.

In particular **positive bounded-capture mass forces at least
logarithmic growth of the mean residence** as `q↓0`, even pointwise
in the slice parameter. On a positive-measure subset take a common
upper perimeter bound. The bounded-gap argument of §5 then gives
common constants `c₁>0,c₂` such that at least `c₁n−c₂` units of the
first `n` regular times have `h_*≥3a`. For every `0<q≤2^(−dn)`
and all large `n` the perturbation bound retains `h_*≥2a` on those
times. Take `n=floor(log₂(1/q)/d)`. Thus even a subsequence with
normalized strip mean `o(log(1/δ))` rules out the bounded part.
For positive oscillatory mass the complete strip mean must still
tend to infinity by (4) or Fatou, without this rate.

## 5. A necessary instability estimate

For a fixed entrance chart put `u(s,q)=h_*(s;ξ,q)` and let
`J(ξ)={s≥0:u(s,0)≥3a}`. Define the finite-perturbation response

```
 M_s(ξ) = sup_{0<q<q₀} |u(s,q)−u(s,0)| / q.
```

Then for almost every `ξ`,

```
                  ∫_{J(ξ)} ds / (1+M_s(ξ)) < ∞ .                (6)
```

Indeed at these times all `0<q<min(q₀,a)/(1+M_s)` have `χ=1`.
Integrate this width using (3) and Tonelli (`CaptureTrace.pressure`).
The supremum is measurable by rational approximation and finite
at finite time. More generally, the same proof works for **any**
measurable widths on which `χ=1`, and separately for any prescribed
smooth transverse perturbation family with bounded inverse volume
Jacobian into the positive collar.

For bounded capture the set `J(ξ)` has positive lower time density.
In fact the gaps between visits to `P₀≤B` are bounded on each such
orbit: above `B` the outer radius is bounded and has acceleration
at most a strictly negative constant, so apply the midpoint
concavity bound of AI1. Regular durations of these gaps are bounded
by G2–3 applied from their starts, using the same diameter and
exterior speed bounds. Each visit gives a uniform interval in `J`
by the derivative bound. Thus a bound on `M_s` by a constant times
`(1+s)log(2+s)` throughout late core visits would contradict (6)
by partial summation. Even the subset of visits obeying any fixed
such bound must have finite `ds/((1+s)log(2+s))` measure. For
oscillation there need not be positive density; (6) still applies
on the infinite set of return intervals. It does not imply a
positive Lyapunov exponent.

**A nominal-orbit version.** Let `U(t,r)` be the fundamental matrix
of the polynomial core linearized at the graph orbit in regular
time. Let `v=∂q z(0;ξ,0)` and define

```
 L_s = 1 + sup_{0≤t≤s} |U(t,0)v|,
 K_s = 1 + sup_{0≤t≤s} (‖U(t,0)‖ + ∫₀ᵗ ‖U(t,r)‖ dr).
```

Then almost everywhere

```
                   ∫_{J(ξ)} ds / (L_s K_s) < ∞ .                (7)
```

Indeed write `Z(t)` for the running maximum of the norm of the
core difference at the same regular time up to `t`. The entrance
remainder is `O(q²)`; the field has a bounded Hessian on the box.
Variation of constants yields, for `t≤s`,

```
 Z(t) ≤ L_s q + C K_s q² + C K_s Z(t)² .
```

For `0<q<c/(L_s K_s)` choose `c` uniformly small. The first two
terms are at most `2L_s q`, the initial difference is below
`4L_s q`, and `8C K_s L_s q<1`. By continuity `Z(s)<4L_s q≤a`
(`CaptureTrace.barrier`). Use this width in the proof of (6).
In particular uniformly bounded subinterval propagators cannot
account for positive bounded-capture mass. This last test is only
sufficient: the ambient lift can have growing variations outside
the physical constraint surface. Large upper estimates of its
norm do not establish actual instability or trapping.

## 6. Stable directions and the remaining question

There is a complementary way to thicken the graph. Suppose on
a piece of the eleven-dimensional entrance section the captured
points under consideration have local `d`-dimensional stable plaques
in a foliation box, `d≥1`, with these properties:

* Plaque tangents are continuous and transverse to the graph
  (`T plaque + T graph` is the full tangent space).
* Holonomy between smooth complementary transversals is absolutely
  continuous in both directions. Nearby points on a plaque through
  a selected point have infinite regularized core residence, as for
  future shadowing with distance tending to zero in `h_*`.

Then these points are graph-null. Otherwise in a small box slice
the graph by smooth disks of dimension `11−d` transverse to the
plaques. Fubini supplies a disk with positive induced measure of
captured points. Restrict to a compact positive-measure subset
with a common plaque size (or assume a common box of shadowing
plaques). In box coordinates with plaques graphs over `d` Euclidean
directions, one direction points strictly into `q>0`. Transport the
disk subset to parallel transversal slices a short distance into
that side, for an open cone of offsets; use the initial disk as
the zero slice by local straightening. Inverse absolute continuity
gives positive measure on each slice. Fubini contradicts (3).
One may take the shadowing subset measurable by imposing a common
uniform closeness margin on compact subplaques after an integer
time, then exhausting margins, times and plaque sizes. This argument
requires actual transverse absolute continuity, not just existence
of a stable direction along each orbit.

For example on fixed-energy sections a tangent stable space must
pair to zero with the phase vector `Z` by (2) and the kernel identity
of v6. If the stable space is Lagrangian this puts `Z` itself in
that space. Apply the preceding argument energy by energy when the
plaque hypotheses hold there and the ambient null assertion is
available by disintegration of (3); `E` is a submersion on the
graph by §1. We have not established those hypotheses globally.

**Open problem R18-T.** Prove (5), or find a compact chart with a
positive limiting tail. In particular control is still needed for
highly sensitive captures with no transverse stable thickening and
for sparse oscillatory returns. R18-D remains separate. Resolving
both would give the [v5 growing-count implication](R18-counts.md#44-what-the-reduction-buys)
for the original last-exit problem.

**Verification.** Root `lake build` and `lake env lean Play.lean`
check [CaptureTrace.lean](../ThreeBody/CaptureTrace.lean): `side`,
`mass`, `noSpike`, `pressure`, `barrier`. These are the indicated implications.
The Newtonian section geometry, lifted flow, integral estimates
and their application are paper arguments.
