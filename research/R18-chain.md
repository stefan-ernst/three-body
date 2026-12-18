# R18 v3 · Last exit after a growing chain of long flights

[Event](R18.md) · [One-flight estimates](R18-strip.md) · [Comparison](../PRIOR_WORK.md#tb-80--many-long-returns-before-the-last-exit) · [Lean reductions](../ThreeBody/ReturnChain.lean)

**TB-80, 18 December 2026. Paper theorem.** There are fixed rational
masses `(ε,1,1)` with `ε>0`, `G=1`, and a launch law with the following
properties. For each sufficiently large integer `n`, set

```
H = 4^n,    T = H^(3/2),    M = H^3.
```

For **every** word of `n` integers in `[T,2T)` there is an interval
of initial axial speeds. On an equally spaced mesh of `M` speeds,
with the Cartesian rounding and independent spatial perturbations
in §7:

* Every launch starts inside diameter **3** and has `n+1` returning
  excursions, each of height `Θ(H)` and duration `Θ(T)`, separating
  `n+2` close passages counting launch. At each passage the two
  outer distances are below `3/2` and the base distance is between
  `3/2` and `5/2`. The last of these passages is at time `Θ(nT)`.
* At least **1/64** of the grid for **each word** admits launch-only
  certification of a collision-free future with permanent escape and
  a separated bounded binary, and rational `0<L≤τ₃<U≤2L`. The
  algorithm may abstain. This is a lower bound, not a probability
  model or a measurement.
* Generation per index, prediction and rechecking cost polynomially
  many bit operations in `log(nT)`. Input length is `Θ(n²)`, and
  the bound also holds in input length plus log horizon. The number
  of long-flight blocks is `O(n log H)`, not proportional to `nT`.
  The predictor gets just the rational Cartesian launch and masses.

**What is conditioned on?** The word prescribes the approximate numbers
of binary revolutions on the **first n** returns. The two interval
ends are computed by prescribing two energies on the **outward**
leg of the next flight. No final incoming phase, escape sign, or
test at the final encounter enters this construction. We sample
uniformly in **initial speed**, not in a terminal coordinate. All
`T^n` words are allowed. Their intervals are very thin, of width
`H^(-1-5n/2) exp(O(n))`. Neither an unconditional 1/64 in the v2
strip nor a uniform density of long chains in a fixed box follows.
The advantage over inserting a positive escape condition into an
itinerary is that success must be proved on an independently defined
denominator, including the distortion between its two ends.

## 1. Sections and the central crossing

Use the [pin's AI3–5](../foundation/three-body-lean/docs/drafts/final_motions.md)
conventions. In the axial reference motion the base
is at `±r(cos ϕ,sin ϕ,0)` relative to its midpoint. Use height `z`
relative to the midpoint and `p=ż`. Reflect `z,p` at each central
passage to give the next excursion positive height. Write
`m=2+ε, ν=2ε/m`. Fix the internal energy and base angular momentum by

```
ṙ² + ℓ²/r² − 1/(2r) + ν(p²/2 − m/√(z²+r²)) = −1/4,
2ℓ=√(1−e₀²),                    ϕ̇=ℓ/r².
```

Take `e₀` small positive rational, then `ε` sufficiently small relative to it.
The inner action `A`, mean anomaly `θ` and eccentric anomaly `u` satisfy

```
e_A = √(1−4ℓ²/A²),    u−e_A sin u=θ,     r=A²(1−e_A cos u),
2ṙ=e_A sin u/(A(1−e_A cos u)),            inner energy = −1/(4A²).
```

On `|p|≤3` the energy equation determines `A` near 1 with derivative
in `A` bounded away from zero. Keep `e_A` separated from zero.
With `Ω=θ̇=1/(2A³)+ν m r r_A/(z²+r²)^(3/2)>0`, the equations in
time `θ` are `z'=p/Ω`, `p'=−m z/(Ω(z²+r²)^(3/2))`. They are
Hamiltonian with Hamiltonian `−A/ν` by implicit differentiation.
Only the regular acceleration and clock formulas are used at `ε=0`.

Use the high sections `z=S` with either sign of `p`, `S` a large
fixed power of two. Coordinates are `(θ,w)` with `w=p²/2−m/z`. In
these coordinates the absolute section density is `1/Ω`: contract
`dθ dz dp` with the extended Hamiltonian field and use `|p|dp` in
absolute value. In particular a map to a higher section with the
same sign has determinant `Ω_end/Ω_start` (positive by continuation).
Write `W⁺(α),W⁻(β)` for the zero-speed parabolic graphs in `w`.
The high-leg argument below gives their `C¹` regularity including
continuous dependence on small `ε`.

At a central site use `c=(φ,p_c)` with `φ=θ` and `p_c>0` the
reflected speed. The finite forward and backward passages define
local diffeomorphisms `O(c)=(α,w₊)` and `I(c)=(β,w₋)` to the outgoing
and preceding incoming sections, using real lifts. Set

```
R(c)=w₊−W⁺(α),                L(c)=w₋−W⁻(β).
```

These are local coordinates at a common zero `c*=(0,p*)`, and
`R_p(c*)≠0`. Here is a check of the parameter choice. At `ε=0`,
on the outgoing parabolic graph, set `R_s=√(1+s²)` and
`g=p²/2−m/R_s` at height `s`. As in [v2 §4](R18-strip.md),
`g=O(e₀ R_s⁻³)`, the phase is `φ+τ(s)+O(e₀)` with
`τ(s)=∫₀ˢ R_t^(1/2)dt/4`. Integration from infinity gives

```
p_s(φ)²/2 = m + 3m e₀ ∫₀^∞ s R_s⁻⁵ cos(φ+τ(s)) ds + O(e₀²).
```

The error is `C¹` in `φ`: for a bounded phase correction `ψ`, integrate
the softened energy derivative from infinity with phase `φ+τ+ψ`.
Both the energy and its phase derivative as a map in sup norm are
bounded by `C e₀ R_s⁻³` since the Kepler radius has angular derivative
`O(e₀)`. Integrate the reciprocal-speed correction from zero. The
resulting map of `ψ` and its derivative are bounded by `C e₀` using
`∫ R_s^(-3/2) ds<∞`. Contraction and differentiation give
`‖ψ‖+‖∂φψ‖=O(e₀)`, as required. The sine integral exceeds `1/300`
by the bound in v2. Thus the graph has nonzero slope at zero;
reversal gives `p_s(−φ)` on the incoming side. This proves both
assertions by finite section transport. Choose `S` after `e₀`.
For small positive rational `ε` the assertions persist by §2 and
reversal, which fixes the intersection at `φ=0`. Choose the central
box small enough that both phase lifts vary by less than `π/4`.

We will also use the other conclusion of v2 §4. On the whole incoming
graph with

```
fractional part of (β+τ(S))/(2π) in [1/8,3/8]                  (1)
```

there is a close passage followed at a fixed positive time by the
six strict escape comparisons and outer radius above 3, with uniform
slack. Indeed at zero mass this is the same circular-reference
phase estimate and positive kick as in v2. Continue the **finite**
test to positive mass, shrinking `ε` again. All phases have the close
passage. The same statements hold on fixed neighborhoods. This use
of the kick is separate from specifying the prefix.

## 2. Low legs: the derivative that survives the flight

In the remainder `s` is height, and `r` still denotes the base
half-distance. With sign `σ=±1` use height as independent variable on
each leg directed **from S to larger heights**, backwards in time
for `σ=−1`:

```
dw/ds = f = m/s² − m s/(s²+r²)^(3/2),
dθ/ds = g = σ Ω / √(2(m/s+w)).
```

In `|sw|≤1/4` the implicit action equation and its first two
derivatives give, uniformly at fixed `e₀`,

```
f, Df, D²f = O(s⁻⁴),         Ω = Ω₀+O(1/s),    Ω₀=1/2,
Ω_θ = O(s⁻³),                Ω_w = O(1),
g_θ = O(s^(-5/2)),           g_w = O(s^(3/2)).
```

Indeed the action equation uses `w+m/s−m/√(s²+r²)=w+O(s⁻³)`;
phase dependence outside the Kepler radius carries `s⁻³`.
Second derivatives of the radial system have polynomial growth.

For an initial differential of norm one, `|δw|≤C`,
`|δθ|≤C s^(5/2)`, and the variation of `δw` after height `b` is at
most `C b^(-1/2)` while the corridor holds. To verify, on a finite
prefix bound `|δθ|` by `C s^(5/2)(1+sup|δw|)` by integration using
integrability of `g_θ`. Substitute in `δw'` and absorb `C/√S`.
In particular the slope of any terminal energy in initial `w`
differs from 1 by `O(S^(-1/2))`.

Let `W_b` be the initial energy giving zero at dyadic `b`. The
brackets and uniqueness of [v2 §2](R18-strip.md) apply verbatim to
this radial system using these bounds. Increments are `O(b⁻³)`.
The limiting graph `W` is parabolic and `w(s)=O(s⁻³)` on it.
Write

```
a_σ(θ) = lim_{s→∞} D_(θ,w) w(s) |_(θ,W(θ)).
```

The row is `(0,1)+O(S^(-1/2))`. On any finite segment the second
derivative of the flow in initial data is bounded by a fixed power
of the end height: the first-variation estimate works from any
intermediate height, and variation of constants integrates the
polynomial second-derivative forcing against that bound. The same
applies in a small corridor tube by first exit.

We spell out the rates used below. For initial energy within `C/H`
of `W` and a leg reaching `ηH` in the corridor, compare first at
`b=H^γ`, `γ>0` small. There the derivative difference from the
parabolic leg is `O(b^C/H)` by the second-derivative bound; interpolation
stays in the corridor by the first-variation bound. The two remaining
tails cost `O(b^(-1/2))`. Thus `D w(s)=a_σ+O(H^(-κ))` for
`b≤s≤ηH`, some `κ>0`. The same proof with end `B=√H` works for
`W_B` and its `O(1/H)` neighborhood. Differentiating the finite zero
graphs now gives uniform convergence of their derivatives and

```
a_σ = a_σ,w (−W',1).
```

These estimates are uniform in small `ε`; the rows are Hölder in
the section phase. Indeed compare two parabolic starts a distance
`δ` apart at `b=δ^(-γ)` and use the same polynomial bound and two
tails. This proves the regularity used in §1. Constants and positive
exponents may change in subsequent bounds.

## 3. A sharp derivative for a complete high flight

Prescribe `E=H w(B)` in a fixed compact negative interval away from
zero, `B=√H`. Write `F_H:(α,w₊)↦(β,w₋)` for first return to `S`,
keeping the **unwrapped** arrival phase. Take `η>0` sufficiently small
and cut both legs at `s=ηH`. By the estimates of [v2 §3](R18-strip.md),
both legs to the cut lie in the corridor, with
`w(S)−W=O(1/H)` on each side and height maximum comparable to `H`.
In particular in the portion `s≥B` the total change of `w` is
`O(B⁻³)`. For `s≤B`, on either side, `|w(s)|≤C/H+C/s³`.

Define the Kepler phase times in scaled units

```
t(E)=∫₀^η Ω₀ / √(2(m/q+E)) dq,
T₀(E)=2∫₀^(−m/E) Ω₀ / √(2(m/q+E)) dq
     = πm/(2√2) (−E)^(-3/2).
```

Then uniformly on these bands,

```
(β−α)/H^(3/2) = T₀(E) + O(H^(-κ)),
H^(-5/2) D F_H = b₋(β) T₀'(E) a₊(α) + O(H^(-κ)),             (2)
b₋(β) = (Ω(S,β,W⁻(β))/Ω₀) (a₋,w, −a₋,θ)ᵀ.
```

In particular `b₋` is tangent to the incoming parabolic graph and
its first component is uniformly near 1 for large `S`. The small
**relative** error in (2) is important; just bounding the derivative
between two constant multiples of `H^(5/2)` would lose a factor
exponential in the number of passages.

**Low-leg matrices.** Put `J_H=diag(H^(-5/2),1)` and let `D_σ`
denote the derivative from `S` to the cut for each sign. Then

```
J_H D_σ = (σ t'(E), 1)ᵀ a_σ + O(H^(-κ)).
```

The bottom row is §2. For the top row integrate the first variation
of `g`. The `g_θ δθ` term is `O(1)` per unit height and the `Ω_w`
term `O(√s)`; both are lower order after scaling. The portion up
to `B` contributes `O((B/H)^(5/2))` in the scaled row. Above `B`
use `s=Hq`, `Hw=E+O(H^(-1/2))`, `Ω=Ω₀+O(1/B)` and §2 for `δw`.
The remaining integral is exactly the indicated derivative to a
power-saving error (the missing lower endpoint tends to zero with a
power). Integrating `g` itself gives the corresponding phase times
`σ t(E)` after division by `H^(3/2)`.

**Turn.** Between cuts use `Z=z/H`, `P=√H p` and independent variable
`v=(θ−θ_entry)/H^(3/2)`. The scaled equations are

```
Z' = P/Ω,           P' = −m Z / ((Z²+r²/H²)^(3/2) Ω).
```

On a compact neighborhood of these scaled arcs `Z≥η/2` the field
and its state derivative differ from the radial Kepler field with
clock `Ω₀` by `O(1/H)`. The partial derivative in the entry phase
is **`O(H⁻²)`**, since explicit phase dependence enters the force
through `r²/H²` and the clock through `O(H⁻³)`. No derivative in
the fast independent variable is needed. Over bounded scaled time,
Gronwall and transverse exit at `Z=η` give the same orders for the
duration and exit state derivatives relative to Kepler in scaled
energy and entry phase, respectively. Here the Kepler exit energy
equals its entry energy and its duration is `T₀−2t`. Thus for the
turn derivative `D_top` in `(θ,w)` at the cuts,

```
J_H D_top J_H⁻¹ = [ 1   T₀'(E)−2t'(E) ] + O(H^(-1/2)).
                  [ 0          1       ]
```

Indeed the phase-to-scaled-state error `O(H⁻²)` costs at most
`H^(3/2)` on undoing the two coordinate scales. The actual scaled
entry energy differs from `E` by `O(H^(-1/2))`.

**Inverse leg.** By flux `det D₋=Ω_cut/Ω_S`. Hence
`H^(-5/2) D₋⁻¹ J_H⁻¹=adj(J_H D₋)/det D₋`, which tends with a power
error to `b₋ (1,t')`. Multiply the three matrices, in order inverse
leg, turn, outgoing leg. The scalar in the middle is
`t'+(T₀'−2t')+t'=T₀'`. This proves (2) without inverting a limiting
rank-one matrix.

## 4. The prefix and its two ends

Fix a compact negative band large enough that `T₀` on its interior
covers `[2π,4π]` with slack, and also include `[-11/10,-1]` in the
interior of the energy band. For any two central states in the
small box and any letter `j∈[T,2T)`, prescribe high phases

```
α=α(c),                    β=β(c') + 2πj.
```

There is a unique shot **in this band** with these phases. Indeed
for fixed `α` the parameter `E` converts monotonically to `w₊` by
§2. The duration comparison in (2) brackets the target and the
first-row second entry of the derivative in (2) is positive of
order `H^(5/2)`. Call the resulting two section energies
`P_j(α,β mod lift)` and `Q_j(α,β mod lift)`; the second argument
means the local arrival lift before adding `2πj`.

Uniformly, the values differ from `W⁺(α),W⁻(β)` by `O(1/H)` and
their derivatives from the corresponding graph derivatives by
`O(H^(-κ))`. In detail let `D F_H=[a b; c d]`. Implicit differentiation
gives the two rows `(-a/b,1/b)` and `(-det(D F_H)/b,d/b)`. The
determinant is bounded by flux, and the ratios in (2) give the two
limiting slopes. This is a quantitative version of the convergence
needed in [AI12–14](../foundation/three-body-lean/docs/drafts/final_motions.md).

Write `U_B(c)` for the energy at `B` on leaving `c` via `O`.
It is only defined on a thin set. **Do not evaluate it on the whole
iteration box.** Instead let `V_B(α,E)` be the initial energy at
`S` giving `w(B)=E/H`. By §2 it is defined for every `α`, differs
from `W⁺` by `O(1/H)` and has the same derivative accuracy in `α`
as the shot rows. For a word `(j₀,…,j_{n−1})`, use `c₀=(0,p₀)`
and unknown two-coordinate sites `c₁,…,c_n`. Impose

```
w₊(c_i)     − P_{j_i}(α(c_i),β(c_{i+1})) = 0,       0≤i<n,
w₋(c_{i+1}) − Q_{j_i}(α(c_i),β(c_{i+1})) = 0,       0≤i<n,
w₊(c_n)     − V_B(α(c_n),E)              = 0,       −11/10≤E≤−1.
```

In the limit these are the scalar `R(0,p₀)=0` and independent pairs
`(L,R)=0` at all later sites. Following [AJ1](../foundation/three-body-lean/docs/drafts/fixed_orbit.md),
subtract each site's residuals multiplied by a fixed rational
approximation to its inverse limiting Jacobian at the common zero.
The two types of diagonal blocks are nonsingular by §1. Choose the
approximations and a small fixed box so the induced maximum-norm
derivative is below `1/2` and the image is strictly interior. This
is uniform in the word and its length: each row involves at most
two neighbors and the errors tend uniformly to zero. Rational box
centers can approximate the limiting centers with fixed strict
slack. The residuals at the common zero are `O(1/H)`, so the unique
fixed point has **every** site within `C/H` of `c*`.

The solution depends smoothly on `E`. It is a genuine orbit:
heights, velocities and phases match, the base action is determined
by energy, and the overall azimuth is a free rotation recovered by
the ordinary equation. Starting with the same `p₀` cannot give
different terminal `E`, by uniqueness of the successive crossings.
Thus the image of `[-11/10,-1]` is the entire interval between the
two computed initial speeds. Only these two solves are required.
In particular no final return calculation is used to select its ends.

## 5. Distortion over the *whole* initial interval

For the map between successive central crossings use the bases of
§1, reflecting at each site. Put

```
u = a₊(α*) DO(c*),           v = DI(c*)⁻¹ b₋(β*),       μ = u v.
```

Here `u` is a row, `v` a column, `α*=α(c*)`, `β*=β(c*)`.
The row is a nonzero multiple of `DR(c*)`, and the column a nonzero
tangent to `L=0`. Thus `μ≠0` and `u e_p≠0`, where `e_p=(0,1)ᵀ`.
Let `E_j` solve `T₀(E_j)=2πj/T`. Formula (2) and the bounded endpoint
lifts imply the actual scaled energy on the `j` flight is
`E_j+O(H^(-κ))`. Consequently the derivative of each central step is

```
μ H^(5/2) T₀'(E_j) · (Π + O(H^(-κ))),       Π = v u / μ,    Π²=Π.   (3)
```

Indeed the endpoint rows and columns are Hölder, the sites are
`O(1/H)` from the common zero, and all `T₀'` on the chosen band
are bounded above and away from zero. Reduce `κ>0` as necessary.
This is a derivative of the **forward initial value solution**, not
of a variation constrained to keep the next phase fixed.

Use `v/μ` and a vector in `ker u` as a basis. In this basis
`Π=diag(1,0)`. Normalize the initial vector `e_p` by `u e_p` and
scale the second basis vector so its second component has absolute
value at most one. Strip off the scalar factors in (3). If the
remaining row error in maximum norm is `δ=C H^(-κ)`, the first
component changes by at most `2δ` per step, and the new second
component is at most `2δ` in magnitude, as long as the norm is at
most two. Induction closes because `nδ=o(1)`; see
[ReturnChain.product](../ThreeBody/ReturnChain.lean). The normalized
product therefore transmits the first component with relative error
`O(nδ)` throughout the word, instead of a fixed loss per encounter.

At the terminal site `D U_B(c_n)=u+O(H^(-κ))` by §2. Hence on the
**entire** initial interval,

```
dE/dp₀ = H (u e_p) ∏_{i<n} [ μ H^(5/2) T₀'(E_{j_i}) ] · (1+o(1)).   (4)
```

The leading value is independent of where we are in the interval.
This proves the width estimate by integration. Intervals for distinct
words cannot overlap: at the first differing letter the next crossing
in the common small site box has a unique integer lift. The variation
of the phase within the box is less than `π/4`.

**How much initial length did we condition on?** Let `E₁*,E₂*` solve
`T₀(E)=2π,4π` respectively, and `D=(E₂*−E₁*)/(2π)`. The total
Lebesgue length of the `T^n` disjoint ideal speed intervals is

```
(1+o(1)) / (10 H |u e_p|) · ( D / (H |μ|) )^n .
```

Indeed integrate the reciprocal of (4) over an energy interval of
length `1/10`. Summing over words factors into the `n`th power of
the single-letter sum. The mean of `1/T₀'(E_j)` over the `T` letters
is `D+O(1/T)` by the Riemann sum and the change of variable
`x=T₀(E)/(2π)`. The relative error remains `o(1)` since `n/T→0`
and the product error in (4) is uniform. Thus the **conditioning
cost in measure** really grows, although the conditional discovery
fraction below stays fixed. This length concerns the one-parameter
reference curve, not spatial volume or all ways to make `n` returns.

Apply (2) once more, now with **no constraint** on the final arrival
phase `β_f`. Divide its first-row derivative applied to the transported
vector by (4). The common input row cancels, with bounded relative
error because the vector after normalization is bounded and its
transmitted component is near one. This yields

```
dβ_f/dE = H^(3/2) b₋,1(β_f) T₀'(E) · (1+o(1)).                    (5)
```

Take `S` large enough that `0.95<b₋,1<1.05` for all phases, using
§2. On the terminal band the max/min of `T₀'` is `(11/10)^(5/2)`.
Thus in the orientation from `E=−11/10` to `−1` the phase in turns
is increasing, travels `Θ(T)` turns, and its speed in the affine
initial interval parameter has max/min **below 4** for large `n`,
uniformly over all words. No assertion about equidistribution is
needed.

## 6. Discrete count

Parameterize the initial interval affinely by `s∈[0,1]` in that
orientation, even if `p₀` decreases. For `i=0,…,M` let `f_i` be
`(β_f+τ(S))/(2π)` at `s=i/M`. By (4)–(5), for some `h≍T/M`,

```
h ≤ f_{i+1}−f_i ≤ 4h ≤ 1/16,          M h ≥ 4.
```

The index `M` is just an endpoint for the proof. Count `0≤i<M`.
Write `r(x)=floor(x)+clamp(8 frac(x)−3/2,0,1)`. It differs from
`x` by at most one. It rises only between fractions `3/16` and
`5/16`, so a step with positive gain must **start** in the arc
`[1/8,3/8]` of (1). A wrap across an integer gives zero gain.
Each step gains at most `32h`. The total gain is at least
`M h−2≥M h/2`. Thus at least `M/64` initial speeds have (1).
[ReturnChain.fraction](../ThreeBody/ReturnChain.lean) checks this
argument including both arc endpoints. At the final incoming section
`w₋−W⁻(β_f)=O(1/H)`, so §1 supplies the strict guard with uniform
room. All other grid points still have the final close passage.

## 7. Realizing the grid and pricing the discovery

**Computing a word's interval.** All shooting uses finite radii.
For `V_B` use the dyadic brackets of v2 §2, then the `O(1/H)` offset
bracket at `B` by the uniform lower slope. For `P_j,Q_j` bisect in
the scaled energy band at fixed initial phase, using `V_B` and
the unwrapped return phase. The derivative with respect to scaled
energy is comparable to `T` by (2) and the low-leg slope. Thus
ambiguous signs give short certified inverse intervals; there is no
equality decision. For the arriving energy allow polynomial-in-`H`
amplification, i.e. `O(log H)` extra bits. With `l` target bits
each solve uses polynomially many calls in `l+log H`, not `T`.

To evaluate the phase lift with [the v2 power algorithm](R18-strip.md),
append the mean-anomaly increment as another additive clock in units
`s^(3/2)` on a shell of size `s`. In physical time the mean-anomaly
rate is the analytic `Ω` of §1, bounded on the complex Kepler tubes
with eccentricity away from zero. It can also be expressed directly
using osculating action, eccentric anomaly sine and cosine obtained
from position and radial speed; `∂_A r` at fixed mean anomaly follows
by implicit differentiation. The increment in one period is bounded
before scaling, and is integrated as a rate, **not** recovered by
reducing an angle modulo `2π`. The displacement and table estimates
of v2 §6 are unchanged in fixed dimension. Thus each long shot costs
`poly(l+log H)` including the turn and both low legs. The site
iteration uses `O(l+1)` rounds of `O(n)` rows, with `l+O(1)` bits
of absolute row accuracy by contraction and rounding. This removes
the fixed-alphabet restriction of AJ for these finite solves.

**Uniform perturbation budget.** For one flight the neighborhood,
enclosure and sensitivity estimates of v2 §6 give a factor `H^C`
and an allowed initial radius at least `H^(-C)` after enlarging a
fixed `C`. Use the spatial Cartesian dynamics for this bound, not
the axial tangent calculation. Start and finish at transverse
sections, keep elapsed time separately, and include the compact
passage to the next section. Successive centers can use signed
crossings of the fixed vertical component of the outer vector;
the reference crossing speeds have a positive floor. Sum clock
errors rather than feeding the full clock back into each phase.
Over `n+1` flights the total loss and reciprocal tube radius are
bounded by `H^(C'(n+1))` by induction. This also bounds perturbations
in the prefix phase lifts: use a smooth osculating mean-anomaly rate
near the elliptic compact sets, or continue the angle along two
uniformly close solutions on the circle. It suffices that all
errors through the last fixed test tend uniformly to zero.

**Exact rational family.** At the first center choose base positions
`±(r,0,0)`, base velocities `±(0,ℓ/r,0)`, third position zero
and velocity `(0,0,p₀)` (base midpoint at rest). At `φ=0` the action
equation fixes `r`. Choose a sufficiently large fixed integer `K`,
let `q=H^(-K(n+1))`. Compute the two ideal speed endpoints within
`q/4`, round the first to an odd multiple of `q`, and the signed
mesh increment (endpoint difference divided by `M`) to an even
multiple of `q`, using deterministic dyadic approximations with
ties downwards. Use these as a literal rational arithmetic progression.
It differs from the ideal grid by `O(Mq)` and has nonzero step by
(4). Compute each of the other 17 ideal Cartesian entries to `q/4`,
round to an odd multiple of `q`, then independently add `2i q`
with `0≤i<M` in each entry. This gives `M^18` exact launches per
word. Generic entries break the symmetry; only the reference had
to be axial. The denominator of each reduced entry is `1/q`.

Take `K` larger than the preceding loss exponents with slack. Then
`O(Mq)` is small enough to preserve all close passages and every
counted guard. Distinct words still yield disjoint grids: if two
references gave the same rounded launch, their initial separation
would be `O(Mq)`. The uniform perturbation bound would keep their
crossing phases within `o(1)` up to and including the first different
letter. The two integer lifts there differ by at least `2π` minus
the fixed small box variation, impossible. Within one word the speed
progression and independent offsets are injective. Therefore the
count applies to **distinct launches** as well as indices. Computing
one index costs polynomial time in `n²`, including the endpoint
solves; all the index bits, including the `n` letters, cost `O(n²)`.

**Launch-only procedure.** Use the v2 verifier's bounded-time
enclosures near the center and its variable-period block powers
elsewhere. Find the first outgoing high section, the next incoming
band, and the next central passage. At each such passage try the
inside reading and a separate fixed-time extension for the strict
guard of §1. If it fails, continue from the passage to the next
outgoing section. The trial extension need not serve as a new
starting state. Earlier tests cannot certify permanent escape since
another inside reading exists. On the required prefix these trial
arcs have uniform ordinary bounds: they have fixed length and
the earlier outgoing flights converge locally to the axial
parabolic passage. Use overlapping bands as in v2, with fixed
slack. On any failed enclosure or exhaustion abstain.

The verifier checks every short segment, block tube, truncation
and clock error as in v2 §7 and recomputes the rational inequalities.
Take `L` a lower clock bound for the inside reading, `U` an upper
clock bound for the guard, with clock errors below one. Require
`D(0)<3`, positivity, ordering and `U≤2L`. The v1 tidal implication
after the guard proves the report, without trusting a word or family
membership. For the counted inputs `U−L` is bounded while
`L≍nT`. Use `O((n+1)log H)` working **target** bits plus the polynomial
internal guard bits of v2. Both this budget and the `O(n log H)`
block count can be capped by fixed multiples of the actual input
length; short searches and rechecking are polynomial too. No prefix
reconstruction at the scale of individual binary revolutions occurs.

## 8. Scope and checks

At the root `lake build` and `lake env lean Play.lean` check
[ReturnChain](../ThreeBody/ReturnChain.lean), including the normalized
product and the discrete phase count. These are conditional reductions.
The section estimates, transfer to Newtonian initial data and
bit-complexity proof are on paper, not a complete Lean predictor.
No simulated orbit is evidence for the fraction.

The theorem does not make a long prefix cheap to **find by rejection
sampling**. It provides direct indexed access to a conditioned family.
The next question for R18 is whether one can remove the prescribed
prefixes: in a fixed launch distribution, what fraction survives
many returns and what fraction of those survivors admits fast
last-exit certification? The narrow intervals and spatial tubes
above cannot simply be counted as a constant fraction of that law.
