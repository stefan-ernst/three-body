# R30-clock-3 · Composing many swings in return timing

[Version 1](https://github.com/stefan-ernst/three-body/blob/5cf0febcf005bad5768233ce351bc1af9836fc2d/research/R30-clock-3.md) · 22 December 2026 · TB-236 · [Register](../RESEARCH.md) ·
[Comparison](../PRIOR_WORK.md#tb-236--many-exchanges-of-physical-return-timing) ·
[Lean](../ThreeBody/ReturnSwing.lean) · [Contract](../scripts/contracts/ReturnSwing.lean)

**Question.** Can the physical interaction itself drive exponentially
many finite excursions of the relative return times and still admit
efficient prediction? [R30-clock-2](R30-clock-2.md) controlled a
bounded total drift of the cycle starts. Here their total variation
is exponential in input length.

**Yes, on paper.** A sufficient dynamical condition is a periodic
leading response whose frequency changes slowly enough that the
accumulated phase error stays bounded on a suitably scaled complex
neighborhood. The periodic motion can be nonlinear and the exact
motion need not be periodic. We derive this condition for two
nearly radial planets with equal initial Kepler periods. In the
absence of the interaction the return interval would be constant.

## 1. A criterion for composing response maps

Let one step be a fixed duration `P` of a regular clock. Suppose
that in a fixed number of coordinates the **exact** boundary map is

```
 y⁺ = y + O(ε²),
 φ⁺ = φ + ε ω(y) + O(ε²),                                   (1)
```

where `φ` is an angle modulo `2π` (or a fixed torus), `0<ε≪1`.
Use real lifts for increments. The estimates are uniform holomorphic
bounds on fixed complex neighborhoods of a compact set of real
parameters and the full angle torus. The real frequency `ω` is
analytic there with bounded first derivative. Assume the required
within-step records are bounded analytic functions on those
neighborhoods including a fixed complex margin in step time
around `[0,P]`, with agreement across the joins. All bounds and
`P>0` here are fixed independently of `ε`.

**Lag conclusion.** Starting in a smaller real set, through
`n≤c ε^(−3/2)` steps for a sufficiently small fixed `c`, the
records have common lag spaces of dimension `poly(k+1)` at
absolute error `2⁻ᵏ`, even for arbitrary real row starts and
any common lag interval contained in the arc. Derivatives of the
records at fixed clock time with respect to initial `(y,φ)` are
`O(ε^(−1/2))`. In particular a polynomial number of such windows
also costs polynomial width at aligned cuts, paying one row per
straddled boundary. This last observation gives no automatic bound
on the product of the derivatives over many windows.

**Proof.** Let `y₀` be the real launch parameter. The real starts
stay within `O(c√ε)` of `y₀` by summation. Allow complex starts
around those starts with radii `r√ε` in `y`, `r` in angle. Measure
action distance `A` from `y₀` and lifted phase distance `Q` from
the real translation by `εω(y₀)` per step starting at the center
angle. For constants `C,L` on a smaller tube,

```
 A_n ≤ A_0 + C n ε²,
 Q_n ≤ Q_0 + n ε L A_0 + C n ε² + L C n² ε³/2.             (2)
```

This is [shear](../ThreeBody/ReturnSwing.lean). Up to first exit,
`A_0≤(r+O(c))√ε`, so the right sides fit inside the tube by taking
`r,c` small, even with twice the step budget plus two steps.
The real translation can wind arbitrarily often. Cauchy gives
the derivative estimate. For width use row parameters
`((y−y₀)/√ε, φ, u)` at the preceding boundary, `u` the offset
into that step. They have bounded real range and fixed smaller
complex radii. For any lag, freeze the number of whole steps at
the center of an offset disk, using the analytic overlap to absorb
the fractional remainder on either side. Cover with constantly
many half-radius disks and Taylor expand the lag observation in
the parameters to degree `O(k+1)`. Monomials with disk indicators
are row coefficients; the Taylor coefficients are lag functions.
This proves the claim for the **exact** map. Approximating the
trajectory by the frozen translation alone would not suffice.

The key cost in (2) is `n² ε³`, not the total angular travel
`n ε`. For a Newtonian application we still need a regular clock,
a derivation of (1) from the forces, clearance and control of
conversion back to physical state and date.

## 2. Rational launches and claim

Use the coordinates and equations of [R30-clock-2 §2](R30-clock-2.md#2-a-spatial-family-and-the-scale-of-its-interaction):
`q_i` is position relative to the star, `p_i` barycentric velocity
of planet `i`, `r_i=|q_i|`, `d=|q₁−q₂|`. In units `G_Newton=1` take

```
 N=2^m,    ε=N⁻²,    μ=ε²,       masses (1,μ,μ),      H=c N³,
 e=(1−N⁻²)/(1+N⁻²),              G=2N⁻¹/(1+N⁻²),
 P₁=e₁,    P₂=e₃,     Q=e₂,      θ₁=θ,   θ₂=−θ,
 q_i=(cos θ_i−e)P_i + G sin θ_i Q,
 p_i=(−sin θ_i P_i + G cos θ_i Q)/(1−e cos θ_i),
 x₀=−μ(q₁+q₂)/(1+2μ),   x_i=x₀+q_i,   v₀=−μ(p₁+p₂),   v_i=p_i.
```

Fix `0<θ<π` with rational cosine and sine so that
`2(θ−sin θ)−π` is sufficiently small and **strictly positive**.
Such fixed choices exist by density of rational circle points and
strict increase. Take a sufficiently small fixed positive dyadic
`c` after choosing `θ`. This is a family theorem; an effective
numerical value of the largest permitted constants is not asserted.
The two position–velocity planes span three dimensions and the
relative velocity transformation is invertible. The binary launch
length is `Θ(m)`. Neither mass is set to zero on a tested orbit.

Use `P=2π` as the step in the kinetic clock `dt/ds=b` of
[R30-clock-2 §1](R30-clock-2.md#1-prediction-rule-for-arbitrary-positive-masses).
The clock is positive on the true arc. For all sufficiently large `m`:

* Through `H` the exact motion is ordinary. There are `Θ(N³)`
  cycles with one close passage per planet per cycle at distance
  `Θ(N⁻²)` from the star. The planets stay apart from each other.
* For each complete cycle let `W` be the physical date of the
  first planet's close passage minus that of the second. For a
  fixed `a>0`, `W` alternates between `W>π+a` and `W<π−a`
  at least `Ω(N)` times. At the boundaries the Kepler energy
  difference likewise takes both signs with magnitude `Ω(ε)`
  on each complete slow turn.
* At every rational date `0≤T≤H`, all 18 physical entries
  to joint error `2⁻ᵖ` cost deterministic polynomial bit work in
  the launch and date lengths and `p+1`. For negative dates use
  the reversed launch velocities. The solver needs no step,
  angle, period, normal form, sampled orbit or return counts.

The exponents are significant: over the `O(ε⁻¹)` steps of the
previous bounded-drift argument the relative phase could make only
boundedly many swings. Here the number grows as `ε^(−1/2)`.

## 3. The exact cycle to first order

The Newtonian Hamiltonian after removing the center and dividing
both Hamiltonian and symplectic form by `μ` is

```
 h₁+h₂+μR,    h_i=|p_i|²/2−1/r_i,    R=|p₁+p₂|²/2−1/d.       (3)
```

It gives `q̇_i=p_i+μ(p₁+p₂)`, `ṗ_i=−q_i/r_i³+μ(q_j−q_i)/d³`.
See [Robutel–Pousse (1), (7)–(10)](https://arxiv.org/pdf/1304.1048)
for the indirect term and common-phase average. We use an exact
clock return, not an indefinitely iterated averaged Hamiltonian.

### Boundary coordinates without a singular orbital plane

Work near the two radial unit ellipses with perpendicular periapsis
axes and mean anomalies `π/2,−π/2`. Pericenters are separated and
the radial rays are perpendicular. At the boundary both radii
are positive. Use

```
 I_i=h_i+1/2,     A_i=(1−2I_i)^(−1/2),
 J_i=q_i×p_i,     P_i=unit(p_i×J_i−q_i/r_i),
 e_i=√(1−|J_i|²/A_i²),      ℓ_i=θ_i−e_i sin θ_i.
```

Write `Z` for the eight shape coordinates of `(P_i,J_i)`, using
local coordinates on the unit sphere and the perpendicular plane.
There is no division by `|J_i|`. In the launch formulas use
`(J_i×P_i)/A_i` instead of `G Q`, scale position by `A_i²`
and velocity by `1/A_i`, and use `e_i`. Conversely
`e_i cos θ_i=1−r_i/A_i²`, `e_i sin θ_i=q_i·p_i/A_i`.
These give inverse analytic boundary charts, also at `J_i=0`
by the same formulas. Use local anomaly lifts and replace the
two anomalies by

```
               ψ=ℓ₁−ℓ₂,          χ=(θ₁+θ₂)/2.
```

The determinant is the half sum of the two positive mean derivatives.
Denote the limiting perpendicular radial shape by `Z*`.

By [R30-clock-2 §3](R30-clock-2.md#3-why-the-long-composition-stays-narrow)
the exact length-`P` map, within-cycle `(x,bv,d_ij,b)` and elapsed
time are analytic with fixed complex room around this reference
including `μ=0`. That proof uses only separated reference passages,
not the choices of detuning or launch anomaly there. In particular
one passes each radial limit in its own regular Jacobi variables
and uses `b/r_i=(2+μ)/(1+(2+μ)r_i R_loc)` with the other two
distances bounded below. At the limiting launch both minima are
interior to the cycle, with simple zeros of `q_i·dq_i/dt` in
the regular clock. Their locations and elapsed times are analytic
by the implicit function theorem. This assertion concerns the
regular extension; §5 checks clearance for the real family.

### The cancellation in the clock

Put `D=(I₁−I₂)/ε` and `κ=(I₁+I₂)/μ+R`. The latter is conserved
by (3), and bounded at the launch since `I₁=I₂=0`. Given
`(D,κ,ψ,χ,Z)` in bounded neighborhoods recover `I₁+I₂` from
`I₁+I₂=μ(κ−R)` by analytic implicit inversion. Hence
`I_i=O(ε)` but their sum is `O(ε²)`. The unscaled chart and all
readouts are analytic functions of these data and `ε` down to zero.

At `μ=0` shapes and individual energies are fixed. Over the common
step let the elapsed physical time be `P+δt`. It is `P` for
`I₁=I₂=0` by the kinetic clock, so `δt=O(|I|)`. Subtract one
turn from each anomaly increment. The residual mean increments
are `δℓ_i=δt−3P I_i+O(|I|²)` by mean rate `A_i⁻³`. For the
eccentric increments `δθ_i` use `dt/r_i=A_i dθ_i` and
`ds/dt=(1/r₁+1/r₂+I₁+I₂)/2` at zero mass. Thus

```
 2P = A₁(P+δθ₁)+A₂(P+δθ₂)+(I₁+I₂)(P+δt).
```

These formulas hold on ordinary ellipses and extend analytically
at the boundary. Consequently `Δχ=−P(I₁+I₂)+O(|I|²)` while
`Δψ=−3P(I₁−I₂)+O(|I|²)`; see [phases](../ThreeBody/ReturnSwing.lean).
Restoring `μ` costs `O(ε²)` by regularity. Omitting the eccentric
sum cancellation could leave an unaccounted fast angle.

### The exchange coefficient

On nonradial shapes with `I=0`, define `B_Z(ψ)` by integrating
`R` in (3) over one physical Kepler period `P` with the two mean
anomalies differing by `ψ`. This is an integral, not an average.
The common phase drops out by translation. The coefficient of
`μ` in the increment of `I_i` at fixed cycle start is
`∫{h_i,R}dt=−∂_{ℓ_i} B_Z`: the flow of `h_i` translates its mean
anomaly at unit rate. [exchange](../ThreeBody/ReturnSwing.lean)
checks the instantaneous identity directly from the two equations
of motion, including the star's recoil. Endpoint variation contributes zero because
`h_i` is constant along the unperturbed flow. These differentiations
can first be made separately on each ordinary pair of ellipses.

The derivative `f_Z=B_Z′` has a **uniform analytic extension**:
it is minus the `μ` coefficient of the first energy increment of
the regular cycle at `I=0`. The coefficient is independent of `χ`
and opposite for the two planets by the preceding identity on the
open nonradial set and analytic continuation. Use its local analytic
primitive as `B_Z` up to an irrelevant constant. In particular no
estimate of derivatives of physical momenta at collision is needed.
The energy increment vanishes identically at `μ=0` for every `I`,
so its remainder after the displayed term is `O(μ|I|+μ²)`. Dividing
the difference by `ε` now gives the exact map in the scaled chart:

```
 ψ⁺ = ψ − 3P ε D + O(ε²),        D⁺ = D − 2 ε f_Z(ψ) + O(ε²),
 Z⁺ = Z + O(ε²),                 χ⁺ = χ + O(ε²),    κ⁺=κ.       (4)
```

All bounds hold on fixed smaller complex neighborhoods. The same
regular-map argument extends energy conservation from ordinary
starts. In particular there is no division of an uncontrolled
`O(ε²)` error by `ε` in (4).

## 4. A restoring sign at radial opposition

For the unit radial orbit write `t=u−sin u`, `r(t)=1−cos u`,
`S(t)=sin u`, extending periodically. The squared radius
`R₀=r²` is `C¹` with derivative `2S`, including at the contact:
`r²=O(|t|^(4/3))` there. We claim that at `Z*`, up to a constant,

```
 B(ψ) = −∫₀ᴾ (R₀(t)+R₀(t−ψ))^(−1/2) dt.                      (5)
```

Indeed the self kinetic integrals are constant by the Kepler
energy and `∫dt/r=P`. The cross kinetic integral tends to zero:
the radial velocities lie on perpendicular axes. To justify this
limit, near either pericenter the other velocity is uniformly
bounded. On a physical window of length `2η` the integral of the
fast speed is `O(√η)` by Cauchy–Schwarz and its fixed full-period
kinetic integral. Outside the two windows convergence is uniform.
For the direct potential the positions converge uniformly by
continuous inversion of the strictly increasing limiting mean
map on a period, and the mutual gap stays positive. Subtract
the value at `π` before taking the limit. The analytic `f_Z`
of §3 converges uniformly nearby and integrating it gives exactly
the same difference as (5).

The function (5) is even around `π` by periodic autocorrelation
symmetry. Translate time so the first argument is `t+ψ` before
taking one derivative, then translate back:

```
 B′(ψ) = ∫₀ᴾ S(t) / (R₀(t)+R₀(t−ψ))^(3/2) dt,
 B″(π) = ∫₀ᴾ 3 S(t) S(t−π) / (R₀(t)+R₀(t−π))^(5/2) dt < 0.  (6)
```

Only first derivatives of squared radii occur. The denominator
is uniformly separated from zero for `ψ` near `π`, and the two
sines have opposite signs on the open half periods.
[curvature](../ThreeBody/ReturnSwing.lean) proves differentiation
under the integral and strict negativity given these bounds and
the squared-radius derivative. This sign is for the nearly radial
perpendicular problem, not the circular approximation of
[Prieur–Robutel (30)–(33)](https://arxiv.org/pdf/2604.00623).

## 5. Many actual swings

For fixed shape the leading vector field of (4) has first integral

```
  J = 3P D²/4 − B_Z(ψ) + B_Z(ψ_c(Z)),
```

where `ψ_c` is the analytic continuation of the maximum at `π`.
Indeed `ψ̇=−3P D`, `Ḋ=−2 f_Z(ψ)` with the dot here in slow
time ([invariant](../ThreeBody/ReturnSwing.lean)). By (6) this
is a strict quadratic minimum of `J` at `D=0, ψ=ψ_c`. Use the
coordinate

```
 X = (ψ−ψ_c) √((B_Z(ψ_c)−B_Z(ψ))/(ψ−ψ_c)²),   Y=√(3P/4) D.
```

The removable quotient is analytic and positive near the center.
On a small **fixed annulus** `0<J₋≤J=X²+Y²≤J₊`, ordinary polar
angle has positive analytic speed: the field is
`(Ẋ,Ẏ)=2√(3P) X_ψ (−Y,X)`. Normalize by integrating reciprocal
speed around the circle and dividing elapsed time by the period,
then multiplying by `2π`. This gives a periodic analytic angle
`φ` with constant leading speed `ω(J,Z)` bounded above and below
by positive constants. Compactness and the nonvanishing derivative
give a uniform complex strip and inverse. No assertion of a
canonical normalization or an invariant torus for the true motion
is needed.

Choose the annulus with the limiting launch in its interior:
`D=0`, `ψ=2(θ−sin θ)>π` and `χ=0`. For large `N` the true
launch is inside with fixed margins. Taylor expansion of the
angle and integral in (4), **including** changes of shape, yields
(1) with `y=(J,Z,χ,κ)`. It matters that `B_Z` uses the current
shape, not just its radial limit. Replacing the shape by its
limit could cost more than `O(ε²)` in a step.

By §1, through `2c N³+2` cycles for small enough `c`, all real
boundaries remain in the chart, actions and shapes change by
`O(c/N+N⁻⁴)`, and real phase increments lie between two positive
constant multiples of `ε`. The one-cycle time stays between 5 and
8 by shrinking the chart around the unit ellipses. Hence the arc
through `H` includes `Θ(N³)` full cycles and `Θ(N)` slow turns.

**No real collision.** Until first contact the exact torque
[R30-clock-2 (7)](R30-clock-2.md#3-why-the-long-composition-stays-narrow)
gives `|Δ(q_i×p_i)|≤C μ` per cycle including any partial cycle:
`b(p₁×p₂)` is regular in the passing Jacobi chart. Thus the total
change is `O(c/N+N⁻⁴)`. Take `c` small compared with the initial
angular momentum coefficient `NG→2`. Both magnitudes stay between
positive multiples of `1/N`. As in that proof, bounded local pair
energy gives `|q_i×p_i|≤C√r_i` in a passage, and the simple radial
minimum has `|X_pair×V_pair|²=2(1+μ)r_i+O(r_i²)` with
`|X_pair×V_pair|=O(1/N)`. These give both claimed radius bounds.
The other lengths are separated on each passage; outside them the
reference gaps have a fixed margin. This continues ordinary motion
throughout the required interval and identifies the analytic
cycle composition with the true motion.

**Physical observation.** At `I=0, μ=0` the two next pericenters
from the boundary occur at times `P−ℓ₁` and `−ℓ₂`. Thus the
interval is `P−ψ`. In (4) the per-cycle physical observable is
`W=P−ψ+O(ε)` uniformly by regular dependence at the two simple
minima. On the fixed annulus two open angular arcs have `ψ−π`
of opposite signs separated from zero by a fixed amount, since
`Z→Z*` uniformly. Two other arcs have `D` of opposite signs
bounded away from zero. The real increments are positive and
`O(ε)`, so no such arc is skipped on a full turn. This proves
the physical excursions and energy exchanges, even though the
two initial Kepler energies are exactly equal.

**Prediction.** Section 1 gives the all-precision widths of
`(x,bv,d_ij,b)` in the common clock. For the growth budget, the
initial change of variables costs at most a power of `N`, including
`1/μ` for `κ`, `1/ε` for `D` and `1/√ε` for the narrow parameter
disks. These are full-dimensional neighborhoods. Each cycle time
and the partial elapsed time have the same analytic bounds as
the records. Summing their derivatives over `O(N³)` cycles is
still polynomial in `N`. At fixed physical date the implicit
correction to clock time divides by `b≥c₁/N²` by (1) of
R30-clock-2 and the velocity bounds. Undoing `bv`, differentiating
the bounded within-cycle records and adding the affine center
still cost only powers of `N`. Thus the physical state, inverse
lengths and all launch variations have log size `O(m)`; a fixed
polynomial budget in input length suffices. Apply the general
[kinetic-clock learner](R30-clock-2.md#1-prediction-rule-for-arbitrary-positive-masses)
including its unknown stopping time search. Its bit bound is in
`m`, date length and `p+1`, **not** polynomial in the number of
cycles. The angle and annulus prove the hypotheses, not data
required by the algorithm.

## 6. Boundary of the result

We have replaced bounded motion of the scaled return state over
the full date by bounded drift **after separating a periodic
response**. The comparison with (2) explains why this goes farther.
It is a sufficient condition for fast prediction, not a necessary
condition or a hardness test. The masses vary with the query and
the proof stays on regular slow levels away from a separatrix.
At `n` of order `ε⁻²`, the estimate `n² ε³` alone can be large.
Can the accumulated frequency change itself be removed from the
state that must be learned, while still recovering the physical
date? A failure to bound that phase in one representation would
not establish computational hardness.

The regular return, identification of the averaged force, annulus,
analytic width and bit estimates are paper arguments. Lean checks
the instantaneous energy transfer, radial integral sign under the
stated derivative and separation hypotheses, first-order clock
cancellation, leading energy identity and discrete shear bound.
