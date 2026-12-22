# R30-clock-2 · A common clock for two drifting passages

[Version 1](https://github.com/stefan-ernst/three-body/blob/4e05920d31b97b1dd521a88381d12ecb3ab33bc3/research/R30-clock-2.md) · 22 December 2026 · TB-235 · [Register](../RESEARCH.md) ·
[Comparison](../PRIOR_WORK.md#tb-235--one-clock-for-different-close-pairs) ·
[Lean](../ThreeBody/CommonClock.lean) · [Contract](../scripts/contracts/CommonClock.lean)

**Question.** If two different pairs approach closely, must a clock
that resolves one lose the other? No. One kinetic clock combines all
three inverse distances. In a spatial family of two nearly radial
planets, it gives polynomial-time prediction under the same size
promise as [R30-clock](R30-clock.md). Every option there, including
the planet–planet clock, needs exponentially many profiles. The two
periods differ, and a component of the accumulated torque changes the
orbital angular momentum on its **own scale**.

The useful dynamical condition in this example is a regular one-cycle
map whose displacement, after scaling the energy deviations, is of
order the inverse number of cycles on a fixed complex neighborhood.
This lets one compose the responses over the whole date with bounded
dependence on the scaled starts. The cycles need not be identical.
We prove this for **slow detuning**, not unrestricted relative phases.
The prediction and separation theorems below are paper proofs.

## 1. Prediction rule for arbitrary positive masses

Use the inputs, signed-time convention, free-center removal, intrinsic
span and physical size budget `L` of [R30-clock §1](R30-clock.md#1-input-and-test-on-one-arc).
In particular the bound on the log size of the fundamental matrix,
state and inverse gaps is supplied by value or fixed polynomially
in the binary input length `l`. Write `x,v` for the centered state,
`d_ij` for lengths, and

```
 C = Σ_{i<j} m_i m_j,       K(v) = Σ_i m_i |v_i|²/2,
 b = 1/(1/2 + K(v)/C),      dt/ds = b,        w_i = b v_i.        (1)
```

Add **one** option to R30-clock. Require narrow records `(x,w,d,b)`
in this parameter: at every length `D=2^j`, `j` any integer, the
complete rows `u ↦ Z(iD+u)`, `0≤u≤D`, `i` a nonnegative integer,
for each slot `Z` through the target admit a common real lag space
of dimension `poly(l+|j|+k+1)` to uniform error `2⁻ᵏ` for every
`k≥0`. As before only one option needs to work.

**Claim.** Deterministic prediction of all 18 coordinates to joint
error `2⁻ᵖ` costs `poly(l+L+p+1)` bit work on such families. Neither
the clock choice, the final parameter, the width polynomial nor any
cycle information is given.

**Proof.** On the true orbit with conserved energy `E`,

```
 1/b = 1/2 + (E + Σ_{i<j} m_i m_j / d_ij)/C.
```

This on-orbit change of time is closely related to the classical
LogH rates: see [Mikkola–Merritt (2), (29), (31)](https://arxiv.org/pdf/0709.3367)
and the [parameter comparison](../PRIOR_WORK.md#tb-235--one-clock-for-different-close-pairs).
The issue here is the cost of discovering and reading a long history.

On a fit use instead the polynomial speed

```
 g(b,w) = b²/2 + K(w)/C ≥ b²/2.                                (2)
```

It equals `b` on the graph. [harmonic, floor, on_graph](../ThreeBody/CommonClock.lean)
check both readings. Thus an arbitrarily bad continuation cannot
decrease the fitted time. Neither the sign of the energy nor a
positive lower bound on a *fitted* distance is needed.

For the residual put `v=w/b`, `a_i=Σ_{j≠i} m_j(x_j−x_i)/d_ij³`,
`P=Σ m_i v_i·a_i`. Use

```
 x_i′ = g v_i,        d_ij′ = g (x_j−x_i)·(v_j−v_i)/d_ij,
 b′ = −b² g P/C,      w_i′ = b′ v_i + b g a_i.
```

See [pull](../ThreeBody/CommonClock.lean). Substitute before clearing
by `b² ∏ d_ij³`. In the chart `(x,v,d_ij²−|x_j−x_i|²,1/b−K(v)/C)`
the last four slots are constants, by differentiation
([offset](../ThreeBody/CommonClock.lean)). Before the time change
only the length offsets force the physical equation. In particular
there is no uncontrolled extra variational equation. The chart,
inverse, field, first two derivatives, denominator and reciprocal
are bounded by `2^O(L)` in a `2^−O(L)` tube: use `C,1/C≤2^O(l)`,
`2^−O(L)≤b≤2` and the physical bounds. The initial `b` is rational.

Apply the two-sided transport and time-shear estimate of
[R30-clock §2](R30-clock.md#2-no-reciprocal-history-in-the-learner)
and its §§3–4 with this clearing polynomial and (2). Specifically,
the true residual derivative is the cleared linear ODE; the derivative
change on a small broken `H¹` ball is bounded by `2^O(mesh depth)`
times the radius, since there is at most one differentiated factor.
The small-defect bootstrap divides only before first tube exit and
only through the physical date. The augmented dimension in
[R30-I §7](R30-I.md#7-polynomial-time-on-a-fixed-size-promise)
is now at most 23 instead of 22, still fixed in its polynomial
schedule. All polynomial degrees in the slots are fixed. Integrate
(2) by rational prefix contractions, bisect the first crossing band
on one fit and read the left trace with `v=w/b`. The same early-hit
comparison, last-cell argument and doubling caps pay for the unknown
horizon and all rejected searches. The growth promise is still
needed for soundness.

## 2. A spatial family and the scale of its interaction

Take `N=2^m` large, physical date `H=8N`, and set

```
 masses = (1,μ,μ),        μ=λ/N²,         A_i=1+iδ/N   (i=1,2),
 a_i=A_i²,       e=(1−N⁻²)/(1+N⁻²),       G=2N⁻¹/(1+N⁻²).
```

Here `δ,λ` range over small closed positive intervals
`[δ₀,2δ₀]`, `[λ₀,2λ₀]`, chosen below. Use rational values with
`O(m)` bits. Let `P₁=e₁, P₂=e₃, Q=e₂` be spatial axes. Take a fixed
small positive angle `θ₁` with rational sine and cosine, and `θ₂=π`.
Start with heliocentric positions and **barycentric** planet velocities

```
 q_i = a_i ((cos θ_i−e) P_i + G sin θ_i Q),
 p_i = (−sin θ_i P_i + G cos θ_i Q)/(A_i (1−e cos θ_i)).
 x₀ = −μ(q₁+q₂)/(1+2μ),    x_i=x₀+q_i,    v₀=−μ(p₁+p₂),    v_i=p_i.
```

These rational data span space (`q₁,q₂,p₂` suffice), with `l=Θ(m)`.
The two independent Kepler problems at `μ=0` have periods
`T_i=2π A_i³` differing by `Θ(1/N)`. The full equations are

```
 dq_i/dt = (1+μ)p_i + μp_j,     dp_i/dt = −q_i/r_i³ + μ(q_j−q_i)/d³,
 r_i=|q_i|,                     d=|q₁−q₂|,    j≠i.             (3)
```

Compare [Robutel–Pousse (1)](https://arxiv.org/pdf/1304.1048).
No term of (3) will be dropped in proving the upper bound.

For all these data, with constants chosen sufficiently small:

* The arc is ordinary, with `Θ(N)` passages of **each** planet at
  radius `Θ(N⁻²)`, and the size promise holds with `L=O(l)`. Their
  relative physical timing changes by an amount bounded away from zero.
* The common records of §1 have polynomial width at every precision,
  even allowing arbitrary real row starts for a common lag length.
* For `J₁=q₁×p₁`, the change in its `P₁×P₂` component by date `H`
  is `Θ(N⁻¹)`, whereas `|J₁(0)|=A₁G=Θ(N⁻¹)` and that component
  initially vanishes. Independent Kepler evolution would conserve it.
* There are choices in these intervals for **every** sufficiently
  large `m` for which all options of R30-clock fail at constant
  precision. Section 5 gives the selection argument.

## 3. Why the long composition stays narrow

### A regular cycle

At `μ=0` use the analytic extension of the normalized kinetic energy

```
 K/C = (|p₁|²+|p₂|²+μ|p₁+p₂|²)/(2(2+μ)).
```

In the radial limit `N→∞` the two unit Kepler energies are `−1/2`.
The limiting mean anomalies differ by nearly `π`, so pericenters
are separated, and the two radial rays are perpendicular. The mutual
gap is bounded below by compactness. In fact at `μ=0` for *any*
nearby initial data with both energies `−1/2`,

```
 ds/dt = (1/r₁ + 1/r₂)/2,       Δs over one orbit = 2π.          (4)
```

This follows from `dt=r_i dθ_i` at unit semimajor axis. Start and
end are away from both passages. We show that the length-`2π`
map in `s` is analytic on a **fixed** neighborhood of this radial
start, including the mass parameter at zero.

Away from passages this is ordinary analytic dependence. Around
one passage take Jacobi variables

```
 X=q_i,    V=dX/dt,    r=r_i,   Y=q_j−μX/(1+μ),    U=dY/dt.
```

Then `dV/dt=−(1+μ)X/r³+F`, where
`F=μ((q_j−X)/d³−q_j/r_j³)`, and `dU/dt` is analytic in `X,Y,μ`:
the singular pair terms cancel in the acceleration of its center.
The other two distances stay separated from zero. In `dt=r dτ`
use [R30-clock (4)](R30-clock.md#regular-equations-for-the-proof)
with pair mass `1+μ`: the variables are `X,rV,r,X·V`, pair energy
`h=|V|²/2−(1+μ)/r`, eccentricity vector
`(|V|²−(1+μ)/r)X−(X·V)V`, and the outer state and time. The
constant in the radial acceleration is now `1+μ`. All right sides
are analytic, including at the limiting passage.

For the clock let `E` be the total centered energy evaluated at
cycle start. `E/C` is analytic there by cancellation of `μ`.
In this chart

```
  1/b = 1/((2+μ)r) + R,
  R = 1/2 + E/C + (1/r_j + μ/d)/(2+μ),
  dτ/ds = b/r = (2+μ)/(1+(2+μ)rR).                            (5)
```

This multiplier is regular and positive at the limiting passage
([local_rate](../ThreeBody/CommonClock.lean)). All the readouts
`x,d,b,bv` are regular: the ordinary velocities are linear combinations
of `V,U` with analytic coefficients and `bV=(b/r)(rV)`. Use the
slot `r` for the passing length. At fixed chart switches away from
pericenter recover `V` by division. Finitely many overlapping time
intervals cover the reference cycle, also a little beyond each end.
The constructions agree by ordinary uniqueness on nearby regular
arcs and analytic continuation (nonradial Kepler starts have open
ordinary perturbations in `μ`). They give bounded holomorphic
readouts for a fixed complex neighborhood of the starts and a strip
around the real cycle. Complex squares throughout are bilinear.

### A scaled return estimate

At the cycle boundary take ordinary analytic coordinates `(y,I)`
where `I_i=|p_i|²/2−1/r_i+1/2`; these are independent coordinates
since the radial position derivatives are nonzero. Here `y`
denotes the remaining ten coordinates. Write the cycle map `F_μ`.
By (4), `F₀(y,0)=(y,0)` on the whole neighborhood, first on
nonradial real starts and then analytically. Also `F₀` preserves
`I` for all starts there. On a smaller fixed complex neighborhood,

```
 y⁺−y = O(|I|+|μ|),          I⁺−I = O(|μ|).                    (6)
```

Put `z=NI`. Then a step costs `O((|z|+λ/N)/N)` in `y` and
`O(λ/N)` in `z`. The real launch has `z=O(δ)`. Choose small fixed
radii in `y`, then in `z`, and take `δ₀,λ₀` sufficiently small.
Summing (6) up to first exit keeps a fixed complex neighborhood
of the scaled launches inside the larger chart for **4N** cycles:
`|z|≤|z₀|+O(λ)` and `|y−y₀|≤O(|z₀|+λ)`. See
[cycles](../ThreeBody/CommonClock.lean) for the triangular sum
with `I=|I|`, `Y=|y−y₀|`, `a=O(1)`, `b,d=O(μ)`. The same estimates hold
starting at any of the first `2N` real cycle starts for another
`2N` cycles with uniform smaller radii. The physical duration of
each real cycle stays between 5 and 8 by continuity at (4).

**Ordinary motion and growth.** Until a possible contact, (3) gives

```
 dJ₁/dt = μ (p₂×p₁ + q₁×q₂/d³),                               (7)
```

and likewise with indices exchanged. [torque](../ThreeBody/CommonClock.lean)
checks a component. After multiplying by `b` the parenthesis is
uniformly bounded and analytic: in a Jacobi chart the cross of two
linear combinations of `V,U` uses only `V×U` and `bV` is regular.
Thus `|J_i−J_i(0)|=O(μN)=O(λ/N)` through `2N` cycles. Choose
`λ₀` small so both magnitudes remain `≥c/N`. In the passing chart
`|V|≤C₁/√r` by bounded `h`, `U` is bounded, so
`|q_i×p_i|≤C₂√r`. This rules out contact and gives `r_i≥c′/N²`.
The finite charts and these bounds continue the ordinary solution
past `H`. There is one minimum per planet per cycle near the radial
passage: there `u=X·V` has a simple increasing zero in `s` by the
regular radial oscillator, and `dr/ds=(b/r)u`. Outside that
neighborhood the radius stays bounded below independently of `N`.
At the minimum `|X×V|=O(1/N)` since `|J_i|=O(1/N)` and
`V=(1+μ)(p_i+μU/(1+2μ))`. Hence
`|X×V|²=2(1+μ)r+2hr²` there gives the matching upper bound.
The speed at that point is `Θ(N)`.

The bounded holomorphic iterates give bounded derivatives in the
scaled starts by Cauchy. Returning to launch coordinates costs
`O(N)` for `I↦z`. The summed physical time has derivative `O(N)`
in scaled starts. Inverting at fixed physical time costs at most
`O(N²)` from `1/b`; the bounded readouts and their parameter
derivatives cost at most further powers of `N` on undoing `bv`.
At cycle boundaries use the overlapping extensions. Adding back
the free center proves the physical variation promise in full space.

**Widths.** Write a row start in `s` as `2πn+φ`, `0≤φ<2π`.
Use as its parameters `(y_n,z_n,φ)`. For a real lag `u` compose
`⌊(φ+u)/(2π)⌋` cycles from that start's boundary, then evaluate
the remainder. For a complex neighborhood of a *fixed* real `φ`
freeze this integer at its value for the center and let the
remainder vary analytically, using the overlap on either side.
The radii and bounds are uniform in the lag, since `S<4πN` for
the terminal parameter `S` and the iterates have the above margin.
Cover the bounded real row parameters by constantly many smaller
polydisks. Taylor expansion there to degree `O(k+1)` gives uniform
error `2⁻ᵏ`. Disk indicators times monomials are row coefficients;
Taylor coefficients are common lag functions. This proves polynomial
width at **all** precisions without supplying a cycle to the learner.

## 4. The interaction survives the limit on its natural scale

In (7) project onto `P₁×P₂`. At the radial reference `q_i=−r_i P_i`
the integrand per unit `μ` in physical time is

```
                 −ṙ₁ ṙ₂ + r₁ r₂/d³.
```

At exact antiphase the radial velocities have opposite signs on
each open half period. The integral is strictly positive. It is
finite and continuous in phase at antiphase: in `s` the integrand
has the regular extension just proved, and for the continuity
argument one can start the period away from either passage.
Choose the fixed rational-circle angle `θ₁>0` small enough that
the cycle integral remains positive. After fixing this angle use
small enough neighborhoods and constants in (6) that the integral
per cycle stays bounded below by a positive constant. There are
`Θ(N)` complete cycles by `H`; a partial cycle costs `O(μ)`.
This proves the asserted `Θ(λ/N)` transverse change. In particular
the relative effect does not tend to zero with input length.

## 5. Why all the old choices fail together

We give details since a large physical-time width alone would not
separate the two prediction tests. Write `M=⌊N^(1/10)⌋`. Use the
first `M` successive minima of each star distance, one per cycle.
For measuring their locations use four coordinates:

* physical `t`, with either planet's minima;
* the old star–planet clock `s_j` with the **other** planet `i`'s
  minima, `ds_j/dt=2(1+μ)/(r_j²(1+|dq_j/dt|²))`;
* `σ=N²s₁₂` with planet 1's minima, where
  `dσ/dt=4λ/(d²(1+|p₁−p₂|²))`.

Use a fixed small dyadic row length `D` in these units. In the
physical option this is length `D/H` in the normalized parameter,
and in `s₁₂` it is `D/N²`, both dyadic. All cut indices have
magnitude `O(m)`. Around each selected minimum take a small fixed
passage neighborhood in `s`, where the other two lengths are
uniformly positive. The increments in each applicable coordinate
from the minimum to either end are bounded below uniformly: on
either flank away from the minimum the rates are positive with
positive limiting minima, using `λ≥λ₀`. Choose `D` smaller than
these increments. Each sampled row is complete, lies in this
neighborhood, and belongs to a different row index.

### Locations to the needed accuracy

Compare with Kepler motion at `μ=0` keeping the same `N,δ` and,
in the definition of `σ`, the prefactor `4λ`. Over the first `M`
cycles the common-cycle starts differ from those Kepler starts
by `O(M²μ)` in ordinary boundary coordinates. Indeed the `I`
difference is `O(Mμ)`; the `y` Lipschitz factor for the Kepler
map at fixed `I` is `1+O(1/N)` by its identity at `I=0`. Add
`O(Mμ+μ)` per step and sum. The within-cycle readouts and the
simple minimum locations in `s` obey the same bound.

This comparison of starts also works for the first `N` cycles
with `O(N²μ)=O(λ)` error, since `(1+O(1/N))^N` stays bounded.
In particular the signed **physical interval between the two
minima within a cycle** differs from its independent Kepler value
by `O(λ)` by analytic dependence of that one interval. Between
cycles 0 and `N/2` the Kepler interval (time of planet 2 minus
time of planet 1) changes by `N(T₂−T₁)/2=3πδ+O(1/N)`. Choose
`λ₀` sufficiently small compared with `δ₀`; a fixed fraction of
this drift survives. This comparison does not sum `N` errors in
absolute time.

The old coordinate readings at these minima differ by `O(M³μ)`.
For `t` this follows by summing the bounded analytic cycle costs.
For `σ`, in either passing chart `p_i−p_j=cV−U`, `c=1/(1+μ)`,
and

```
 r(1+|cV−U|²) = r(1+|U|²)+2c²(1+μ+rh)−2c(rV)·U.
```

The right side is regular and nonzero near passage
([cross_rate](../ThreeBody/CommonClock.lean)); use `b` times the
physical rate. For `s_j` at **its own** passage use
`r_j(1+|V|²)=r_j+2(1+μ+r_j h)` and (5). At the other passage
`dq_j/dt=U+μV/(1+μ)`. Replacing this by `U` in the rate costs
`O(μ)` per unit `s` because `v↦1/(1+|v|²)` is globally Lipschitz
on real space and `b|V|` is bounded. The remaining expression
is regular. This last estimate avoids differentiating a singular
recoil at zero mass.

Index the minima by `n=0,…,M−1` and subtract the first reading
in each list. For `t` and the two `s_j` lists the result is

```
       n(2π + B δ/N) + O(M³/N²),                             (8)
```

with a fixed **nonzero** `B` for each list. For physical time
use `T_i`, so `B=6πi`. For `s_j` the Kepler clock over its own
period is

```
 ∫₀²π A_j / (1+(A_j²−1)(1−e cos θ)/2) dθ = 2π + O(N⁻²).
```

The derivative at `A_j=1` integrates to zero. This formula follows
from `dt=A_j r_j dθ` and `|dq_j/dt|²=2/r_j−1/a_j`. After `n`
such periods there is a remaining signed physical lag
`n(T_i−T_j)`. At the first `i` minimum the `j` clock density is
`ρ+O(1/N)` with `ρ>0` its radial limit, and has uniformly bounded
derivative nearby. Taylor expansion gives `B=6π(i−j)ρ`.

For `σ` the corresponding expression is

```
                   n λ B₀ + O(M²/N + M³/N²),                  (9)
```

where `B₀>0` is the radial limiting cycle integral with prefactor
4. Indeed the Kepler boundary starts differ from the radial
reference by `O(M/N)` by (6) and the launch formulas. The integrand
in `s` and the minimum phase vary regularly as above. Sum whole
cycles and include the two partial pieces.

### Separation modulo the row length

Choose `δ` so for every `1≤h≤M` and every `B` in (8),
`h(2π+Bδ/N)` has distance greater than `3N^(−5/4)` from `Dℤ`.
For each `h,B` the forbidden set has length `O(N^(−1/4)/h)`:
the range has length `O(M/N)<D` and the slope has magnitude
`h|B|/N`. The total excluded length tends to zero. Choose `λ`
so each `hλB₀` has distance greater than `3N^(−1/2)` from `Dℤ`.
There are `O(h+1)` forbidden intervals of length `O(N^(−1/2)/h)`
for each `h`, again with total length tending to zero. Both choices
exist on dyadic grids of mesh `N⁻⁴` by enlarging each forbidden
interval by that mesh. This is an existence argument for rational
inputs, not a generator required by the algorithm. The errors in
(8) and (9) leave **at least** `N^(−5/4)` separation between the
within-row minimum lags in each list.

### Rank

For an old option with velocities multiplied by length `d_ab`,
choose the list where the fast star edge is **not** `ab`. This
is possible also for normalized physical time. At the minimum
`|d_ab dq_i/dt|≥cN`, since the multiplying length stays separated
from zero. Keep at least `M/3` rows with a common component of
that size up to a fixed factor. Use their minimum lags as columns.

Off diagonal the time from that row's own minimum is at least
`c N^(−5/4)` in absolute physical time: on the entire neighborhood
the applicable old coordinate has **bounded upper** density in
physical time. There `r_i≥c|t−t_min|` because the radius is
monotone on each side and `dt/ds≤C r_i` on a bounded `s` interval.
Thus the sampled component has magnitude `O(N^(5/8))` off diagonal
by the local energy bound. Even constant absolute error preserves
full rank since `M N^(5/8)=o(N)`; see
[peaks](../ThreeBody/CommonClock.lean). The component is a
difference of two old scaled velocity slots. Their widths at
two bits must sum to `Ω(M)`. The same proof without a multiplier
works for unscaled physical velocities. This is exponential in `l`.

## 6. What this distinguishes

The obstruction in §5 is to a representation, **not** to prediction.
Even a lasting change in the direction of angular momentum and
two drifting peak sequences are compatible with efficient composition.
The positive result uses a bounded total drift in regular coordinates.
It does not cover simultaneous approaches to triple collision, a
full sweep through relative phase, or many successive intervals
of order-one drift. Can the response maps themselves be composed
efficiently when the bounded-drift argument has to be restarted
exponentially often? A loss of width in this clock would not by
itself answer that question.

[R30-clock-3](R30-clock-3.md) goes beyond bounded total displacement:
separating a periodic response permits exponentially many swings
of the physical return interval, provided the accumulated phase
error is controlled on scaled neighborhoods.

Lean checks the speed, its conserved-energy interpretation, derivative
and offset, local cancellations, a torque component, cycle sum and sampled
rank implication. The analytic charts, cycle estimates, selection
of inputs, width and bit-cost theorems remain on paper.
