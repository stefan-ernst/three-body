# R18-sign · One missing sign changes the last return

**TB-95 · [Version 1](https://github.com/stefan-ernst/three-body/blob/3da606605018ec2e16a2533e77883db3ac148577/research/R18-sign.md) · 18 December 2026** · [Register](../RESEARCH.md) ·
[Comparison](../PRIOR_WORK.md#tb-95--the-missing-radial-sign) ·
[Lean reductions](../ThreeBody/ReturnSign.lean)

**Question.** Suppose we know all positions, the full motion of the
third body relative to the binary, the binary's energy and angular
momentum, and a short interval for its mean anomaly. Must all compatible
escaping launches admit the same factor-two last-visit window?

**No, even if the interval is exponentially short in the number of
returns.** The two launches below differ only in whether the binary
is expanding or contracting. Both escape with the same survivor pair.
At one common integer date their diameters differ by order the date
itself. This is an obstruction to throwing away launch information,
not a time lower bound for reading the original rational data.

## 1. Domain and theorem

Use [R18's event](R18.md#event-and-domain), `G=1`, threshold 3 and
fixed positive rational masses `(ε,1,1)` as in [v3 §1](R18-chain.md).
Label the bodies `0,1,2`. Take rational starts of the form

```
             position       velocity
0            (0,0,z)        (k,0,p)
1            (r,0,0)        (s,t,0)
2           (-r,0,0)       (-s,-t,0).
```

Fix a sufficiently small positive dyadic `z`. Take `r,t,p>0`, `k>0`,
`D(0)<3`, and an elliptic osculating binary of nonzero eccentricity
with mean anomaly in `(-π/4,π/4)` about periapse. These launch tests
do not refer to the answer. The motion is spatial: the initial triangle
spans the `xz` plane and the relative base velocity leaves it. The
outer transverse speed `k` breaks axial symmetry.

Give the observer the **exact** tuple

```
V = (r,z,t,k,p,s²)
```

and any valid closed interval for the signed binary mean anomaly.
The interval is an enclosure, not a code chosen to reveal the sign.
Ask for `0<L≤τ₃<U≤2L` with rational ends, where `τ₃` is the greatest
nonnegative time with diameter at most 3. Even restricting correctness
to the ordinary escaping inputs below, one cannot always answer.

**Paper theorem.** For every sufficiently large integer `b`, `H=4^b`, and **every**
integer `n≥1`, set `T=H^(3/2)`. There are two such launches of bit
length `O(n log H)` with identical `V` and nonzero opposite `s`.
With constants independent of `H,n`:

1. The short and long branches make respectively `m=n` and `m=3n`
   prescribed outward flights of height `Θ(H)` followed by inward
   returns and close encounters. At each encounter the two distances
   from body 0 are below `3/2` and the base distance lies in `(3/2,5/2)`.
   Both futures are collision-free. Body 0 eventually recedes linearly
   from the bounded, separated pair 1–2. On each branch

   ```
   12 m T < τ₃ < 13 m T.
   ```

   Thus `[12mT,13mT)` works separately and no common report works.
   The counts concern these long flights, not every crossing of `D=3`.
2. The anomalies are `±θ` and

   ```
   (c H^(-5/2))^n ≤ |θ| ≤ (C H^(-5/2))^n.                 (1)
   ```

   The same bounds with changed constants hold for `|s|`. In
   particular a common dyadic interval centered at zero can have
   radius `2^(-(5/2)n log₂ H + O(n))`.
3. At the single **preassigned integer** `20 n T` the two diameters
   differ by at least `c n T`. Thus even a fixed-accuracy prediction of
   all positions from these observations fails.

For the exact match, the binary reduced kinetic energy is `s²+t²`,
its potential `−1/(2r)` and its angular momentum `(0,0,2rt)`. The
outer Jacobi state is exactly row 0; in particular the radial speed
is `p`, the monopole energy per reduced mass is
`(k²+p²)/2−(2+ε)/z` and specific angular momentum is `(0,zk,0)`.
The true potential, center state, linear momentum, total energy and
total spin agree as well. The Kepler action and eccentricity follow
from binding and spin. All of `V` costs just extraction and one
rational square. Equality of the derived quantities needs no rounding
of a square root or phase. The binary eccentricity **vector** and
signed distance derivative were not supplied.

## 2. Two shooting graphs

We use [v3 §§1–4](R18-chain.md#1-sections-and-the-central-crossing)
on **real axial references** only, with its fixed internal energy
`−1/4`, base spin `2ℓ` and `k=0`. Recall the ingredients:

* At a central passage reflect the height for the next flight and
  use `c=(φ,p_c)` (binary mean anomaly and positive crossing speed).
  The maps to the next outward and previous inward sections at
  absolute height `S` are `O=(α,w₊)`, `I=(β,w₋)` in local lifts.
  Here `w` is outer specific monopole energy. At `c*=(0,p*)`,
  `L=w₋−W⁻(β)` and `R=w₊−W⁺(α)` form nonsingular coordinates, where
  `W` denotes parabolic energy. `R_p≠0` and the zero graph `p_s(φ)`
  has strictly negative slope at zero: differentiate the cosine
  integral in v3 §1, use its positive sine integral and continue to
  small positive mass. In particular **both** `R_p` and `R_φ`
  are nonzero.
* For launch only, move the section to the fixed outward height `z`
  of §1, keeping `(φ,p)` at that height. Use `O₀,R₀` there. The short
  transfer between sections is smooth and tends to identity in `C¹`
  as `z↓0` by transversality. Thus `R₀=0` has a decreasing graph
  `p_z(φ)` on a fixed small `[-ρ,ρ]`, with both partials bounded
  away from zero in a surrounding box. This step lets the triangle
  be noncollinear without changing the reflection of **launch** phase.
* Prescribe unwrapped high phases `α, β+2πT`. Write `P(α,β),Q(α,β)`
  for the resulting outward and inward energies. For bounded lifts
  the band of v3 §4 brackets these phases with slack. With `h=H^(-5/2)`,

  ```
  P−W⁺(α), Q−W⁻(β) = O(1/H) in value, o(1) in first derivatives,
  c h ≤ ∂β P ≤ C h,               |∂α Q| ≤ C h.            (2)
  ```

  Indeed the phase derivative in initial energy is positive of
  order `1/h` by v3 (2), and the return determinant is bounded by
  section flux. The cross derivatives are its reciprocal phase
  slope and minus the determinant times that reciprocal, respectively.
  The estimates hold through the **whole** intervening lift interval,
  by the same band and uniformity in phase.

Fix a terminal lift `β_g` in the interior of the favorable incoming
arc [v3 (1)](R18-chain.md#1-sections-and-the-central-crossing),
separated modulo `2π` from `β(c*)`. A nonempty open arc allows this.
Shrink the central box to keep that separation. At `β_g` the incoming
energy `Q` is uniformly close to `W⁻(β_g)`; [v2 §4](R18-strip.md#4-why-a-quarter-of-incoming-phases-suffice)
gives a close encounter and a strict escape guard at fixed delay
after it. Reflection of height preserves these tests.

For `m` letters fix `φ` at launch, solve for `p` and the `m−1`
interior sites `c_i`, and write `β_m=β_g`. Use

```
w₊,i = P(α_i,β_(i+1))       0 ≤ i < m
w₋,i = Q(α_(i−1),β_i)       1 ≤ i < m.
```

Use `O₀` at zero. At the last arrival there is no unknown site and
no extra equation: the arriving energy is the shot's `Q`. These
are exactly the section matching conditions; the base action follows
from energy and the free azimuth is integrated from its launch value.

The limiting rows are `R₀` and copies of `(L,R)`. Subtract the
residuals times fixed approximate inverse diagonal blocks as in
[v3 §4](R18-chain.md#4-the-prefix-and-its-two-ends). On sufficiently
small fixed boxes the diagonal iteration derivatives have norm below
`1/4`; (2) makes the sum of the at most two neighbor contributions
below `1/4`. The residual at `(p_z(φ),c*,…,c*)` is `O(1/H)`.
Choose `ρ` small compared with the launch box so all these centers
are well inside and the iteration maps the box into itself (equivalently
use equal small radii about these centers). This proves existence,
uniqueness there and continuous dependence, uniformly in `m`, even
for `m=1`. Write `f_m(φ)` for the resulting speed. It differs from
`p_z(φ)` by `O(1/H)`; the other sites are `O(1/H)` from `c*`.

Now `f_n(φ)−f_(3n)(−φ)` is positive at `−ρ` and negative at `ρ`.
At a zero we have the **same speed** on both branches. The action
equation in v3 §1 is even in `φ` at fixed `z,p`: eccentric anomaly
is odd at fixed action, radius even, and the implicit action is
unique. Thus `r` and `t=ℓ/r` coincide and `s=ṙ` is odd. Its derivative
at zero is nonzero by the same Kepler formulas, since eccentricity
stays positive. Set the base direction to the first axis in both
solutions. This establishes the desired equality before rounding.

## 3. How small is the missing sign?

Compare the two solutions through their first `n` shots. Put
`d₀=2|φ|`, `d_i=‖Δc_i‖` for `0<i<n`, and
`d_n=|β_g−β(c_n^long)|`. The last gap is bounded above and away
from zero. In the following inequalities `x_i=K |Δβ_i|` for `1≤i≤n`
with a fixed large `K`. For constants `a=C h`, `q=c h` one has

```
d₀ ≤ a d₁,            d_i ≤ a (d_(i−1)+d_(i+1))    (0<i<n),
q x_(i+1) ≤ d_i,      d_(i+1) ≤ x_(i+1) + a d_i    (0≤i<n).     (3)
```

Here are the finite-difference details.

* Freeze the neighboring phases in the two rows at an interior site.
  Their derivative in that site stays uniformly close to **one fixed**
  invertible matrix, by (2) and shrinking the box. The same holds for
  the average derivative along a chord, so the inverse is uniformly
  bounded. Changing the neighbors costs `O(h)` times their gaps by
  (2). The scalar version at zero uses the common speed and `R₀,φ≠0`,
  not the partial in speed.
* In the outgoing equation change the arrival phase alone first.
  Its contribution is at least `c h |Δβ_(i+1)|` by the fixed sign
  in (2). Changing the outgoing site in that equation costs at most
  `C d_i`, proving the lower comparison.
* In the incoming equation `|Δw₋,i+1|≤C |Δβ_(i+1)|+C h d_i`.
  Invert the smooth local chart `I` on a smaller neighborhood.
  This gives the last inequality after choosing `K`; for `i+1=n`
  it is automatic. Choose `q` after `K`.

For `a≤1/2`, induction gives `d_(i−1)≤d_i`, hence
`d_i≤2a d_(i+1)`. Conversely `q≤1` and the last two inequalities
give `q d_(i+1)≤2d_i`. Multiplication yields

```
(q/2)^n d_n ≤ d₀ ≤ (2a)^n d_n.
```

This proves (1) on the references, including nonvanishing. No
`n o(1)` error needs to be small: the constants are raised to `n`.
This is why the argument also works for fixed large `H` and
arbitrarily many returns.

## 4. Rational launches, physical time and the tail

Round the four common quantities `r,t,p,|s|` **once** to dyadics
within `2δ`, `δ=H^(-B n)` for a sufficiently large fixed integer
`B`. Keep `z` exact, set the shared `k=δ`, and restore the two
opposite signs. This is `O(n log H)` bits. The lower bound in (1)
absorbs the rounding error even for `|s|`. Binary mean anomaly is
smooth in this compact elliptic chart. For example the semimajor
axis and eccentricity are even in `s`, and the sine of eccentric
anomaly is proportional to `r s` with a smooth positive factor.
Near periapse the cosine is positive. Thus after rounding the angles
are still exactly opposite and comparable to `|s|`. In particular
one may form a common interval using `V` alone by enclosing
`|θ|` from above within a factor of two and reflecting. This uses
`O(n log H)` absolute bits by (1), or simply bound it by a fixed
multiple of `√(s²)` on the compact chart.

For preservation use the **spatial** bounds of [v2 §6](R18-strip.md#6-power-a-return-map-without-following-the-revolutions)
and [v3 §7](R18-chain.md#7-realizing-the-grid-and-pricing-the-discovery).
One high flight including shorter prefixes, clock, compact passage
and transverse section changes costs a factor `H^A` with allowed
input radius at least `H^(−A)` after increasing `A`. Compare the
signed vertical crossings and carry elapsed time separately. Through
`3n` flights and the fixed guard extension the accumulated loss and
reciprocal tube radius are at most `H^(A' n)` by multiplication and
summation. Take `B>A'` with slack. The errors are then uniformly
small throughout, including the turning region. The ordinary tubes,
close passages, strictly outward and inward section crossings and
final strict tests persist. The relative diameter stays `O(H)` up
to the final encounter. Only the reference motion used the axial
equations and the prescribed exact energy.

For clarity about the clock, each high flight advances mean anomaly
by `2πT+O(1)`. On the two legs below `√H` it takes `O(H^(3/4))`
physical time by the corridor estimate. Above `√H` the angular rate
is `1/2+O(H^(-1/2))` by the action equation, bounded base radius
and `w=O(1/H)` through the turn. Compact passages have fixed bounds.
Thus the time per flight including its encounter is `4πT+o(T)`
uniformly. The accumulated rounding error above and the fixed guard
delay fit inside the slack in `[12mT,13mT]`, independently of `m`.

At each final encounter `D<3`. At the guard time `U_m` the outer
radius exceeds 3 and the [six signs](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpaceFlyoutSix.lean)
hold with uniform slack. By compactness the outward speed has a
positive uniform floor. [Window.restart and Window.last](../foundation/WindowTail.lean)
give ordinary continuation, a separated bounded pair, both outer
distances diverging, and `D(t)≥3+v(t−U_m)` for `t≥U_m` with fixed
`v>0`. The last visit exists by closedness on the compact prefix;
no root count, non-tangency at diameter 3 or forecast of later
encounters is assumed. In particular `τ₃` lies between the last
specified encounter and the guard. A common window would force
`τ_long<U≤2L≤2τ_short`, impossible.

At `t=20nT` the short branch has `D≥3+7v nT`, while the long
branch still has `D≤C H`. Since `H/T→0`, the gap is at least
`c nT`. Diameter changes by at most twice the maximum individual
position error. A common prediction must therefore miss one branch
by at least a quarter of the diameter gap in that norm.

## 5. Information and proof scope

An absolute-error oracle for phase can reply zero on both launches
while `2^(−j)` covers `|θ|`. Distinguishing these pairs with guaranteed
correctness needs a query beyond that radius, at
`(5/2)n log₂ H + O(n)` fractional bits. A finer query by a constant
number of bits resolves the sign on this pair. For `n=1` this is
`(5/3) log₂ T + O(1)`; for fixed large `H` it grows linearly in
physical duration. **One exact sign bit** also resolves the ambiguity
immediately: `V` and `s≥0` reconstruct the Cartesian start. A phase
encoding that already separates the two sides of zero supplies such
information. Reconstruction alone does not give an efficient last-exit
algorithm. No lower bound on exact rational string processing follows.

The proof selects witnesses inside the domain, not a sampling law.
To compute them one can solve both joins simultaneously: use `(φ,p)`
at launch, its two limiting rows `R₀(φ,p),R₀(−φ,p)` having determinant
`2 R₀,φ R₀,p ≠ 0` at `(0,p_z(0))`. The same box contraction applies
with this block, avoiding any root-equality test. For `O(n log H)`
target bits, [v3 §7](R18-chain.md#7-realizing-the-grid-and-pricing-the-discovery)
prices `O(n log H)` iterations on `O(n)` finite rows, polynomial in
`n log H` with fixed chart constants. Use a computable interior
terminal phase, e.g. a rational lift in the strict arc. Round dyadic
approximations with slack. This construction uses the specified
encounters; it is not a launch-only shortcut to infer them.

The [end of AI](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/final_motions.md#L260-L278)
already separates bounded motions with one real velocity parameter;
[BD7–8](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/repeated_precision.md#L152-L199)
uses rational velocities with common energy and spin near repeated
collapse. Here even the complete outer state and unsigned binary
radial speed agree, with incompatible **finite** last visits after
genuine far returns. See the [source comparison](../PRIOR_WORK.md#tb-95--the-missing-radial-sign).

`lake build` and `lake env lean Play.lean` check
[ReturnSign](../ThreeBody/ReturnSign.lean): `match_speed` pairs the
graphs, `attenuation` proves the two-sided discrete estimate from
(3), `same` and `resolve` check the exact observation and sign,
`incompatible` excludes a common window, and `endpoint` bounds the
error for a common diameter answer from a linear tail and an upper
reading (absorb `CH` in half the linear gain at the chosen date).
The Newtonian section estimates, their application here and rational
transfer are paper proofs. The general launch-only problem in
[R18](R18.md) remains open.
