# R20a-return · What do two return times tell us?

Version 1 · 22 December 2026 · TB-92, TB-233 ·
[Comparison](../PRIOR_WORK.md#tb-92--physical-return-clocks-at-one-fixed-kick) ·
[Lean](../ThreeBody/KickReturn.lean) · [Contract](../scripts/contracts/KickReturn.lean)

**One launch before all dates.** Set `G=1`. Take any sufficiently
small positive rational `e`, fixed henceforth, and in body order take

```
m = (20/7, 2/7, 20/7),      q = (−e₁, 0, e₁),
u = (e₂−e e₃/21, 20e e₃/21, −e₂−e e₃/21).
```

Write `tᵢ` for the physical times of successive upward crossings of
the outer pair's plane by the middle body, `t₀=0`, `i∈ℤ`. Put
`τᵢ=tᵢ₊₁−tᵢ` and `D(i,k)=tᵢ₊₂ₖ−2tᵢ₊ₖ+tᵢ` for `k>0`.

**Results on paper.**

1. The crossings are globally indexed and uniformly transverse for
   each launch. There are absolute `c,C>0` such that for every `i`,
   `c e² ≤ max(|D(i,1)|,|D(i+1,1)|) ≤ C e²`. The decaying bound of
   [R7-ray](R7-ray.md) cannot hold here, even for stride one.
2. Two consecutive durations determine the reduced state at the
   first crossing, on a whole disk containing every crossing. This
   uses the **physical** section. On a normal-angle section the
   leading observable used in the proof would disappear.
3. Suppose for some finite `d`, translation by `α` has dense orbit
   on `ℝᵈ/ℤᵈ` and `τᵢ=f(iα)` for a real analytic scalar `f`.
   Then one algorithm from the rational launch, signed rational `T`
   and unary `p` gives the 18 Cartesian entries at `T` within joint
   Euclidean error `2⁻ᵖ` in `poly(1+bits(T)+p)` bit work per fixed
   launch. **No samples, slope, divisor bound or timing function
   supplied.** This implication uses [R30](R30.md) in a different
   independent variable; it can learn a compressed history. With
   subexponential divisors there is also a physical-time phase
   construction (§6).

The third hypothesis is **not proved for any such rational kick**.
Nor do we settle boundedness of `D` over *all* strides. These two
tests differ: an analytic observable over a rotation need not have a
bounded primitive without additional control of the divisors.

## 1. Crossings and the bounded-error question

Use [R20a-drift §§1–2](R20a-drift.md), with unscaled height `z`,
vertical speed `w`, half-base `r`, radial speed `u`, side
`d₀=√(r²+z²)` and clockwise azimuth `θ`. The exact equations are

```
r' = u,  u' = 1/r³ − 5/(7r²) − 2r/(7d₀³),
z' = w,  w' = −6z/d₀³,  θ' = 1/r².
```

The ordinary compact energy level at `h=e²/42` gives `r,d₀∈[1/2,2]`.
The vertical pair never vanishes by uniqueness. In the unwrapped
phase `σ=arg(w+i z)` from zero,

```
dσ/dt = N/B,     N=w²+6z²/d₀³,    B=w²+z²,    1/2 ≤ N/B ≤ 64.
```

Thus each `2πi` is attained exactly once and gives `z=0,w>0`.
For a uniform speed margin use the fixed-order trapping in
[R20a-drift (4),(6)](R20a-drift.md#2-trap-the-launched-actions-at-every-time),
say order three. The two actions there satisfy `x=x₀+O(h³)`,
`x₀=(6/161)²e⁴/2+O(e⁵)`, `y=h+O(h²)` on the whole line.
Inverting the near-identity normalization gives `r−1,u=O(e²)`;
energy then gives `(w²+6z²)/e²=1+O(e²)`. In particular `w≥e/2`
at every upward crossing. This also bounds the reciprocal of `B`
for each fixed launch.

**Exact criterion.** If `|D(i,k)|≤M` for every `i,k`, there is
one `λ` with `|tᵢ−iλ|≤M` for every signed `i`. Indeed
`g(i)=limₙ t_(2ⁿi)/2ⁿ` exists by doubling, with total tail ≤`M`.
Passing to the limit kills the centered second difference for all
integer centers and strides. Thus `g(i)=i g(1)`; `λ=g(1)` is unique.
Conversely an error ≤`M` gives discrepancy ≤`4M`.
[Lean](../scripts/contracts/KickReturn.lean) proves both implications.
Equivalently `σ(t)−2πt/λ` is bounded: interpolate between crossings
using the two speed bounds. On a minimal compact section closure the
[Gottschalk–Hedlund theorem](https://arxiv.org/pdf/1107.5083) then
gives `τ=λ+F∘P−F` with `F` continuous, where `P` is first return.
Minimality is not a consequence of confinement. Even a known bound
`M` would give only `M/n` accuracy from `tₙ/n`, with no fast access
to `tₙ` yet established.

For each *fixed* order `j≥3` and sufficiently small `e` depending
on it, the normal vertical angle advances at
`ν₀+Oⱼ(hʲ)`, `ν₀=√6 K_y(x₀,y₀)` by (6) and the remainder gradient.
At upward crossings that angle is a fixed phase modulo `2π` up to
`Oⱼ(e²)`: the transformation respects vertical sign reversal
(choose the nonresonant generators with this symmetry), so the
vertical correction is `O(e·e²+e³)` in Cartesian variables.
The winding is one per crossing, by closeness to the normalized
physical oscillator phase `arg(w+i√6 z)` throughout. Therefore

```
|tᵢ₊ₖ−tᵢ−2πk/ν₀| ≤ Cⱼ(e² + k hʲ).
```

This controls the discrepancy uniformly in the starting index but
cannot be optimized over unbounded orders at fixed kick.

## 2. Two successive durations

Now use the **scaled** variables of [R20a-kick §§2–3](R20a-kick.md#2-remove-the-forced-radial-oscillation):
`δ=e²`, `Z=z/e`, `V=w/e`, and

```
a = (r−1)/δ − (33Z²+6V²)/161,    b = u/δ + 6ZV/161.
```

The pure vertical quadratic part of the radial change is exactly
the displayed subtraction by R20a-drift §1. All other nonlinear
terms in these radial coordinates before scaling are `O(e³)` or
smaller. Consequently at every crossing
`a²+b²=(6/161)²+O(e)`, including at arbitrarily late times. Work
on the disk `a²+b²≤(1/8)²`. At `Z=0` solve energy for `V` near
`1` by the analytic implicit function theorem: the equation is
`V²+21δ[b²+(a+6V²/161)²/r²]=1`. This parametrizes the section.

Let `P₀=2π/√6`, `c=cos P₀`, `s=sin P₀`,
`R(a,b)=(ca+sb,cb−sa)`, and denote the second component of
`Rʲ(a,b)` by `bⱼ`. The next three returns on the disk have
`(a,b)ⱼ=Rʲ(a,b)+O(δ)` for `j=1,2,3`. Indeed the scaled field
extends analytically through `δ=0` by cancellation of its removable
quotients, and there it is two uncoupled oscillators of rates
`1,√6`. Finite-time dependence and simple zeros give these estimates
in `C¹` on the disk, working on a slightly larger open set. The
increasing physical phase fixes the first-return branch.

For the timing coefficient use the argument of the corrected mode
`V+i√6 Z + δ(Vcorr+i√6 Zcorr)` of R20a-kick (5).
[Kick.normalize](../ThreeBody/KickNormal.lean) gives rate
`√6(1−κδ)+O(δ²)`, `κ=753/5152`, because `V²+6Z²=1+O(δ)`.
At an upward crossing `Zcorr=−36 b V/23`. The argument there,
relative to the whole turn, is `−δ√6 (36/23)b+O(δ²)`.
Subtract, retaining the two endpoint terms:

```
τⱼ = P₀(1+κδ) − δ (36/23)(bⱼ₊₁−bⱼ) + O(δ²),    j=0,1,2.     (1)
```

Here `j=0` means the chosen start, not necessarily launch. The
remainders are `C¹` by the same finite analytic dependence. There
is no iteration of these error bounds over the past.

The two linear differences in (1) have matrix

```
   −s             c−1
   s−2cs          c²−s²−c
```

of determinant `2s(1−c)≠0` since `1/√6` is irrational. Subtract
the constant pair and divide by `−δ·36/23`. The derivative is
uniformly close to this fixed matrix. Integration along line
segments in the convex disk gives a global lower Lipschitz bound
by half its smallest singular value. Thus the inverse is analytic
on the open image and costs `O(1/δ)` in **scaled** input sensitivity.
Only the reduced crossing state follows, not absolute azimuth.

Finally `b₂−2b₁+b=2(c−1)b₁`, and similarly for the next triple.
By [projections](../ThreeBody/KickReturn.lean),
`2(b₁²+b₂²)≥s²(a²+b²)`. The positive lower bound on the free mode
proves the two-sided assertion about `D(i,1)`. In particular no
affine clock can give `o(e²)` uniform date error as `e→0`.
This does **not** imply growth for large strides.

## 3. From an unknown timing sequence to a circle

Under hypothesis 3 apply the inverse of §2 to
`(f(ξ),f(ξ+α))`. It is defined on the entire torus: all sampled
pairs belong to the image of a compact subdisk strictly inside the
disk, and density gives the assertion. The resulting analytic map
`K` satisfies `P K(ξ)=K(ξ+α)` by continuity, with `K(0)` exactly
the launch. It is nonconstant by §2.

Quotient by the closed group of translation periods of `f`.
The quotient of a torus by a closed subgroup is a torus (equivalently
use a basis of the lattice generated by the Fourier support).
The induced `K` is injective: equal states give equal future
durations, hence a period by density. It is immersive: a vector
in its derivative kernel stays in the kernel at every translated
point by the return equation. It then kills `Df` everywhere, so its
whole line consists of periods. The remaining dimension is one:
an immersion into the plane has dimension at most two, and in
dimension two its image would be open and compact. Thus we have
an embedded analytic circle through the specified point conjugate
to an irrational rotation. Conversely any such circle inside the
section disk gives hypothesis 3 by restriction of the analytic
return time. This equivalence exposes the missing dynamical step;
the surrounding invariant curves of TB-137 cannot supply it.

## 4. Running the oscillator instead of the physical clock

Use `σ` of §1 as independent variable, with either sign. The
reduced four-dimensional field is the physical one times `S=B/N`.
Adjoin `dt/dσ=S`, `dθ/dσ=S/r²`, both starting at zero. We never
need a periodic primitive of either rate. Use a rational polynomial
lift with four extra coordinates

```
R=1/r,   D=1/d₀,   J=1/N,   L=1/B,       S=B J.
```

Differentiate the definitions, in order, as polynomial rules
`Ṙ=−R²ṙ`, `Ḋ=−D³(rṙ+zż)`, `J̇=−J²Ṅ`, `L̇=−L²Ḃ`,
using `N=w²+6z²D³`. Initial values are rational. In a neighborhood
of the graph one can replace these four variables by the constants

```
1/R−r,  1/D²−r²−z²,  1/J−N,  1/L−B.
```

**Uniform analytic transport.** In phase time the section return
always takes `2π`. Suspend the circle by flowing from `K(ξ)` for
`s` phase units. With `ξ` replaced by `ξ−αs/(2π)` this is periodic
in `s` and analytic, including across the seam by the return
identity. The state on this two-torus therefore translates with
constant rates `(α/(2π),1)`. Compactness gives a fixed complex
strip. The lift variables, rates and their derivatives are bounded
analytic functions there, except for the two integrals themselves.

For clarity, the first variations on this strip have polynomial
growth for **all** directions of the ten-dimensional lift:

* On the fixed-energy section the return preserves `dr∧du`: the
  physical Hamiltonian form is `dr∧du+dz∧dw/21`; a variable return
  time adds only flow columns pairing to zero on energy tangents.
  Use `K'` in the `(r,u)` chart and its quarter-turn divided by
  `K'ᵀK'` as a determinant-one frame. The chart is regular since
  `w>0` there. The return derivative in these frames fixes the first
  column and has determinant one. Its upper shear is bounded on a
  smaller strip, hence grows at most linearly in either direction.
* Allow the energy to vary, using energy itself as a transverse
  coordinate. Its row is constant and the forcing into the preceding
  pair is bounded per step, giving quadratic growth. The remaining
  fourth direction is the phase-time flow column, transverse to the
  section and transported exactly. The full time-`2π` derivative
  preserves the section tangent space even off the chosen energy,
  since phase speed is identically one. These identities extend by
  analyticity. Entry and exit pieces of bounded phase length have
  bounded transport and inverse, uniformly on a smaller strip:
  take the real offset to the nearest seam and handle the small
  imaginary offset by a bounded local complex flow. Thus the argument
  works for arbitrary real lags and complex initial torus phases.
* Constant reciprocal offsets add bounded forcing to the four
  equations; the two integral coordinates add two rows of quadratures
  and no feedback. Variation of constants gives a bound
  `C(1+|s|)⁴` on subinterval transport and its inverse. The changes
  of coordinates at the ends are bounded for this fixed kick.

At a cut of a phase horizon `H`, a row at lag `v` is evaluation
of the translated torus map, plus initial integral values and
integrated rates. A fundamental-matrix row uses the lag transport
times the matrix at the row start. All lag functions of the initial
torus phases are analytic on a common strip and bounded there by
`poly(1+H)`, uniformly over the lag. Truncating their two-variable
Fourier series at `O(1+k+log(1+H))` gives error `2⁻ᵏ` even after
the starting factors, by increasing the constant. Real and imaginary
parts of the coefficient functions of `v` give polynomially many
common profiles. No divisor or visit time has entered.

## 5. Acceptance and inversion at a signed date

Apply [R30 §§2–5](R30.md#2-local-norms-and-budgets) on a signed
rational phase interval. Its local Taylor, perturbation, rounded
fit and determinant counting arguments use fixed polynomial degree,
bounded log sizes and widths just established. Replace 21 coordinates
and 22 roots by 10 and 11. There is one field-specific inverse rule
to change in the final independent check.

In the offset coordinates the determinant of transport is `S_end/S_start`:
the physical four-field is divergence free, multiplication by `S`
adds the logarithmic derivative of `S` along the new field, and
the other diagonal blocks are identities. The offset coordinate
change has absolute Jacobian `2/(R²D³J²L²)`. Hence in the lift put

```
M = B J R² D³ J² L²,          det U = M_end/M_start.
```

Use the adjugate times `M_start` times the polynomial
`L N r² ((r²+z²)D)³ N² B²` at the candidate endpoint (pointwise
along the record). [Lean](../ThreeBody/KickReturn.lean) checks
that this last factor is `1/M` on the graph. This is a fixed
polynomial rule, so the broken-norm estimates transfer. Acceptance
still tests inverse and differential residuals independently.
Starting on the exact graph, the reciprocal identities persist by
uniqueness; bounded lifted continuation excludes a zero denominator.
R30's scheduling charges failed candidates and all verification.

For small kicks the bounds on `r,d₀` used in §1 can be checked in
advance, e.g. require `e≤1/4`: energy gives
`(1−1/r)²+4/7(1/r−1/d₀)≤e²/21`. Thus `1/64≤S≤2` everywhere.
Bracket the phase of `T` by `0,64T` in the appropriate order.
At each dyadic midpoint ask for absolute error `η` in the integrated
time. If the enclosure straddles `T`, the phase error is at most
`128η`; otherwise retain the indicated half. Stop also at bracket
width `η`. The zero midpoint is immediate. Each tested rational has
`O(1+bits(T)+log(1/η))` bits, with that many calls. The field and
angle rates on the energy box have absolute constant bounds, as
does the differential of the physical decoder there. Choose
`η=2^(-p-C)` with a fixed guard by interval bounds on these formulas.
Evaluate the final reduced state and azimuth with the same guard,
then [decode](R20a-kick.md#1-exact-physical-reduction) with unscaled
`z,w`. Binary angle reduction needs `O(1+bits(T))` extra bits
since `|θ|≤4|t|`. This proves the cost claim, including all queries
near exact returns. We never ask which side of a crossing contains
the true date.

## 6. When a physical-time phase suffices

As an alternative, suppose the remaining circle rotation satisfies
`log⁺(1/‖nα‖_{ℝ/ℤ})=o(|n|)` for nonzero integers. Dividing the
nonconstant duration modes by `exp(2πinα)−1` gives an analytic
`F` on a smaller strip with `τ=λ+F∘P−F`, `λ` the mean. The
physical suspension is conjugate to the constant roof by adding
`F(ξ)` to the elapsed coordinate: at its top this gives
`λ+F(ξ+α)`. This is a diffeomorphism of the suspensions, even if
the shifted coordinate leaves the chosen fundamental domain.
The resulting physical torus is an immersion by transversality and
uniqueness, with launch phase translated to zero and frequencies
`2π(α,1)/λ`. These satisfy [R9](R9.md)'s subexponential condition.

Apply the [pinned-torus construction §§2–6](../paper/pinned-torus.pdf)
to the reduced four-dimensional Hamiltonian in canonical variables
`(r,z,u,w/21)`. Its two tangent columns are Lagrangian: the pulled
back symplectic form is constant by density and exact, hence zero.
The analytic dual frame leaves a shear whose nonconstant modes
have analytic primitives by the same divisor test. This supplies
the polynomial-in-time fundamental matrix required by R9. The field
has only inverse powers of `r` and `d₀`; the positive-gap binomial
checks apply unchanged. The launch-pinned Fourier solve, free
frequencies, enumeration and adjoint test thus apply in dimension
four. For azimuth integrate `1/r²` of the certified approximant:
approximate by the same geometric expansion on its verified box,
then integrate each time mode by `T·(exp(ix)−1)/(ix)` at `x=T k·ω`,
using the removable value or the power series for `|x|≤1`.
The candidate frequencies are rational. Choose the state tube and
rate truncation smaller by `O(1+bits(T))` bits to pay for `|T|`.
This yields a conditional phase readout without a table of turns;
no theorem asserts verified identification of a unique basis.

**Limits.** The search constants may depend on the fixed launch.
The delay inverse is a proof witness, not an algorithm reading
future timings. §§3–6 give consequences of a scalar pattern,
not a procedure for inferring that pattern from finitely many
crossings. [R20a-annulus](R20a-annulus.md) tests a common clock on
nearby launches. The single-orbit discrepancy and unconditional
launch-only prediction on this family remain open.
