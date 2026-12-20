# R17a-short · Recover the bin before the long flight

Version 1 · 20 December 2026 · TB-182 · [Comparison](../PRIOR_WORK.md#tb-182--short-scalar-samples-for-the-exact-bin)
· [Lean](../ThreeBody/ShortLabel.lean) · [Contract](../scripts/contracts/ShortLabel.lean)

**Question.** [R17a-label](R17a-label.md) reads the two digits of a
promised row with constant-precision predictions out to half the table
horizon `H`. Can we use just one early scalar trace instead? What
accuracy does that cost?

**Paper theorem.** Yes. In the construction of R17a-label, take the
common analytic and Diophantine budgets below and increase the fixed
`h` if needed. With integral exponent `τ≥4` there are fixed positive
constants `c,C` and an integer `S=C₁ B^(τ+1)` such that:

* Given the depth `B`, the exact label `j=da+b` of **every** promised
  row is recovered from `O(B^(τ+2))` nonadaptive samples of the first
  relative position component on `[0,34S]`, each with arbitrary
  absolute error `≤c S/H`. The grid is the same for all rows. Work
  is polynomial in `B` for fixed-length dyadic replies of the
  indicated accuracy. No other initial or dynamical data are used
  by this scalar decoder.
* At error `C S/H`, even the whole noisy scalar trace on this
  interval need not determine `j`. Thus the required absolute
  precision in this observation model is
  `B−(τ+1) log₂ B + O(1)` bits. In particular fixed precision does
  not suffice, even for adaptive choices of dates in this window.
* Given just the exact relative launch on the marked family, one can
  instead compute the samples in polynomial bit work and return the
  reversible address `(B,k,a,b)` of R17a-label. This uses no distant
  prediction, no other launches and no supplied spectrum. The lower
  bound on observation accuracy does **not** apply when the decoder
  has the exact launch.

Here `δ=2⁻ᴮ`, `d=2ⁿ`, `n=⌊B/2⌋−h`, `H=Ld²`, and `e(x)=exp(2πix)`.
All claims hold for sufficiently large `B`. This is a family theorem,
not a uniform identification result over arbitrary rational launches.
The window is polynomial in the input length, not fixed in physical
time. The number of samples above is an upper bound.

## 1. Which signal is being identified?

Write `λ=λ₀+j/H` for the exact line of the **old scaled witness**.
It need not be a line of the rounded orbit. Use the selection in
[R17a §§1–2](R17a.md) with rational band origin and retain the fixed
finite set `F` of harmonics including the chosen index `ℓ`. After
scaling by `1≤s≤2` the old signal is

```
f*(t) = Σ_k z_k e(λ_k t),       λ_ℓ=λ,        z=z_ℓ=s²p.
```

Take a fixed positive rational `A` below the line floor, so `|z|≥A`.
The sum of absolute coefficients off `F` is at most `|z|/64`. Each
other member of `F` is separated from the whole search band
`I=[λ₀,λ₀+1/L]` by a fixed positive gap. These conditions concern
**only** `F`; high harmonics can lie in the band.

As in [R17 §§2–3](../paper/shared-curves.typ), include common strip
width and bound, frequency upper bound, Diophantine constant and
exponent, and local coordinate bounds in the countable choice of a
positive-outer-measure witness class. Similarity costs bounded factors.
Consequently `Σ |z_k|≤D` and there is a fixed integer `J` such that
outside `|k|₁≤JB` the absolute tail is at most `δ`. Indeed shift the
Fourier integration contours on a smaller strip to get
`|z_k|≤D′ exp(−c′|k|₁)` and sum the polynomial shell counts. Enlarge
`B` so the cutoff includes `F`. Within the cutoff the rates are
`O(B)` and every `k≠ℓ` satisfies

```
|λ_k−λ| ≥ γ₁ B^(−τ)
```

by applying the divisor inequality to `k−ℓ` and using `s⁻³≥1/8`.
No sampled rotation number is assumed Diophantine.

The actual scalar `f` at the rational row satisfies

```
|f(t)−f*(t)| ≤ D₁ (1+t)δ,                 0≤t≤34S.             (1)
```

The row is within `33δ` of that specific scaled witness. For this
short estimate one can also work directly in the original section
tube of [R16d v2](R16d.md#canonical-coordinates-along-the-whole-section-torus).
Undo similarity. The old Hamiltonian is `const+ω·I+O(|I|²)`, so
`|I′|≤D₂|I|²` and `|θ′−ω|≤D₂|I|` on a smaller tube. Launch action,
initial phase error and passive displacement are `O(δ)`. Up to first
doubling of the action bound, drift is `O(Sδ²)=o(δ)`, excluding that
exit. Integrating the phase error and using bounded chart derivatives
gives (1). This part needs no continuation to `H` and no all-time
quasiperiodicity of `f`.

## 2. Two lengths in a single filter

Choose integers `R=C₀ B`, `W=C₁ B^τ`, with `C₀` large enough that
`|λ_k−g|≤R/2` for every retained `k` and every `g∈I`, and `C₁`
large enough that `W γ₁ B^(−τ)≥2`. Set

```
N=RW,      S=BW,      M=BN=RS,      ρ=S/H.
```

Let `p_l` be the coefficients of the probability polynomial

```
[(1+X+…+X^(N−1))/N]^B · [(1+X+…+X^(32M−1))/(32M)].
```

They are nonnegative, sum to one and vanish for `l≥33M`. Sample
`f` at `l/R` for `0≤l<34M`, obtaining `y_l`. Use the coarse grid
`g=λ₀+m/(2048S)`, all nonnegative integer `m` keeping `g∈I`. For
each `g` compute the two complex averages

```
U_g = Σ_l p_l y_l     e(−g l/R),
V_g = Σ_l p_l y_(l+M) e(−g (l+M)/R).
```

In the estimates `U_g,V_g` include the arithmetic errors specified
below. Select a maximizer of `|U_g|`, breaking ties arbitrarily.
The shift of the second copy is `S`, not a single mesh step.

For a detuning `v` in cycles per sample define

```
D_m(v) = m⁻¹ Σ_{l<m} e(lv),        G(v)=D_N(v)^B D_(32M)(v).
```

The coefficient polynomial gives this response exactly. Its modulus
is at most one. For `0<|v|≤1/2`, the geometric sum and
`|e(v)−1|=2|sin πv|≥4|v|` give `|D_m(v)|≤1/(2m|v|)`. Thus the
`B` boxes suppress a tone to `≤δ` whenever `N|v|≥1` on this arc.
The long box serves a different purpose: if `M|v|>1/8`, then
`|D_(32M)(v)|≤1/8`.

## 3. Coarse selection, then fine isolation

Use a per-sample error allowance `Aρ/256` and a further `Aρ/256`
for computing each average from those samples. The previous constants
are independent of `h`. Choose `h` so large that for large `B`

```
D₁(1+34S)δ + (D+1)δ ≤ Aρ/128.                                (2)
```

Indeed `S≥1` and `Hδ≤L 2^(−2h)`. Keep all earlier requirements on
`h` as well. In particular `ρ→0`. No narrowing of the witness class
with `B` is used.

Let `c_g=z G((λ−g)/R)` and `x_g=S(λ−g)`. The ideal selected
contribution is `c_g` on the left and `c_g e(x_g)` on the right.
For **every** coarse grid point the other members of `F` are each
attenuated by at least a factor `δ` for large `B`, by their fixed
gap from the band. Bound all terms outside `F` by their absolute
sum `|z|/64` without any gap. By (1)–(2) and the sample and arithmetic
allowances, `|U_g−c_g|≤|z|/8`.

Some grid point is within `1/(2048S)` of `λ`, including at the band
edges (round down). Across the entire unshifted support its angular
detuning is at most `2π·33/2048<1/4`. Positivity of the weights
gives `|c_g−z|≤|z|/4` there. Thus the maximum is at least `5|z|/8`.
Where `|x_g|>1/8`, the long box gives `|c_g|≤|z|/8` and the observed
modulus is at most `|z|/4`. At the chosen point, dropping subscripts,

```
|x|≤1/8,                  |U|≥|z|/2.
```

Now for **all** other harmonics inside the growing cutoff,

```
N |(λ_k−g)/R| ≥ W γ₁ B^(−τ) − W/(8S) ≥ 1.
```

The short boxes therefore reduce their combined contribution to
`Dδ` in either average. The remaining tail costs `δ`. With (2),

```
|U−c_g|, |V−c_g e(x)| ≤ Aρ/64,
|V/U−e(x)| ≤ ρ/16.                                              (3)
```

This quotient cancels the unknown response and initial phase. The
same unknown amplitude need not be estimated to a fraction of a bin.
An error of order `Sδ` is affordable because the **shifted** phase
spacing is `S/H`; using a fixed shift here would lose this proof.

## 4. Exact integer recovery

Put `a₀=S(λ₀−g)`, so `x=a₀+ρj`. To decide whether `j≥k`, take the
rational half-bin `y=a₀+ρ(k−1/2)`. If `y<−1/8` answer yes; if
`y>1/8` answer no. Otherwise approximate `e(−y)` by a Gaussian
rational `r` within `ρ/16` and answer yes exactly when

```
Im((V/U) r) > 0.
```

Indeed `ρ/2≤|x−y|≤1/4`, so `sin(2π(x−y))` has the desired sign
and modulus at least `4|x−y|≥2ρ`. The complex product error is
at most `ρ` by (3) and `|r|≤2`. Starting with `[0,2^(2n))`, test
the first label of the upper half and keep the indicated half.
After `2n` tests the sole remaining integer is `j`. Divide by `d`
for the two digits. Neither a search over `d²` candidates nor
evaluation of an inverse trigonometric function is needed.

**Bit work.** The counts `34M` and `O(S)` for dates and grid points
are polynomial. Obtain the weights by repeated polynomial convolution
with common denominator `N^B·32M` of `O(B log B)` bits; never enumerate
the Cartesian power of the box. The samples are bounded by a fixed
constant by confinement. Approximate each demodulator to `Aρ/256`
divided by a fixed bound on the noisy sample magnitudes, then use
exact rational arithmetic. Reduce the rational phases modulo one
first. Polynomial bit work for `O(B)` fractional bits follows e.g.
from Machin's formula with geometric arctangent tails and the
factorial Taylor tail on one turn. Compare squared moduli exactly.
The number of operations and the bit lengths, including the final
quotient and rotations, are polynomial. Real noisy values may be
rounded first by splitting the observation allowance in half.

**From launch.** On marked rows the odd denominator supplies `B`.
The [R7 capped-date theorem](../paper/capped-date.typ) computes each
short scalar from the launch to the required absolute accuracy. Its
size parameter is polynomial here: with all exponents one, scaled
edges and velocities stay bounded and reciprocal scaled lengths are
`O(1+34S)` by uniform separation. Subtract two certified positions
with guard bits and round to the requested dyadics. All dates have
`O(log B)` bits. This implementation does obtain a short sampled
trace, using independent coefficient calculations, not predictions
at exponential dates. It involves the full launch to generate scalar
data; the decoder given those data does not. Once `j` is known the
exact inverse similarity comparisons of [R17a-label §3](R17a-label.md#3-encode-depth-and-center)
recover the tag. The same net count and two-library argument apply:
the marked rows, unrounded center phase and full table are unchanged
apart from fixed budget choices. The long-horizon **table** theorem
still uses its previous paper dependencies.

## 5. A matching noise obstruction

Fix one tag at depth `B` and take `j=0,1`. Their original normalized
witness is identical. Before snapping, the second old signal is
`t ↦ u² f*₀(t/u³)` with `u=(λ₀/(λ₀+1/H))^(1/3)`. Thus
`|u²−1|+|u⁻³−1|=O(1/H)`. The old signal and its derivative are
uniformly bounded, so the two old signals differ by `O((1+t)/H)`.
Apply (1) to both actual rows and use `δ=O(1/H)`. The whole traces
on `[0,34S]` differ by at most `2C S/H` for a fixed `C`.

Their pointwise midpoint is an admissible observation of either at
noise `C S/H`. Even if the tag and depth are known, one deterministic
reader cannot always return the two distinct labels from this same
input. For dyadic answers round the midpoint with a constant-factor
increase in the error budget. This obstruction also holds for any
subset of dates and any adaptive reading of that common trace.
Taking logarithms gives the claimed precision threshold since
`log₂ H=B+O(1)` and `log₂ S=(τ+1)log₂ B+O(1)`.

**Proof boundary.** Lean checks the chord, box and finite summed
leakage bounds, passband and peak comparisons, perturbed quotient,
rounded rotations, signed half-bin search and midpoint obstruction.
The independent contract composes the decoder from explicit
filtered-value bounds. The analytic family, convolution construction,
derivation of these bounds from the physical samples, adjacent-row
comparison and bit costs are on paper.

**Open.** Does a physical window of length bounded independently of
`B` suffice for polynomial-bit identification from the one scalar
on these rows, perhaps using their Newtonian dynamics? The midpoint
bound would require at least `B−O(1)` bits; it does not show sufficiency.
