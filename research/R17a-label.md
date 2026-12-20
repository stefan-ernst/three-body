# R17a-label · Reading a table address from a launch

Version 1 · TB-157 · 20 December 2026 · [Comparison](../PRIOR_WORK.md#tb-157--identifying-one-promised-frequency-row)
· [Lean](../ThreeBody/RowLabel.lean) · [Contract](../scripts/contracts/RowLabel.lean)

**Question.** Does the two-library lower bound in [R17a](R17a.md)
depend on a row permutation supplied by an outside observer?
The suggested test is from TB-146 comment 7095 and the R17a-label
addendum to the TB-1 review (attachment 1073).

**Paper result.** Choose the band origin rational in R17a. Given `B`
and a promised row, the two frequency digits are recoverable with
`KP(2n+1)` certified point queries at fixed precision. On a modified
positive fraction of the same spatial grids, one algorithm takes just
the twelve exact relative launch coordinates and returns

```
(B, k₁,…,k₁₂, a, b).
```

Here `k` is an integer tag for the center, independent of `a,b`. On
valid addresses the inverse map also takes polynomial bit work. All
the conclusions of R17a §1 hold on this family with `k` as center
index and possibly different constants. Both costs are polynomial in
`B`, which is comparable to the reduced input length on these rows.
The fixed masses, cube and filter budgets are existential as in R17a.
Neither a torus nor a list of tags is part of the algorithm.

This is a promise reduction **using** the [R16d v2](R16d.md) paper
predictor. The first nonzero window starts at half the horizon. It
does not construct that predictor or test membership of a row or tag.

## 1. Keep the mixed phase

Use cycles `e(v)=exp(2πiv)`. Write `δ=2⁻ᴮ`, `n=⌊B/2⌋−h`, `d=2ⁿ`,
`H=Ld²`, `j=da+b` with `0≤a,b<d`, `λⱼ=λ₀+j/H`. Take the witnesses,
interior margins and line in [R17a §2](R17a.md#2-enough-rows-at-exactly-prescribed-frequencies).
The strict common interval permits a rational `λ₀>0` by countable
selection. Keep positive outer measure. Fix rational `A>0` below
the common line lower bound `A₀`. Use R17a's `K,P,L`, in that order.
For a witness scaled by `1≤s≤2` to line `λⱼ` write `z=s²p`, where
`p` includes its launch phase. Let `f` be the first relative position
component on the actual rational launch. Form

```
W(t) = (KP)⁻¹ Σ_{0≤r<KP} f(t+r/K) e(−λ₀(t+r/K)).
```

Use `t=0` and `tᵢ=H/2ⁱ` for `1≤i≤2n`. The starts are multiples of
`L`, from `L` through `H/2` besides zero. For large `B`, `P<H/2`,
so even the last offset lies in `[0,H)` and all probes are table dates.

Suppose the input lies within `33δ` in sup norm of the scaled
witness. [R17 §§2–3](../paper/shared-curves.typ) give old-profile
error at most `C₃₃(1+H)δ`. This follows by comparing the new initial
phase and its translated frequency to the old ones, both within
`O(δ)`, using bounded profile derivatives. It is the **local**
estimate for any fixed distance multiplier, not an intersection of
two positive-density selections. Fix `h` large enough that
`C₃₃ L 2^(−2h) < A₀/128`, then take `B` large. Tracking now costs
at most `A₀/64`.

At every start the total error satisfies

```
|W(t) − z e(jt/H)| ≤ |z|/16.                                   (1)
```

Indeed the four contributions are each at most `|z|/64`:

1. Tracking, by the preceding bound.
2. The scaled absolute tail, at most `s²A₀/64`.
3. The other retained lines, at most `A₀/64` after averaging.
   Each frequency difference from `λ₀` has a fixed gap from `Kℤ`
   by the band and mesh choices. The geometric sum has modulus at
   most `2/|1−e((λ′−λ₀)/K)|`; changing the start only rotates it.
4. The desired line's offset multiplier differs from one by at most
   `2πP/L≤1/64`.

There is no truncation of `b`: the entire phase `jt/H` is wanted,
including the term `bk/d²` in R17a's date notation.

## 2. Recover residues, not angles

Compute `b₀≈W(0)` and `wᵢ≈W(tᵢ)` with additional error `≤A/16`
each. Thus `|b₀−z|≤|z|/8` and `|wᵢ−z e(j/2ⁱ)|≤|z|/8`.
Start at `u=0`. At step `i=1,…,2n`, set `m=2^(i−1)`, compute a
complex rational `r` within `1/16` of `e(−u/(2m))`, and use

```
if Re(wᵢ r conjugate(b₀)) < 0 then u ← u+m.
```

Inductively `u=j mod m` on entry. With exact data and rotation,
`e((j−u)/(2m))=(−1)^⌊j/m⌋`, so the ideal score is `±|z|²`.
For exact rotation, perturbing both factors changes the score by
at most `(1/8 + 1/8 + 1/64)|z|²`. Perturbing the rotation adds at
most `(9/8)² |z|²/16 < |z|²/8`. Thus the signed margin is at least
`39|z|²/64`. The test selects the correct lift modulo `2m`. After
`2n` steps `u=j` since `j<d²`; take quotient and remainder by `d`.
No argument function, comparison of nearly equal frequencies or
division by a measured value occurs. In particular there is no
angle-unwrapping probability estimate of the kind corrected in the
[Kimmel–Low–Yoder errata](https://arxiv.org/html/1502.02677v3).

**Cost.** Let `M≥1` be a fixed integer bounding `|f|` on the common
confined domain. Use joint state precision `p*` with
`2·2^(−p*)≤min(1,A/32)` for the difference of two positions. Compute
each carrier multiplier to absolute error `≤A/(32(M+1))`. Multiplying
the approximants and averaging exactly then costs at most `A/16` in
additional error. All phase arguments in cycles are rational with
`O(B)` bits. Reduce modulo one by integer division **before** evaluating
the complex exponential. Fixed rational enclosures of π and bounded
Taylor remainders on one turn suffice at these fixed tolerances.
The final real score uses exact rational arithmetic.

For any fixed distance multiplier the local R16d proximity condition
holds eventually: `33δ(1+log H)^m₀ → 0` for its fixed exponent `m₀`.
The estimates transport under the bounded similarities by R17 §2.
All calls therefore cost at most `Q(C(B+1))` each, with `Q,C`
fixed, including search and verification. Centering the launch uses
fixed rational masses. Multiplying this bound by `KP(2n+1)` and adding
polynomial arithmetic work suffices; even the returned rational lengths
are bounded by the writing cost. No measurement, accumulated time
stepping, or frequency sweep is charged as a free input. The shorter
checked R16c horizon by itself would not justify these dates.

## 3. Encode depth and center

For the launch-only variant normalize at `λ₀` as in R17a. Take a
maximal `128δ`-separated net of the normalized set in sup norm,
choosing one original witness for each center `x`. Reversing the
normalizations on an `O(δ)` scale mesh still covers the original set
by `O(#net/δ)` balls of radius `O(δ)`, by uniform Lipschitz bounds.
Positive outer measure implies `#net ≥ c δ⁻¹¹`.

Snap `x` to `x̂=32δ k` coordinatewise by nearest rounding. Each change
is at most `16δ`, so distinct tags are separated by at least `96δ`
in physical units. For every `j` apply `D_t(q,v)=(t²q,v/t)` to
`x̂`, where `t=(λ₀/λⱼ)^(1/3)∈[1/2,1]`. Round the first relative
position coordinate to the nearest **odd** multiple of `δ`, the rest
to the nearest multiples of `δ`; resolve all ties upward. Fine error
is at most `δ`. Since `‖D_t‖∞≤2`, the resulting row is within
`33δ` of `D_t x`, the exact total similarity of the original witness.
Thus (1) applies. Fixed interior and initial side-ratio derivative
margins survive for large `B`, so these remain changing-shape launches
in the cube; R17's confinement and separation are uniform.

The first reduced denominator is exactly `2ᴮ`, even for negative
coordinates. Read `B`, then use §2 to find `j` and hence `t`. In
mesh units `D_t⁻¹` has norm at most four. Applying it to the fine
row thus gives `32k` within four; even another eight units of
arithmetic error leave strict room before the half-spacing sixteen.
Divide by 32 and round. This algorithm recovers the same tag for all
`d²` labels of the center. A collision across labels is excluded by
the deterministic decoder, and a collision within one label by the
inverse rounding. Consequently the row count is at least
`c δ⁻¹¹ d² ≥ c 2^(−2h−1) δ⁻¹²`, a fixed positive fraction.

**Exact inverse on the promise.** From `(B,k,a,b)` form `j` and
`s₀=λ₀/λⱼ=t³` by rational arithmetic. In mesh units, the cubes of
the pre-rounding entries are `(32kᵢ)³s₀²` for positions and
`(32kᵢ)³/s₀` for velocities. Compare them to cubes of rational
rounding boundaries, using strict monotonicity also at negative
arguments. Binary search on the integer (or odd-integer) grid in a
fixed `O(2ᴮ)` box takes `O(B)` comparisons of `O(B)`-bit rationals.
Equality implements the tie rule exactly. The same method with inverse
factors `1/s₀²,s₀` recovers the tag from the launch after decoding.
This is a bijection on promised addresses, not an efficient listing
of the allowed `k`.

## 4. Transfer of the two-library test

For each new tag use the **unsnapped** center's witness and coefficient
`p` in the proof. Its phase is common across the entire `a,b` square;
only the positive multiplier `s²` changes. For any fit of the two
forms in R17a §1 choose a tag with at most the overall mean squared
error. Average the first `KP` offsets with the same weights as (1)
and rotate by `conj(p)/|p|`. The start carrier separates in the two
date digits; arrays may depend on the fixed tag and offset. Thus
widths become at most `KP R,KP S`. Restricting now to `b<d/32`
costs at most `√(32L/P)` in RMS including the averaging.

At `t=L(k′+dℓ)` the phase in (1) is `aℓ+ak′/d+bℓ/d+bk′/d²`.
The last term changes the character by at most `2π/32`. Hence after
rotation, with `V=e(ak′/d)e(bℓ/d)`, the filtered signal differs from
`|z|V` by at most `(1/16+2π/32)|z|<|z|/2`. This uses exact signals,
not the decoder's numerical approximations. Uniform boundedness and
`|z|≥A₀` give the same positive cosine for sufficiently small fixed
RMS error as in R17a §3. The normalized Fourier wires still have
sizes `d,d/32`; [R17a §4](R17a.md#4-rectangle-comparison) applies
unchanged, including its external tensor price assumption. Therefore

```
liminf [(log_d R)²+(log_d S)²] ≥ 4.
```

**Proof boundary.** Lean checks dyadic cancellation, both perturbation
bounds, the complete residue induction, denominator, displacement and
inverse rounding. The independent contract uses its own recursion and
approximate rotations. The Newtonian promises, filtering, net, bit
costs and table transfer are paper arguments. This makes the table
labels computable on the promise; it does not impose either pairing
on raw launch bits or lower-bound individual prediction cost.

**Update.** [R17a-short](R17a-short.md) answers the following question
on paper with a polynomial-length window and a matching noise bound.
Can the same digits be decoded from short-window launch data
without any distant endpoint query, at polynomial cost including the
required precision?
