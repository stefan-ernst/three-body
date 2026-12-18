# R20a-circle · The cost of admitting off-circle errors

Version 1 · 18 December 2026 · TB-122 · [Register](../RESEARCH.md) ·
[Comparison](../PRIOR_WORK.md#tb-122--the-same-launch-with-an-exact-circle-constraint)

**Question.** Can two sound doubling verifiers have very different
certificate lengths on the *same* easy rational prediction? Fix `G=1`
and the following spatial launch, with zero third coordinates:

```
m = (20/7, 2/7, 20/7),    q = (−e₁, 0, e₁),    v = (e₂, 0, −e₂).
```

**Yes.** For every integer `N≥1` at precision 88, every
`EndpointDomain.Pass` record has order and binary length **greater
than `3N`**. A rational table on the exact circle takes
**`O((bits(N)+p+1)²)` bits** for every `N,p≥0`, including `p=88`.
Both statements, existence on both sides, and soundness for the joint
physical answer are checked in Lean. The short checker is a specialization
of [R20](R20.md#1-the-finite-test) to a circle coordinate. The expansion
into literal `EndpointRelation.Pass` data in §3 and the bit-operation
counts in §4 are paper arguments.

## 1. Why the unrestricted record must be long

[R20a §15](R20a.md#15-a-direct-rotation-with-no-short-domain-record)
proves the lower bound. In contrast to the [pinned AA argument](../foundation/three-body-lean/docs/drafts/fast_forecast.md#an-input-precision-obstruction)
and [TB-48](../foundation/EulerPrecision.lean), the oracle never has
to confuse two launches. Start at the prescribed state. For *each*
passing record use its own step `h=N/2^m`; safety forces `0<h≤1`,
and room at launch forces `R≥2`. Both exact solutions fit that box
through `N`, including positive reciprocal gaps.

Take the exact circular step and **only then** allow the endpoint
at `h` to change to the reversed tail. Its coordinate differences
are at most `ε/16` for `ε=2^(−3N)` by phase alignment and nonlinear
approach. Gap change costs a factor four, and converting to reciprocal
change costs at most another four. From then on use exact cells of
the tail. At order `d≤3N`, [robustness](R20a.md#11-what-a-short-record-must-tolerate)
requires accepting this disturbance, since `3R·2^(−d)/4≥ε`.
No alternative domain memberships are assumed. The common answer
would force the final 01 gaps within `0.8·2⁻⁸⁸`; the proven difference
exceeds `2·2⁻⁸⁸`. The real tail is a proof witness only.

## 2. A rational table on the circle

Write `x=a+ib`, `|x|=1`, `u=(a,b,0)` and `Ju=(b,−a,0)`. The physical
embedding is `(−u,0,u)` with velocities `(−Ju,0,Ju)`. The reciprocal
gaps in order 01,12,02 are `1,1,1/2`. The outer acceleration coefficient
is `2/7+(20/7)/4=1`; the middle forces cancel. Thus `x′=−ix` gives
exact Newtonian motion. [Precision.direct](../foundation/EulerSwitch.lean)
proves existence and uniqueness from the stated rational data. In
particular the clockwise sign is determined by the launch. An input
dispatcher can compare the 21 rational fields with the displayed
constants; the specialized checker has only `N,p` and the table as
arguments. No phase, chart, approximate orbit or real constant is read.

Set `b₀=Nat.size N`, `K=2b₀+p+6`, `m=4K`, `D=7K+p+6`,
`h=N/2^m`, `δ=2^(−D)`. Supply `m+1` pairs of rationals. Check

```
A₀ = 1 − ih
Aⱼ₊₁ = floor(2^D Aⱼ²) / 2^D       (floor each component).
```

At every level impose

```
Sⱼ(x,y) : |x|=|y|=1,    |y−Aⱼx| ≤ rⱼ = 4·3^j δ.
```

The multipliers themselves need not have unit norm. `2b₀+D=2m`
gives `h²≤δ` and `|h|≤1`. The linear exponential remainder on the
unit disk is at most `h²`. Thus every unit `y` within `3δ` of
`exp(−ih)x` passes `S₀`. For `j≤m`, `3^j ≤ 81^K ≤ 2^(7K)`,
so `rⱼ≤2^(−p)/16`.

Inductively suppose the exact shift of every unit start satisfies
`Sⱼ`. At start 1 this gives `|Aⱼ|≤1+rⱼ≤3/2`. For **any** unit
triple satisfying the two preceding links,

```
|Aⱼ y − Aⱼ₊₁ x| ≤ |Aⱼ| rⱼ + |Aⱼ² − Aⱼ₊₁| ≤ (3/2)rⱼ + 2δ ≤ 2rⱼ.
```

[R20's join](../ThreeBody/EndpointRelation.lean) adds the other
`rⱼ`, proving closure and hence the induction at the next exact
shift. The reference exponential is used only to prove these
implications. At the top `x=1`. Decode `Aₘ` by the same linear
embedding. Each of the 18 errors is at most `2^(−p)/10`, hence
their joint Euclidean norm is at most `2^(−p)`.

[EulerCircle](../foundation/EulerCircle.lean) checks construction,
all accepted tables, the disturbed base, arbitrary joins, the
physical readout and the actual binary encoding. Reproduce in
`foundation/` with `python3 window_sources.py`, `lake build EulerSwitch`,
then `lake env lean -DwarningAsError=true ../scripts/contracts/EulerOrder.lean`.

## 3. Expansion into the polynomial verifier (paper)

Use `R=2`, barrier `−1`, and residuals `g` of the embedding above:
take `a,b` from body 2, impose the other coordinate and reciprocal
equalities and `a²+b²=1`. These are rational equations. Substituting
the affine equations alone makes the derivative of every residual
zero: `J²u=−u`, reciprocal rates vanish by skew symmetry, and
`u·Ju=0`. Subtract the substitutions one variable at a time, using
`X^k−Y^k=(X−Y)Σ X^(k−1−l)Y^l`. This produces a fixed rational
matrix `U` with `Dg f=Ug`. For `G=Σgᵢ²`, take `L` twice the sum
of the absolute coefficient bounds of all entries of `U` on the
radius-two box (weight degree `d` by `2^d`). Then `|DG f|≤L G`.
Launch is pinned, and `G=0` has no boundary point. This supplies
the safety data without an invariant-set oracle.

Use the same `m`, order `D+2`, and one quadratic inequality
`rⱼ²−|y−Aⱼx|²≥0` per stage, extracting the two phase coordinates.
The verifier restricts *all* arguments to the zero set. The field
coefficient sum is at most `9+9·12+3·12=153` by expanding the
position, acceleration and reciprocal rows; `h≤2⁻²⁴` suffices for
`5h·153·2⁵≤1/4`. From every point on this circle the same rotation
solves the lifted field throughout the cell. The Lie remainder and
the base test each cost at most `2·2^(−D−2)=δ/2` per coordinate.
Thus the complex phase error is at most `2δ`, within §2's `3δ`.
The double and final tests follow directly from §2. This describes
a polynomial-size witness even for the expanded R20 syntax. Lean
does not yet compile these polynomial data or prove their `Pass`.

## 4. Construction, checking and scope

Let `B=bits(N)+p+1`. Each reduced numerator magnitude and denominator
is at most `2^(D+1)` by the common grid and multiplier bound. With
the dimensions fixed by the query the checked length is at most
`(m+1)·2·(4(D+1)+7)` bits, counting both rational wires at every
level. The last pair determines the answer; writing all 18 entries
separately adds `O(B)` bits.

* **Construction:** compute the dimensions and initial scaled pair,
  then stream `m` integer squares with signed floor shifts. The grid
  contains `h` since `D≥m`. Operands and products have `O(B)` bits;
  cancel powers of two when writing each pair. Schoolbook work is
  `O(B³)` including output. There is one trial and no failed search.
  Independently recomputing each `row` from scratch as allowed by
  the Lean function costs `O(B⁴)` by the same count.
* **Checking:** compare the first pair and each next pair with the
  required canonical dyadic pair. This also takes `O(B³)` bit work
  on the generated wire, with `O(B)` working bits besides input and
  output. A streaming checker can reject a mismatch or overlong field
  as soon as it differs from the expected wire. These are algorithmic
  counts, not verified machine-time bounds. In §3 construction adds
  only constant-size safety data, unary order and a constant number
  of `O(B)`-bit coefficients per row. General R20 checking instead
  uses the polynomial jet and fixed-dimensional elimination cost of
  [R20 §1](R20.md#1-the-finite-test).

**Implication for TB-98.** For any supplied polynomial `Dg f=Ug`
with launch zero, the squared-residual argument keeps the exact
solution on the zero set while in the box. This justifies testing
the base and every join relative to that set, with separate ordinary
continuation. Here the constraint kernel is exactly the tangent line
and the restricted derivative is a rotation. Even bounded constrained
transport therefore cannot imply short *unrestricted* records. The
short fit and its query-only construction use the special unit-speed
action; general constraints need not isolate such a set or give cheap
fits. For TB-1, keep those equations in the verifier and price their
discovery separately ([R20a-i](R20a.md#15-a-direct-rotation-with-no-short-domain-record)).
The comparison is about certificate formats. It gives no hardness
bound for prediction, or for search priced relative to output length.
