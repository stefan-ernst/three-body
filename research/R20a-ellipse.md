# R20a-ellipse · Four features for a nonrigid return

Version 1 · TB-125 · 18 December 2026 · [Register](../RESEARCH.md) ·
[Comparison](../PRIOR_WORK.md#tb-125--four-features-on-an-eccentric-euler-ellipse)

**Question.** Can the [circle certificate](R20a-circle.md) survive
changing distances and speeds, with the same small feature space at
every doubling, arbitrary signed dates and a price for inversion?

**Yes for an eccentric Euler orbit.** At `G=1` use these exact data,
in body order 0,1,2:

```
m = (20/7, 2/7, 20/7),   x = (−2e₁/5, 0, 2e₁/5),   v = (−2e₂, 0, 2e₂).
```

Every pair distance quadruples from periapsis to apoapsis. A pair
of lifted states needs **four real polynomial features**, two per end,
even as the number of revolutions grows. The polynomials change with
the requested precision and date length. A separate direct certificate
needs two integers per level and one integer for inversion.

* Lean checks the [four polynomials](../ThreeBody/EndpointEccentric.lean),
  the approximation, enlarged joins and [Newtonian cell](../ThreeBody/EndpointEllipseCell.lean).
  For the guarded trial the remaining mathematical input is `zone q d ⊆ K`
  (§1, **paper**), besides truthful sign decisions. It needs no assumed
  long-time answer, supplied higher links or separators.
* [Direct prediction](../ThreeBody/EndpointEllipse.lean) in Lean needs
  **no algebraic coverage or solver**. It proves existence, uniqueness and
  joint accuracy from three local arithmetic error bounds and the scalar
  residual. The [Go command](../cmd/ellipse) implements §4. Verification
  of the local rounding bounds for its integer operations, generator
  convergence and binary costs are paper proofs.
* [Independent contracts](../scripts/contracts/Discovery.lean):
  `four_features`, `ellipse_trial`, `ellipse_replay`.

The orbit is homographic: the line rotates and changes scale, and the
ratios of the three gaps are constant. It tests a nonlinear decoder on
a recurrent invariant set, without addressing changing shape or proving
the unrestricted implication [R20a-h](R20a-buffer.md).

## 1. The leaf and the clock

Put `e=3/5`, `b=4/5`. For `z=c+is=exp(iE)` set

```
r = 1−e c,   u = 1/r,
X = (c−e,b s,0),    V = (−s u,b c u,0).
```

The positions are `(-X,0,X)`, velocities `(-V,0,V)`, reciprocal
gaps `(u,u,u/2)` in order 01,12,02. The middle forces cancel. Since
`|X|²=(1−e c)²`, outer acceleration is `−(2/7+(20/7)/4)u³X=−u³X`.
The map `E ↦ E−e sin E` has derivative `r≥2/5` and range ℝ. Invert
it at signed physical time `T`. Differentiating gives
`c′=−s u`, `s′=c u`, `u′=−e s u³`, `X′=V`, `V′=−u³X`.
This is a global ordinary solution with the stated launch, unique by
local smoothness. The same formula from **every** point of the leaf
adds elapsed time to the initial mean anomaly. No turn index is needed.

**The middle mass changes the outcome.** Keep the same two outer
positions, velocities and masses but remove the middle body. The
effective mass in the outer equation becomes `μ=5/7`. The specific
energy is `2−(5/7)/(2/5)=3/14>0`, and angular momentum `4/5`
prevents collision: the energy bounds `|X|` away from zero by
`(4/5)²/(2|X|²)−μ/|X|≤3/14`. This also bounds speed and gives
ordinary continuation. For `I=|X|²` one has `I′(0)=0` and
`I″=4·(3/14)+2μ/|X|`. Thus at every signed date the isolated outer
gap is at least `2√(4/25+3T²/7)`. For `|T|≥6` this exceeds 7,
whereas the three-body gap is at most `16/5`. Even allowing errors
of 1 in **each** joint state leaves the gap predictions disjoint:
the gap is `√2`-Lipschitz in the joint Euclidean norm. The middle
body is stationary by symmetry but supplies the binding force missing
from the isolated pair.

The rational equations `K` use
`c=X₁+3/5`, `s=5 X₂/4` (first and second Cartesian components of
body 2), and `u` the lifted 01 reciprocal. Impose `c²+s²=1`,
`u(1−e c)=1`, and the displayed polynomial assignments for all other
entries. These equations have no extra real component. They also
give the stronger formal cofactor property in [§17](R20a.md#17-learning-inequalities-on-a-hidden-invariant-set).
Indeed work in their rational polynomial quotient. All position and
acceleration rows reduce as above; for the 01 reciprocal use
`X·V=e s u(1−e c)=e s`. The other reciprocal derivatives are the
same and half the same, respectively. The circle derivative is zero;
the derivative of `u(1−e c)` reduces to
`−e s u³(1−e c)+e s u²=0`. Differentiating the assignments gives
exactly the reduced field rows. These are polynomial identities
modulo the displayed ideal, not just vanishing on real points. Thus
each Lie derivative is a polynomial combination of the generators.
All degrees and generator heights fit some fixed `d` independent of
`T,p`: time scaling multiplies only the cofactors. The generators
vanish at launch, so §16–17 give `zone q d ⊆ K`, including `T=0`.

Define the **mean phase** `F(z)=z exp(−i e Im z)`. It rotates by
`exp(iτ)` in signed time `τ`. For unit `w` subtract and add
`w exp(−i e Im z)` and use `|exp(ia)−exp(ib)|≤|a−b|`:

```
(1−e)|z−w| ≤ |F(z)−F(w)| ≤ (1+e)|z−w|.
```

Thus a **chord**, even across the angular cut, resolves the state.
The anomaly difference is ≤`(1+5/4)` times lifted sup distance.
Each physical position component has gain ≤1 in the anomaly. For
velocity the gain is ≤`5/2 + e(5/2)² = 25/4 < 8` by differencing
the numerator and reciprocal. This proves the decoder premise. The
lifted sup norm is ≤`5/2`, leaving room at radius 4.

## 2. Enlarged premises at every level

For any rational `T` and natural `p` let `l` be the binary length of
`⌊|T|⌋`, zero for zero. Set

```
m = l+24,  τ = T/2^m,  t = p+8m+32,  δ = 2^−t,
Uⱼ = exp(i 2^j τ),      sⱼ = 64 δ · 256^j.
```

The field coefficient mass is at most `21·12=252` by expansion
(masses below 3). Hence `5 |τ|·252·4⁵ ≤ 1/4`. The preceding solution
restricted to a signed cell and linearly reparameterized supplies
`Cell.Arc` from every valid state in `K`. All domain targets and
allowed domains are the valid leaf on the diagonal. For links take
the valid leaf at both ends and the following widths:

```
target:   |F(y)−Uⱼ F(x)| ≤ sⱼ,
allowed:  |F(y)−Uⱼ F(x)| ≤ 128 sⱼ.
```

Here `F(x)` means the phase computed from the state. Two allowed links
give a target at the next level: the two defects add after a unit
rotation and `256 sⱼ=sⱼ₊₁`. The shared middle need not be reached
from launch. The base jet and true Taylor tail each cost at most `4δ`;
phase gain ≤8 suffices. At the top `128 sₘ=2^(−p−19)`. Even gain
32 and rounding the true physical state within `2^(−p−6)` give
per-coordinate error ≤`2⁻ᵖ/10`. The 18-coordinate Euclidean error is
therefore ≤`2⁻ᵖ`. The proof obtains the existence of the rounding by
doubling the one-cell law. The trial chooses its own answer.
[Checked transfer](../ThreeBody/EndpointPhase.lean).

## 3. Four slots instead of a tensor

At each end use the real and imaginary parts of

```
P(z) = (z/2) Σ_{k=0}^{t+1} (−i e s)^k/k!.
```

Since `|e s|≤1`, the complex exponential remainder is at most
`2/(t+2)!`. Consequently `|P−F/2|≤δ` and each feature has modulus
at most 1. In Cartesian coordinates `−e s=−3 X₂/4`; there are
`O(t)` monomials of degree ≤`t+2` per feature. A common denominator
`40·4^(t+1)(t+1)!` suffices; each coefficient has `O(t log(t+2))`
bits. Generate by multiplying each successive term by
`−3i X₂/(4(k+1))` and collecting. Unary exponents cost `O(t²)` bits
over the family. This also gives a polynomial bound on the actual
feature wire and all intermediate coefficients. More explicitly,
store the two terms from `X₁+3/5` and the one from `5i X₂/4`
separately at each order, indexed by the exponent of `X₂` and the
presence of `X₁`. There are at most two contributions per monomial.
With `L=O(t log(t+2))` this costs `O(t L²)` schoolbook bit work
and `O(t L)` bits to generate or to verify by regeneration and
comparison in exponent order (including rational reduction).

On a target `|P(y)−UⱼP(x)| ≤ sⱼ/2+2δ ≤ sⱼ`. Its real and imaginary
components divided by `sⱼ` are linear functionals on those four
features with coefficient magnitudes ≤`2^t`. The
[actual outer test](../ThreeBody/EndpointPhaseHull.lean) permits
`6·4+1=25` on each functional. Hence the complex residual is at most
`50 sⱼ`, giving true phase residual ≤`100 sⱼ+4δ ≤ 128 sⱼ`.
This proves containment with no powering or full tensor. It also
gives §17 pointwise separation with `N=1`: outside the allowed set
one **divided** component exceeds 25 in modulus. Substitution of normalized
variables costs at most `4^(t+2)` in mass besides the division by
`sⱼ` and the bounded phase coefficients. For instance the sum of the
absolute complex coefficients of `P` is at most
`(1+3/5+5/4) exp(3/4)/2 < 5`, so `D=t+2`, `H=3t+8` suffice.

For this fixed trial there are `2(m+1)` matrices of size `4×4`.
The [pivot limit](../ThreeBody/EndpointHullSearch.lean) is
`2(m+1)(16+4t)` and bisection uses `20+5t` bits per slot. The
[trial bounds](../ThreeBody/EndpointHullCost.lean) and mask pullback
apply with polynomial-size arguments, including the answer budget
`p+8`. This is a decision-interaction statement. Computing the short
basis, building the jets and messages, local arithmetic, storage and
real elimination have no verified joint binary time bound here.
The direct alternative below avoids those operations.

## 4. Direct generation and replay

```
go run ./cmd/ellipse -time -1208925819614629174706176/7 -bits 24 |
  go run ./cmd/ellipse -check -time -1208925819614629174706176/7 -bits 24
```

The command fixes the exact launch above. Replay takes the expected
query separately. It checks the query, depth and every row, then
checks **one residual** instead of repeating the inverse search. It
returns rational position and velocity triples in body order.

**Rotations.** On the `2^−w` grid approximate `exp(ix)` for rational
`|x|≤1` by backwards Horner, starting at 1 and applying
`a←1+ix a/k` for `k=w+1,…,1`, truncating each component of the
increment toward zero. Rounding contributes at most
`2·2^−w Σ 1/j! < 6·2^−w`; the tail contributes ≤`2^−w`.
Take `W=t+2m+16`. The first row is this evaluation at `τ` on the
`W` grid. Each next row is the preceding square, truncated on that
grid. If the error is ≤1, the next error is at most three times it
plus `2·2^−W`. Inductively every row `Aⱼ` is within
`8·4^j·2^−W ≤ δ` of `Uⱼ`. This proof also justifies the error ≤1
premise at every stage. [Checked stability and decoder](../ThreeBody/EndpointEllipseReadout.lean).

The rows specify literal polynomial links if desired: bound both
components of `P(y)−AⱼP(x)` by `sⱼ`. They contain the targets, since
the extra error ≤`δ` leaves `sⱼ/2+3δ ≤ sⱼ`. They lie inside the
allowed sets by the reverse estimate `2(2sⱼ+δ)+4δ ≤128sⱼ`.
Thus **all** their joins close; it is unnecessary to expand the
polynomials or tour the intermediate states to check the rows.

**Inverse.** Put `w=p+32`, `η=2^−w`, truncate `Aₘ` onto this grid,
and for `s∈[-1,1]` multiply it by the Horner rotation through `3s/5`,
truncating the product too. The truncated row has modulus ≤2, so
the resulting `Z(s)` differs from `Aₘ exp(i e s)` by at most
`2·7η+2η+2η ≤ 31η` (Horner and two grid cuts). As `δ≤η`, it is
within `32η` of `G(s)=Uₘ exp(i e s)`. The true anomaly `z*` satisfies
`z*=G(Im z*)`. The imaginary part of `G` is a contraction of factor
`3/5`. Iterate `s←clip(Im Z(s),−1,1)` from zero `2w` times.
Projection is nonexpanding; `s` is then within
`(3/5)^(2w)+32η/(1−3/5) ≤ 81η` of the true sine. Hence it passes
the replay test `|s−Im Z(s)|≤4096η`.

Conversely, **any** candidate in the interval passing that test
is within `(4096+32)η/(1−3/5)=10320η` of the true sine. Thus
`|Z(s)−z*|≤6224η`. Evaluate §1's rational formulas at `Z(s)`.
The new denominator is ≥`1/3`; velocity gain against the exact
point is ≤`3+(3/5)·3·(5/2)<8`. Each physical error is bounded by
`8·6224η < 2^(−p−6)`, so this answer also works in §2.

**Bit account (paper).** Put `B=bits(numerator,denominator)+p+1`,
with ordinary binary rational input and precision counted in unary.
All grids and all Horner intermediates have `O(B)` bits: the suffix
values are bounded by the exponential series plus its rounding bound,
and the exact integer products and denominators add a constant number
of such lengths. No factorial enters replay. The `m+1` pairs and one
sine occupy `O(B²)` bits. With schoolbook products, divisions and
base conversion, construction costs `O(B⁴)` bit work (`O(B)` inverse
iterations each with `O(B)` terms); replay on the generated size
costs `O(B³)` including decimal row comparison. Storing the JSON
and all rows takes `O(B²)` bits. Arbitrarily padded or malformed
inputs cost their own parsing and storage. These are algorithmic
bounds, not timings or machine-checked costs.

## 5. What extends

The same four slots work for rational `0≤e<1` with positive rational
`b`, `b²+e²=1`, with changed budgets. Here is the dependence that
matters if `e` varies. For `κ=(1−e)⁻¹`, `1/b≤κ`. The lift has norm
≤`2κ`, phase gain ≤`4κ`, and physical inverse gain ≤`2κ³`.
Use a dyadic `R∈[4κ,8κ)` and choose `m` raised by `O(1+log κ)` for
safety. Start with width `8κR·2^−t` and multiply by 256 per level.
Raising `t` by `O(1+log κ)` beyond `p+8m+32` covers the final
readout. The same Taylor tail works since `|e s|≤1`; coefficient
heights include the input heights of `e,b`. The rational assignments
still eliminate the other variables, now with `s=X₂/b`. This is a
paper extension of the geometric construction, not a uniform bound
for the fixed-point iteration as `e→1`.

For inversion in that range bisect `s−Im G(s)` on `[-1,1]`.
Its secant slopes are ≥`1/κ`. With evaluation error `ε`, a value
within `2ε` of zero gives sine error ≤`3κε`; otherwise its sign
is certified. Stop also at interval length `κε`. For example
`ε=2^(−p−16)κ⁻⁴` pays the inverse and velocity losses, and needs
only `O(p+1+log κ)` bisections and guard bits. The clock tolerances
thus depend on **logarithmic** clearance loss.

The reusable requirement for [R20a-i](R20a.md#17-learning-inequalities-on-a-hidden-invariant-set)
is an efficiently represented phase on the **whole** tested leaf,
with a one-cell rotation law and quantitative inverse on physical
outputs. [R21](R21.md) allows this: the inverse is nonlinear and
the polynomial degrees grow. Even a periodic orbit does not by itself
supply those hypotheses if the equations leave other motions in the
tested set. Finding a compact sufficient family when the triangle
changes shape remains open.
