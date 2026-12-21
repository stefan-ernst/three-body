# R17a-fixed · A fixed clock for reading the frequency bin

Version 1 · 21 December 2026 · TB-201 · [Comparison](../PRIOR_WORK.md#tb-201--fixed-observations-for-the-frequency-bin)
· [Lean](../ThreeBody/FixedLabel.lean) · [Contract](../scripts/contracts/FixedLabel.lean)

**Question.** In [R17a-short §5](R17a-short.md#5-a-matching-noise-obstruction),
can the observation interval be fixed as the launch precision grows?

**Yes, on paper.** Write `f` for the first Cartesian component of
body one's position relative to zero. Give the reader only `B` and
noisy values of `f`. For every prescribed constant `T₀>0`:

1. On **every row of the existing R17a-short promise**, a fixed number
   of nonadaptive, equally spaced rational dates starting at zero in
   `[0,T₀]` suffices. Absolute error `2^(−CB)` per reading suffices,
   for a fixed integer `C`. The work is polynomial in `B`. Neither
   a regularity test on the launch nor a unique inverse state is needed.
2. In the **choice of family** one can keep a positive grid fraction
   and use **eleven** such dates at error `c/H`, for fixed `c>0`.
   This gives the sharp `B+O(1)` precision there. For either promise
   the worst-case precision is `Θ(B)` bits. We do not prove that
   eleven is minimal for a label.

The answer in both cases is the exact `j=da+b`, hence both digits,
of the **old scaled witness** with line `λ₀+j/H`; the rational orbit
need not have that line. As before `δ=2⁻ᴮ`, `d=2^(⌊B/2⌋−h)`,
`H=Ld²`, and `B` is sufficiently large. Constants include the fixed
rational masses, band and uniform witness budgets. Take fixed-format
dyadic replies, or round within a split error budget. No energy,
angular momentum, center tag, profile or later sample is supplied.

The first argument continues an *observable* for a polynomial amount
of physical time internally. The second uses a local inverse modulo
rotation. Both finish with the polynomial-time filter of R17a-short.
This is a reduction for learning a frequency address, not a direct
algorithm for arbitrary recurrent dates.

## 1. A uniform finite jet with a bounded next derivative

Use the relative positions `q,r` of bodies one and two and their
velocities. For each edge `a=q,r,r−q` adjoin `w_a=1/|a|`. Use
`w_a′=−w_a³ a·a′` and replace inverse cubes in the Newtonian
accelerations by `w_a³`. This fixed polynomial field `F` over the
rationals in 15 variables agrees with the physical evolution by
uniqueness. Write `P₀=q_x`, `P_{i+1}=DP_i F` and, on two copies,
`b_i(X,Y)=P_i(X)−P_i(Y)`. There is a fixed `n` with

```
b_{n+1} = Σ_{i=0}^n A_i b_i                                  (1)
```

for rational polynomials `A_i`: the ascending chain of generated
ideals stabilizes. Even just enumerating finite rational identities
and checking coefficients will find one. The cost and `n` may be
enormous, but are independent of `B`. This is the two-copy test of
[Gerbet–Röbenack](https://stccj.ucv.ro/index.php/stccj/article/download/15/11/149);
compare the pin's [exact equality theorem](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialSignalCompare.lean).
It matters that (1) is **ideal membership**, not just vanishing on
a real zero set.

Let `J=(P₀,…,P_n)`, with the max norm. Take a fixed rational closed
box `K` containing the physical lifts through `34S` in its interior,
`S=C₁B^(τ+1)` as in [R17a-short §1](R17a-short.md). Such a box follows
from the uniform tube bounds, including velocities and inverse lengths.
All starts in `K`, including nonphysical ones, have solutions in a
slightly larger box for a common short time `T*>0`. There take a
rational `D≥max(1,Σ|A_i|)` on pairs. Shrink `T*` so `D T*≤1/4`.

For two such flights let `g_i(t)` be the difference of their `P_i`
values and `M=max_{i≤n,0≤t≤T}|g_i(t)|`, `0≤T≤T*`. By (1) all
`|g_i′|≤D M` for `i≤n`. If each coordinate is at most `E` in
modulus somewhere in this interval, then `M≤E+2DT M≤E+M/2` by
comparison via zero. In particular

```
max_{0≤t≤T} ‖J(X(t))−J(Y(t))‖ ≤ 2 ‖J(X(0))−J(Y(0))‖.          (2)
```

Choose a fixed rational `0<σ≤1` with `nσ≤min(T*,T₀)`. If the
two scalar records at `0,σ,…,nσ` differ by at most `e`, then the
order-`i` forward difference divided by `σ^i` has modulus at most
`(2/σ)^i e` on their difference. It equals `g_i` somewhere in
`[0,iσ]` by iterated mean value, also for `i=0`. Thus

```
‖J(X(0))−J(Y(0))‖ ≤ 2 (2/σ)^n e.                             (3)
```

The mesh never shrinks. Taking differences on a single signal and
neglecting an `O(σ)` bias would fail at this precision.

## 2. Finding a fit in polynomial bit work

Here are the short-flight computation details used also below. For
fixed rational boxes one can decrease `T*` before fixing the mesh.
On the complex unit thickening of `K` bound the field and derivative
by rational `U,V≥1` in max norm. Take `2T* max(U,V)≤1/2`. Picard
iteration on the disk of radius `2T*` stays in the thickening and
contracts. Cauchy on that disk gives geometric truncation on `[0,T*]`
for every `P_i` used here. The coefficients in **initial variables**
are `(F·∇)^k P_i/k!`. To attain `2⁻ᵖ` uniform error use `O(p+1)`
terms. The unnormalized degrees grow at most linearly; clearing a
fixed common denominator at each differentiation, the coefficient
one-norm grows by at most `C₂(k+1)` per step for a fixed `C₂`.
Thus integer bit sizes are `O((p+1)log(p+2))` before substituting
the date. Common denominators from factorials and powers of the
rational date also have polynomial bit size. The dimension is fixed,
so even dense expansion takes polynomial work in `p+1` and date length.

Given error `e=2^(−CB)` in each reading, approximate the scalar
sample maps on `K` to `e` as above. Impose residual `≤2e` against
the data for these rational polynomials, and membership in `K`.
The true lifted start is feasible. **Every** feasible start has
exact sample discrepancy from truth at most `4e` and hence initial
jet discrepancy at most `8(2/σ)^n e` by (3).

For all real searches here, clear positive denominators and use
[Basu Thm 2.27](https://arxiv.org/pdf/1409.1534#page=16) with a
fixed number of real variables. Polynomial degree, count and integer
bit sizes give polynomial bit work, also for negative answers. To
obtain a small box containing a *common* feasible point, bisect one
coordinate at a time, retaining all previous restrictions. Keep a
closed feasible half each time. This costs polynomially many decisions
to polynomially many bits. Evaluate `J` at a rational box point;
its fixed derivative bound on `K` allows error `≤e` with `O(B)` bits.
This yields `O(e)` approximations to the true initial jet. The fit
itself need not be close in position or velocity.

## 3. Why linear observation precision buys arbitrary jet precision

Each actual launch coordinate is bounded and is an integer multiple
of `2⁻ᴮ` (the integer has `O(B)` bits).
For edge `a`, write `N_a=|2ᴮa|²`, a positive integer of `O(B)`
bits. Then `w_a=2ᴮ√N_a/N_a`. All initial `α=P_i(X(0))`, `i≤n`,
belong to a field of degree at most eight. Each has all conjugates
bounded by a fixed constant: conjugacy can only change signs of
the three inverse lengths. Multiplication by a common integer `Q`
of `O(B)` bits makes them algebraic integers, by clearing fixed
powers of the `N_a`, `2ᴮ` and fixed coefficient denominators.
The reader needs only bounds, not `Q` or the `N_a`.

For clarity, here is one implementation of algebraic reconstruction
using [fixed-dimensional integer programming](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1983i/art.pdf).
Take `U_B=2^(c₃B)` large enough that each `α` has a nonzero integer
annihilator of degree at most eight and height at most `U_B`. Indeed
take the product of `Qx−Qα′` over the conjugates. For any integer
polynomial `p` within these bounds,

```
p(α) ≠ 0   ⇒   |p(α)| ≥ 2^(−c₄B).
```

The norm of `Q⁸p(α)` is then a nonzero integer, and every other
factor has magnitude `≤2^O(B)`. The constants can be taken as
integers uniformly over this fixed list of orders.

At the rational estimate `z` of §2, test
`|p(z)|≤2^(−c₄B−1)` with those coefficient bounds. This is linear
in at most nine unknown integers. Require positive leading coefficient,
trying degrees in increasing order. Choose `C` large enough that the
uniform derivative bound `O(U_B)` times the estimation error is
strictly below this threshold. The test is then equivalent to
`p(α)=0`. Find coefficients by integer bisections with feasibility,
in polynomial bit work. Minimum degree gives a scalar multiple of
the minimal polynomial, since the conjugate product above already
has that degree.

Distinct roots are separated by `2^(-O(B))`: use the nonzero integer
discriminant, bounded leading coefficient and bounded other root
differences. Increase `C` once so a known rational interval about
`z` with this error allowance contains only the intended root. Real
feasibility and bisection now approximate it to any `p` bits in
polynomial work in `B+p+1`. This step uses the grid promise essentially;
we did not impose integrality in the nonlinear fit.

## 4. Continue the jet with fresh local representatives

An arbitrary fitting lift might escape, even when its initial jet is
exact. Do not follow it for the entire window. To produce a sample
at rational `t∈[0,34S]`, divide into `N=max(1,⌈t/T*⌉)` equal steps
(take `T*` rational). For absolute output error `2⁻ᵖ` put
`ε=2^(−p−3N)`. Start with a dyadic jet estimate accurate to `ε`
by §3. At step `k<N`:

1. Find a point in `K` with jet within `5^k ε` of the current
   estimate. The true current state is feasible by induction.
2. Approximate the end jet of a short flight from such a point to
   `ε` and round within this budget. Use §2 and bisection: a bound
   on the derivative in the start follows from `exp(V T*)` and the
   bounds for `DP_i`. The exact feasible point need never be written.

The selected initial jet is within `2·5^k ε` of truth. By (2) the
new estimate has error at most `4·5^k ε+ε≤5^(k+1) ε`. In particular
its zeroth coordinate at the end has error `≤2⁻ᵖ`. Each decision
has fixed dimension; each step rounds to fresh fixed-length dyadics
with `O(p+N+1)` bits on the bounded domain. There is no formula
with `N` blocks of unknown states. One may restart even on singular
fibers and change the representative discontinuously.

Use this construction independently for the polynomially many
[R17a-short §2](R17a-short.md#2-two-lengths-in-a-single-filter)
dates with `p=B+O(1)`, sufficient for its `c S/H` noise budget.
Since `N=O(S+1)` is polynomial in `B`, total bit work is polynomial.
The high internal precision pays for possible exponential growth in
the **polynomial** continuation length. Using (2) alone to reach
the exponential table horizon would not give this cost.

## 5. Eleven readings on one chart

We give a separate rank argument for **any fixed positive masses**.
For the relative output `q_x`, the time derivatives through order ten
have generic rank eleven on the twelve relative coordinates.
Rotation about `x` gives the upper bound. Here is the lower bound.

Multiply gravity by `η` and divide every row of order at least two
by `η`, as in [R25 §2](R25.md#2-a-rank-witness-with-zero-axial-spin).
At `η=0` these rows are the successive derivatives of the free-flight
force component

```
Σ_a c_a x_a(s) Q_a(s)^(−3/2),     a=q,r,r−q,
c = (−(m₀+m₁), −m₂, m₂),
x_a(s) = (a+s a′)_x,             Q_a(s) = |a+s a′|².
```

Use the columns `(1,1,s)` and `(s,0,2)` (axial coordinate first).
The quadratics `2+s²,4+s²,2s²−6s+6` have simple, pairwise disjoint
complex roots. The affine functions `x_q,x_r` are independent.

Suppose a variation kills the first two readings and **all** normalized
force derivatives. Then `δx_q=0`. The force variation is a sum with
numerators `c_a(Q_a δx_a−(3/2)x_a δQ_a)` over `Q_a^(5/2)`.
It vanishes as an analytic germ. Continuation around a single root
changes just one sign, so every numerator vanishes. Evaluate the
second at `s=0` and the third at `s=1`: `δx_r` vanishes at both,
hence identically. All three `δQ_a` must therefore vanish. Write
the transverse variations as `(a(s),c(s))` and `(b(s),d(s))`.
The squared lengths and transverse dot product give
`a+s c=0`, `2d=0`, `b+s d+2c=0`. As all four are affine, `c`
is constant and the two variations are `c(−s,1)` and `c(−2,0)`.
Exactly the infinitesimal axial rotation remains. Lean checks this
kernel directly from the separated numerators.

Already some finite set of rows has rank eleven by finite dimension.
The normalized rows are regular at zero gravity, so that minor
persists for small positive `η`. Time change `t=√η s` and launch
velocities divided by `√η` transfer it to unit gravity. By analyticity
on the connected ordinary launch domain, the rank is generic there.
To see that the **first eleven** rows suffice, if the generic rank
ever stalls, the next differential is a local analytic linear
combination of the previous ones wherever a maximal minor is nonzero.
Lie differentiating along the unit field sends `dP_i` to `dP_{i+1}`
on the physical sheet. The span is therefore closed under this
operation, so the rank cannot increase later on that open set.
This would contradict generic rank eleven if the stall were earlier.

Rotate to the slice `q_z=0,q_y>0`, away from the null set of axial
`q`. The rotation direction is transverse. At any rank-eleven point
the eleven scalar readings `0,σ,…,10σ` have invertible Jacobian on
the slice for all sufficiently small positive `σ`: taking forward
differences as in §1 gives convergence in `C¹` to the jet map by
joint analyticity. This is the fixed-design rank mechanism of
[Petrica–Popescu](https://arxiv.org/html/2408.14616v3). Take `σ`
rational with `10σ≤min(T*,T₀)`. On a sufficiently small rational
closed slice box the sample map has a uniform lower Lipschitz bound:
keep its derivative within half the least singular value of the
center derivative and integrate on segments. In the fit of §2 use
this box with the equations `w_a² |a|²=1`, `w_a>0`. Take the
short-flight boxes large enough for the rotated starts. We obtain a
rational slice launch within `C₅ e` of the rotated truth, for sample
noise `e`; rounding costs another `O(e)` within this bound.

**Order of selection.** Before choosing the common similarity band in
[R17a §2](R17a.md#2-enough-rows-at-exactly-prescribed-frequencies),
discard the null exceptional set (zeros of a nontrivial analytic minor
and axial `q`). A countable cover by interiors of such slice boxes
pulled back by the rotation, with rational meshes and positive interior
margins, retains positive outer measure in one choice. Shrink the
allowed similarity interval first so the rotated copies stay inside;
then select the common band, `L` and the net as before. The `33δ`
rounding errors still fit the margin. Thus one box, with no input
branch index, works for the whole new selection. The net count,
reversible launch tags and two-library comparison are unchanged
apart from constants.

**Error through the filter.** Take `e=c/H`. Undo the true rotation
for the estimate in the proof only; it leaves the entire observed
component invariant. The new rational slice launch is therefore,
up to this rotation, within `33δ+C₆ c/H` of the old scaled witness.
Use the tube proof of [R17a-short (1)](R17a-short.md) with that
initial radius: `S(33δ+C₆ c/H)→0`, so action doubling is excluded
and the scalar error from the old profile is at most
`C₇(1+34S)(33δ+C₆ c/H)`. Fix `h` large and then `c` small so
this plus `(D′+1)δ` is at most `A S/(128H)`, where `D′` is the
absolute Fourier sum bound and `A` the line floor in that proof.
This is precisely its budget (2). Evaluate the rational surrogate's
short samples by [R7](../paper/capped-date.typ) with the same numerical
allowance; confinement and separation follow from this tube and
rotation invariance. Its cost is polynomial as in R17a-short §4.
The filter returns the **true** label. No exponential sensitivity
estimate is used to propagate an `O(1/H)` launch error here.

## 6. Limits and checks

At one fixed tag the rows `j=0,1` have actual traces within
`O((1+T₀)/H)` throughout `[0,T₀]` by
[R17a-short §5](R17a-short.md#5-a-matching-noise-obstruction).
Their common midpoint rules out uniform decoding at a sufficiently
large constant times `1/H`, even from the entire interval. Thus
`B−O(1)` bits are necessary. The coefficient of `B` in §3 is not
claimed sharp. [R17a-sharp](R17a-sharp.md) obtains `B+O(1)` on the
original promise by comparing changes between successive filters.

For exact marked launches, `B` is read from the odd marker. R7 can
supply the fixed stencil to the indicated precision, then
[R17a-label §3](R17a-label.md#3-encode-depth-and-center) reads the
tag using the launch. The scalar reader alone only claims the bin.
Neither algorithm recognizes membership. The table conclusions retain
their original paper dependencies.

Lean proves the bounded next-row implication for Noetherian rings,
the short drift and stencil estimates, the restart error budget
and the separated free-flight kernel.
The contract composes the first results on arbitrary compact pair
domains. Newtonian specialization, bit complexity, algebraic
reconstruction, the rest of the rank proof, witness selection and transfer
to the filter are paper arguments.
