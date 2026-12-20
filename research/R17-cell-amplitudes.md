# R17-cell-A · Five phase laws without a rate test at readout

Version 1 · 20 December 2026 · TB-176 · [Comparison](../PRIOR_WORK.md#tb-176--polynomial-amplitudes-through-resonances)

**Paper result conditional on R17-cell's seed construction.** Learning
the seed still uses moments of the full state and reciprocals.
The [question at the end of R17-cell](R17-cell.md#6-joint-selection-and-proof-boundary)
has a positive answer for uniform absolute error. The separate exact
amplitudes obtained there by division can have poles. Change how the
primitive is represented **before** approximating the amplitudes.
For example

```
∫₀ᵗ exp(iλs) ds = exp(iλt) t ∑_{n≥0} (−iλt)^n/(n+1)! .
```

This keeps the phase at the upper endpoint, even at `λ=0`. Using it
for every term from the start would charge the value of the horizon.
The point is to use it only at orders already large enough to pay.

## 1. Statement

Take `N=2^B`, `H=N²`, masses `(1,μ,μ)` with some fixed rational
`0<μ<1`, and the centered cell convention of [R17-cell §1](R17-cell.md#1-statement-and-format).
For some integer translate of the unit cube and `η>0`, at every
sufficiently large `B` at least `η N^12` closed cells have the following
properties, simultaneously for every real address `u∈[0,1]^12`.

1. Given only the masses, `B` and lower corner, a deterministic search
   in polynomial bit work in `B+1` produces one verified R17-cell seed
   with five rational-coefficient polynomials `Ω(u)` of bounded degree.
   These polynomials are fixed **before** precision, address and date.
   Ordinary motion is certified for `|t|≤H`.
2. Given also `p≥0`, compile in polynomial bit work in `B+p+1` a finite
   list for the first centered position component of body 1:

   ```
   Re ∑_k A_{p,k}(u,t) exp(i t k·Ω(u)).
   ```

   Each `k∈ℤ⁵`, each amplitude is an ordinary polynomial over the
   Gaussian rationals. The entire written list, including degrees,
   absolute label sizes and coefficient bit lengths, has polynomial
   bounds. Error is `≤2^−p` throughout the real cell and signed interval.
   The same construction works jointly for all 18 outputs. There are
   no divisions by address-dependent quantities, decisions on a rate,
   address partitions or time samples in this compilation or formula.
   Taking `p→∞` gives the exact component uniformly. We do not assert
   exact finite polynomial amplitudes for a primitive with varying rate.
3. Rational readout takes polynomial bit work including `bits(u)+bits(t)`.
   With dyadic oracles polynomially many bits also suffice. On the
   **same** cells the scalar list alone and energy and spin give the
   [R25a](R25a.md) labeled readout through `|T|≤H/2` with constant extra
   precision. The latter decoder still compares noisy denominators.

The construction uses the R17-cell paper proof, including its search
from capped launch moments, and [R17c §§2–3](R17c.md#2-a-finite-test-using-the-force).
The scalar-to-state corollary additionally uses R25. No reference torus,
successful index, frequency or trajectory data are inputs. The seed
construction encodes short windows and the result represents a whole
interval. It is not a theorem about obtaining just a scalar seed or
arbitrarily distant dates on a single fixed rational orbit.

## 2. Rejecting a misleading earlier hit

Write `|·|₁` for the sum of absolute monomial coefficients over all
components, using `|Re|+|Im|` for complex coefficients. Include a
positive integer `d` in the fixed program guesses of R17-cell §5. Put

```
K = 2^⌊B/d⌋,       G = 2^⌊B/8⌋,       Ω₀ = Ω(0).
```

In addition to the old tests require

```
4K ≤ G,      |Ω|₁ ≤ B+1,      |Ω−Ω₀|₁ ≤ G⁻²,
|k·Ω₀| > G⁻¹   for all 0 < |k|∞ ≤ K.                         (1)
```

The last test is **not** enumeration. For each of ten signed coordinate
choices ask whether `−K≤k_i≤K`, one specified signed coordinate `≥1`,
and `−1/G≤k·Ω₀≤1/G` are feasible over five integers. Clear rational
denominators by positive products. The coefficient lengths are polynomial
in the seed length and `B`. [Lenstra's fixed-variable theorem](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1983i/art.pdf)
gives deterministic polynomial bit time. Reject if any answer is yes.
The zero label is excluded **by the signed coordinate**, not by a
nonlinear condition. Include the check in every program's time cap.

Why can the search still succeed? In [R17-cell §§3–4](R17-cell.md#3-why-small-formal-defects-exist)
the constructed polynomial has `|Ω−Ω₀|₁=O(N^−1/3)` by the joint Cauchy
estimate on the `N^(1/3)` disk and coefficient interpolation error
`≤N^−500`. Even a fixed shrink of that disk retains this order.
Also `|Ω₀−ω|₁=O(N^−1/2)` for the reference Diophantine vector in
radians. Choose a fixed `d>8(τ+1)` for its exponent `τ`. On the box,

```
|k·Ω₀| ≥ γ(5K)^−τ − O(K N^−1/2) > G⁻¹
```

eventually, and the other tests also hold. This uses the reference
only for existence. Every earlier accepted seed now has (1) whether
or not it is close to that reference. As in R17-cell, the good program
finishes by a fixed stage on a common positive class; the possible
earlier `d` are then bounded by a fixed constant as well. We use this
last fact in the polynomial cost, not a uniform exponent for arbitrary
externally supplied seeds.

## 3. Two ways to integrate a label

Use the correction parameter `z` of [R17c (1)–(4)](R17c.md#3-a-series-in-corrections-not-in-time).
Choose `m=O(p+1)` with the physical error from dropping orders `≥m`
at most `2^(−p−2)`. Include centering and conversion in the output.
Build the first `m` orders by the same truncated polynomial operations
and primitives from zero. Keep labels as vectors; add them on products.
No sorting or merging of specialized frequencies is needed.

Compute a bound `L` on `|k|∞` at **all** intermediate operations.
For example start with the largest seed label size, take maxima on
sums, add bounds on products (including the degree splits), and keep
the bound on integration and at zero. Ignore structurally absent
orders, in particular the constant term of the correction and of the
binomial argument. This last rule matters: [the tree count](R17c.md#why-the-work-stays-polynomial)
charges each update to a positive correction degree and each binomial
factor to its `zD` or a child edge. Thus every expanded term uses
`O(m+1)` seed factors and primitives, with the same bound for partial
products, and `L=O((m+1)(B+1))` on the successful search. This count
allows a primitive to keep the label **or** reset it to zero.

Introduce a second formal variable `v` for the approximation, shared
by every primitive. We want the value at `v=1`. For each compilation
use just one of the following rules throughout.

### Small box used: `L≤K`

For `k=0`, integrate the polynomial in time from zero. Otherwise put
`c=k·Ω₀`, `b=k·(Ω−Ω₀)`. Use R17c's nonzero recursion with each inverse
`1/(iλ)` replaced by

```
(ic)⁻¹ ∑_{n≥0} (−b/c)^n v^n .                                  (2)
```

In particular the constant from integrating a pure phase goes to
label zero. Do not modify the actual phases. At `v=1` this is exact:
`|b|₁/|c| ≤ K/G ≤ 1/4`. The sum of absolute coefficients with weight
`2^n` on `v^n` is `≤2G`. No estimate of a complex **wound phase** in
the launch variables is involved.

### Large box used: `L>K`

Now `H=2^(2B) < (2K)^(2d) ≤ (2L)^(2d)`. The horizon value itself is
polynomial in `B+p+1` on these compilations. Keep **every** primitive
at its incoming label, including the zero label. On `t^j` in the
amplitude of label `k`, write `λ=k·Ω(u)` and use

```
∑_{n≥0} v^n (−iλ)^n j! t^(j+n+1)/(j+n+1)! .                    (3)
```

At `v=1` multiplying by the unchanged phase gives the primitive:
differentiate term by term, cancel consecutive terms and check the
zero initial value. For a sum over `0≤n<D` the derivative misses
exactly `exp(iλt) (−iλ)^D j! t^(j+D)/(j+D)!`. Integration bounds the
error by `|t|^(j+1) (|λt|)^D/D!`, including for `D=0`. The power formula
holds for both signs and at `t=0`; there is no division by `t` in (3).
Zero frequency requires no change. At weight two in `v` and `H` in
time, (3) costs at most

```
H^j · H exp(2H |λ|₁) ≤ H^j · H exp(2HL(B+1)),                   (4)
```

since `j!/(j+n+1)! ≤ 1/n!`. Its log cost is now polynomial.
Applying (3) at low orders without first checking this budget would
lose the theorem.

## 4. A single truncation, including nested integrals

Use the sum of absolute coefficients, charging `2^n H^j` for `v^n t^j`,
unit weight for the `u` monomials and the formal phases. This norm is
submultiplicative, including after collecting labels. In the first
case degrees in time are bounded by some computed `J=O(m+1)` by
the tree count (add the seed time degrees and the number of primitives).
One primitive increases mass by at most

```
max(H, (2(J+2)·2G)^(J+2)).
```

Indeed the nonzero recursion divides by the series denominator as
in (2), multiplying by at most `J` at a descent, and ends with at most
two terms. For `H≥1` lowering the time degree is free. In the second
case (4) is an operator bound **independent of the incoming degree**.
Consequently all the infinite series used here converge absolutely
in this norm. Evaluating at one recovers the exact first `m` correction
orders, by induction on the finite arithmetic program; the primitive
interchanges with absolutely uniform sums on the real interval.

For an explicit guard compute integer upper bounds on log₂ mass:
start with nonnegative bounds on leaves, add on products, take one
plus maximum on binary sums and add an integer ceiling bound for the
primitive factor on integration. In (4) use `2B+4HL(B+1)` for the
log of the factor. Compute bounds separately by correction order
before summing. The program has polynomially many gates before the
`v` expansion. Each maximizing product tree has polynomial size by
the same positive-degree count: unbounded fan-in binomial powers
use only positive-degree children, and summation chains on each
edge have at most the program length. Thus the resulting bound `S`
for the output is polynomial in `B+p+1`, including on both branches.
The time degree bound `J` need only be computed on the first branch.

Truncate **all operations** modulo `v^D` with `D=S+p+3`. Nothing
low is lost: neither primitive lowers `v` degree. The missing mass
at one is `≤2^(S−D)` in the sum over physical entries, hence also
in joint Euclidean norm. In the second case a term at degree `n<D`
has time degree at most the sum of its seed time degrees, number
of primitives and `n`: the increments beyond one at an integral
are paid by its own `v` factors. The additional offset degree in
either case is at most `n deg Ω`. Thus no nested integration creates
a tower of degrees. Evaluate `v=z=1` after truncation. The seed can
be retained unchanged at all precisions, although the representation
of a correction can change with `p`.

**Bit accounting.** There are fixed numbers of offset and phase
variables. Dense tables indexed by their powers or labels and the
three degrees in `z,v,t` have polynomial size. Truncated convolutions,
the `O(J+1)` low recursion and the expansion of (3) by successive
multiplication and integer division have polynomial arithmetic cost.
Include in a common denominator product the input, field and binomial
denominators, all `1/c` denominators for nonzero labels actually in
the polynomial box in the low case, and all integers through the
computed degree bounds plus two. Never list the box of radius `K`
when it is larger than `L`. This product has polynomial bit length.
Each expanded term uses polynomially many such factors: at most
`O(m+1)` primitives, each with at most `J+1` reciprocal factors in
the low case, and at most `D` further powers along the whole tree.
Thus a polynomial power of the product clears all partial sums.
The same absolute majorants bound their numerator lengths after
clearing, including partial geometric sums or powers before division
(alternatively bound each expanded term and count polynomial-size
trees with polynomially many choices per vertex). Reduce as one goes.
No real oracle or root isolation is required in the compiler.

For rational readout use exact polynomial arithmetic and evaluate
the phases with polynomially many guard bits as in R17-cell §5.
For oracles the displayed mass also bounds first derivatives of the
list up to polynomial factors in degrees, `L`, `B+1` and `H+1`, by
the product rule on the real box. Their **logarithms** are polynomial.
Round and clip first. Reserve the remaining error for the phase,
input and output roundings. Neither rounding nor arithmetic requires
deciding whether a frequency vanishes.

## 5. The same rows for one coordinate

Use R17-cell §6 with the extra program and bounds above. Before
selecting a positive outer-volume class remove the null sets of
[R25a §2](R25a.md#2-one-short-good-shift) and include its finite
dyadic shift list, margins and evaluation budgets in the countable
choices. For this **longer** interval the inverse-mesh tracking
estimate alone would not suffice. Instead use R17-cell §3: the
constructed seed is uniformly close to the limiting torus at **all
real phases** and all real addresses, and the actual solution differs
from that seed by at most `R`. Hence it lies in the open shift tube
for large `B`, even if the search returned a different accepted seed.
The selected cells also retain R17-cell's interior degree obstruction.

For `|T|≤H/2` use the scalar list at `T+jh` with the fixed R25a
guard and round the replies, allowing an extra bit. Compute energy
and spin from the actual centered launch. Assuming R25's paper inverse
(TB-177) and R25a's conditioning argument, the decoder gives the labeled
state at `T` using the one list. No new seed is needed, even at a
zero of the R25 denominator. The grid, normal-form, search and
bit-cost proofs are paper arguments. The [Lean checks](../ThreeBody/PhaseAmplitude.lean)
and [independent contract](../scripts/contracts/PhaseAmplitude.lean)
isolate the primitive and budget estimates.

**Open.** Can one learn the seed from moments of the one component
alone, without using moments of the remaining state and reciprocal
slots in R17-cell §4? The reduction here removes them from the
delivered list, not from its construction.
