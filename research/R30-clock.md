# R30-clock · Learning through drifting close passages

[Version 1](https://github.com/stefan-ernst/three-body/blob/68563a469ef5e2afe4241f24c8e3733869e1e5fc/research/R30-clock.md) · 22 December 2026 · TB-234 · [Register](../RESEARCH.md) ·
[Comparison](../PRIOR_WORK.md#tb-234--can-a-pair-clock-remove-drifting-peaks) ·
[Lean](../ThreeBody/PairClock.lean) · [Contract](../scripts/contracts/PairClock.lean)

**Paper result.** The narrow physical-time history in
[R30-I §7](R30-I.md#7-polynomial-time-on-a-fixed-size-promise) can
be replaced by narrow positions, **lengths** and scaled velocities
in one of three pair clocks. Keep its physical size and growth
budget. Neither the successful pair nor the new terminal time is
supplied. No motion after the requested date is assumed.

This is a strict extension when the physical clock remains an
option. At the fixed masses `(1/2,1/2,1)` a rational spatial family
has exponentially many close passages. Even physical **velocities**
need exponentially many lag profiles at one cut. The pair-clock
records have polynomial width at **every** precision. The third
body is far away but finite. Dropping its perturbation would not
prove the result at high precision.

## 1. Input and test on one arc

Use `G=1`, positive rational masses, rational positions and velocities
in space, an ordinary segment to signed rational date `T`, and unary
precision `p`. Write `l` for the joint binary length excluding `p`.
Return all 18 entries to joint Euclidean error `2⁻ᵖ`. Remove the
free center, take `H=|T|`, and for `T<0` negate velocities at both
ends. Time zero is immediate. Write `x,v` for the resulting centered
motion in elapsed physical time `t`, and `d_ij=|x_j−x_i|`.

Fix the same size promise as R30-I. An integer `L≥l+1` bounds
`log₂(1+sup norm)` of the physical state, inverse gaps and fundamental
matrix from launch in the fixed span of centered positions **and
velocities**. Use the full physical variations in that space including
the free center, which costs only an affine shear. A fixed polynomial
`L(l)` may be built into the machine. If given instead, charge its
value. No width assumption on the variations.

Choose a pair `ab`. Write `μ=m_a+m_b`, `r=d_ab`, `w_i=r v_i`.
The alternative to physical time is

```
    dt/ds = g = (|w_b−w_a|² + r²)/(2μ),    t(0)=0,   t(S)=H.       (1)
```

All quantities in the numerator are squared on purpose. Also try
`g=H`, `S=1` with the same slots. On the true segment, each speed
and its inverse are `2^O(L)` and so are `S,1/S`. The new parameter
is uniquely defined by integration of `1/g` in physical time.

For **one** choice, require the following of each entry of
`Z=(x,w,d)` as a function of `s`. For every integer `j`, put `D=2^j`.
The complete rows

```
       u ↦ Z(iD+u),    0≤u≤D,    i≥0 integer,    (i+1)D≤S
```

must fit, to uniform error `2⁻ᵏ`, a common linear space of dimension
`poly(l+|j|+k+1)` for every `k≥0`. As in R30, arbitrary real profiles
and row coefficients are allowed. One polynomial works across the
family. The clock and pair may vary with the query. These are
**absolute dyadic lengths** in the new parameter, not divisions
of the unknown `S`. Nothing is assumed on an incomplete last row.
For `g=H` these are exactly the usual cuts on `[0,1]`; narrowness
of `x,v,1/d` implies the test by fixed products, since
`d_ij=|x_j−x_i|²/d_ij`. Thus the old sufficient condition is retained.

**Conclusion.** On this promise, deterministic prediction costs
`poly(l+L+p+1)` bit work and space, with polynomial allowed to depend
on the width polynomial. The latter need not be known. There are
no clock readings, phase data, membership certificates or samples
in the input. The algorithm learns compressed histories. It is a
promise solver, not a test for the growth bound.

## 2. No reciprocal history in the learner

Use the fixed orthonormal launch coordinates of [R30-D §5](R30-D.md#5-from-the-criterion-to-prediction).
There are at most 21 slots including the three lengths. In the
following equations `a_i(x,d)` is physical acceleration with `d_ij`
in its denominator, and `B_ij=(x_j−x_i)·(w_j−w_i)`. In `s` time:

```
      r x_i′       = g w_i,
      r d_ij d_ij′ = g B_ij,
      r³ w_i′      = g (B_ab w_i + r⁴ a_i(x,d)).                 (2)
```

[PairClock.pull](../ThreeBody/PairClock.lean) proves these identities
from `Solves` for any differentiable change of time, in three
coordinates. In the third equation clear the remaining denominators
by `∏ d_ij³`. Equivalently multiply the explicit right hand side
`F` in **all** slots by `D₀=r³ ∏ d_ij³`, obtaining a fixed-degree
polynomial `P`. In local cell coordinates of step `h`, use the
polynomial residual

```
                   D₀(Y) Y′ − h P(Y),                         (3)
```

alongside the same start and jump errors as R30-I. Do **not** add
`1/D₀` as a history to be learned. Do **not** conclude from a
small product alone that its second factor is small everywhere.

**Conditioning on the true segment.** In a complex tube of radius
`2^−O(L)` the denominator and its reciprocal, field and derivatives
through order two are bounded by `2^O(L)`. In `(x,v=w/r,c)` where
`c_ij=d_ij²−|x_j−x_i|²`, the three offsets are constant by (2)
([offset](../ThreeBody/PairClock.lean)). The chart and inverse
have moderate derivatives. Before the time change the physical
linearization at `c=0` is the Newtonian one with constant offsets
adding a bounded forcing per unit offset. Its subinterval maps in
either direction have size `2^O(L)` by the mass symplectic inverse,
the mass bit bound, variation of constants and `H≤2^l`.

For clarity, let `Φ_t` be that extended **physical** flow and `G`
its field. At a fixed parameter difference the physical duration `t`
is defined by `∫₀ᵗ (1/g)(Φ_u z) du = s`. Differentiating gives

```
   δt = −g(Φ_t z) ∫₀ᵗ D(1/g)(Φ_u z) DΦ_u(z) δz du,
   δZ = DΦ_t(z) δz + G(Φ_t z) δt
```

in this chart. This works also starting at either end of a subarc.
Hence all required transport bounds remain `2^O(L)`, without any
width assertion for the shear. These estimates are local along
the ordinary arc; endpoint derivatives use local existence.

## 3. Prefix discovery with a cleared defect

Here are the changes needed in the [R30-I proof](R30-I.md). Choose
`A=O(L)` with `2^A>S` for all choices, using (1) and the promises.
Use a full binary tree of depth `b` on `[0,2^A]`, taking `b` a
sufficiently large constant times `L+p+1`. Set `h=2^(A−b)`.
Only require fast success when asked for a prefix of **whole cells
ending at or before `S`** on a successful clock. Use the binary
schedule, `K=2^(b²)`, working exponent and residual tolerance `σ`
of [R30-I §§2,7](R30-I.md#7-polynomial-time-on-a-fixed-size-promise).
In particular `log₂ log₂(1/σ)=O(log b)`, and `σ` absorbs the entire
threshold reserve. The number of augmented directions is still at
most 22. All fixed products of the constants below are `2^O(b)`.

* **Local series.** On a smaller complex tube, `4h` times the field
  bound fits inside the tube and `4h` times its Lipschitz bound is
  small. Thus the true and sufficiently nearby cell series have
  the same radius-four and degree `8 log₂(1/σ)` estimates as in
  R30. For a rational restart compute these coefficients by adjoining
  `z=1/D₀` **for this one series only**, with `Y′=hzP(Y)`,
  `z′=−hz³ ∇D₀(Y)·P(Y)`. Use the polynomial Taylor recurrence and
  rounding bounds of [R30 §5](R30.md#5-arithmetic-and-certification).
  Reject a zero pivot. Division of bounded-height rational data
  costs polynomial bit work. No denominator slot is passed on.
* **Residual estimates.** Use the broken summed `H¹` norm on unit
  cells on the input side and summed `L²` plus jumps and start on
  the output side. At the true path `U`, the derivative of (3) is
  `D₀(U)(Z′−h DF(U)Z)`. Invert using the preceding transport bound
  from any chosen trace, adding jumps in either direction, then
  bound `Z′` by the equation. Both operator bounds are `2^O(b)`.
  At a predictor `Y` there is an **extra** term
  `(∇D₀(Y)·Z)(Y′−hF(Y))` ([linearize](../ThreeBody/PairClock.lean)).
  More directly the derivative of (3) differs from that at `U`
  in operator norm by `2^O(b) ‖Y−U‖` in a small broken ball:
  place variations without derivatives in sup norm by the cell
  trace bound and the one differentiated factor in `L²`. This
  needs no sup bound on the derivative of a fit. Absorb that
  difference in the inverse estimate. The same product estimate
  gives the quadratic Taylor remainder used in the refit.
* **Small nonlinear defect.** Up to the first exit from the smaller
  tube divide (3) by `D₀(Y)`, losing `2^O(b)` in the forcing norm.
  The [R30 §2](R30.md#2-local-norms-and-budgets) bootstrap with
  jumps gives sup error `≤2^O(b)σ`, well inside the tube, then the
  equation gives broken error of the same order on whole cells.
  A jump crossing the boundary is charged before integrating the
  next cell. This argument also gives the sup estimate **through
  the lesser of the prefix end and `S`**, even if the fit beyond
  that point is meaningless. For a partial final cell use just
  the integral and the full defect norm; no trace inequality on
  a vanishingly short interval is needed.
* **Search and arithmetic.** With these estimates the prefix hit,
  miss, and one-cell extension implications in R30-I §2 hold
  unchanged. On a candidate block the transferred linear residual
  in its (2) is the derivative of (3) with the same affine forcing
  and jumps. Thus restriction to a child, backward propagation,
  the dimension gain and the scale schedule use exactly the same
  inequalities. At the root of a partial request use its maximal
  complete dyadic blocks, just as for intermediate prefixes there.
  Every charged row is complete at its absolute dyadic length
  `2^(A−b+i)` for some height `i`. The widths in §1 at
  `10 log₂(1/σ)` bits therefore pay for all failed batches by
  R30-I §5, including transfer to the broken norm by interpolation.
  Products and derivatives in (3), the normal equations and the
  true nonlinear residual test require only a fixed number of
  copies of the layered tables. The degree is fixed in the slots
  and linear in the cell degree. The same factorial denominators,
  rational minors, rounded insertions and input radical bracketing
  give polynomial bit work. On any out-of-promise run reject
  undefined operations and insist on the final small residual,
  including the initial data and jumps.

This imports the **paper** prefix algorithm, not an assumed efficient
oracle for a fit. Constants in choosing `A,b` can be universal for
the fixed fields: masses and inverses are at most `2^l`, lengths
and inverse lengths at most `2^(L+2)`, and the finitely many norm
losses before setting the mesh are fixed products of such bounds.

## 4. Finding the physical date without overshooting it

Choose `ε=2^(−p−C(L+1))` so `H>2ε` and a physical time error `5ε`
costs less than `2^(−p−3)` in the centered state, using the physical
velocity and acceleration bounds. Increase the constant in `b`
so `h sup g ≤ ε/2` and the fitted state and clock errors below are
smaller than `ε/2`. For every successful residual test through `u`
form on request

```
                  t̂(z) = ∫₀ᶻ g(Y(a)) da,   0≤z≤u.
```

This is nondecreasing on **the entire fit** by the squares in (1),
even with jumps, negative fitted lengths or later denominator zeros.
Whole-cell prefix integrals are rational contractions with an index
mask. The estimate of §3, polynomial Lipschitz bound on the tube
and `S≤2^A` give `|t̂−t|≤ε/2` through `min(S,u)`. We never need
to verify a sign at exponentially many unknown points.

1. If `t̂(u)<H−ε`, necessarily `u<S`: otherwise `t̂(S)≥H−ε/2`
   contradicts monotonicity. Call this an early hit.
2. Otherwise bisect the **same** fitted clock to adjacent cell
   boundaries `z,z+h` bracketing `H−ε`, with the left strictly
   below it. Then `z<S` and `H−t(z)≤h sup g + 2ε`:
   either `S` lies in the cell or the right reading is accurate.
   [early and bracket](../ThreeBody/PairClock.lean) verify these
   implications. Decode at `z` using the trace on the preceding
   cell, or the launch at zero. Divide the scaled velocities by
   the fitted `r`, whose true value is at least `2^−L`. The
   `2^O(b)σ` error absorbs division and the fixed basis change.
   Reverse the velocity sign if needed, restore the exact affine
   center **at the requested date**, and round with a fixed joint
   error reserve. Reject failed divisions.
3. Give each choice and each prefix call a bit-step cap `2^q` at
   stage `q=0,1,…`, restarting the search each stage. Include
   setup, reads, tests, clock evaluation, decoding and output;
   an interrupted call never returns an answer. Start with empty
   prefix early and a sentinel at the far boundary, known larger
   than `S`. Bisect on **prefix length**. On an early hit replace
   the left endpoint; on timeout or failure replace the right one;
   on a crossing return as above. At adjacency with no answer
   abandon that trial. No monotonicity of the *search failures*
   is assumed.

At a sufficiently large polynomial cap, the qualifying clock
finishes every request ending before or at `S` within the cap,
including the final contractions. Thus the right search endpoint
stays strictly beyond `S` until an answer. The last grid point
at or before `S` cannot be early: its time is at least `H−ε/2`
([last_cell](../ThreeBody/PairClock.lean)). So adjacency without
an answer is impossible. All earlier answers are sound because
the size promise applies to **all** clock choices, independently
of their widths. There are only constantly many choices, `O(b)`
prefix requests per choice per stage, and geometrically increasing
caps. This proves the bit bound, including failures.

## 5. A strict fixed-mass example

Let `M=2^m`, `α=M⁻¹⁰⁰`, `q=M⁻³`, `e=(1−q²)/(1+q²)`,
`b₀=2q/(1+q²)`. Take masses `1/2,1/2,1`. The first two bodies
start at `∓X/2` with velocities `∓V/2`, and the third at
`α⁻¹ e₃` at rest, where

```
             X=(1−e)e₁,            V=b₀ e₂/(1−e).
```

Choose a positive rational date `H` within `M⁻¹²` of `2πM−1`
by dyadic approximation with `O(m)` bits. The input length is
`Θ(m)`. The initial span is spatial; the third body accelerates,
and its differential pull on the inner pair is nonzero already at
launch. Use (1) on the inner edge, `μ=1`.

### Regular equations for the proof

Now use `X,V` for the instantaneous relative inner variables,
`y,U` for the outer position relative to the inner midpoint and
its physical velocity, `Y=αy`. Write `r=|X|`, `w=rV`, `u=X·V`,
`E=|V|²/2−1/r`, `A=(|V|²−1/r)X−uV`. Let `F` be the outer
contribution to `dV/dt`, `G=dU/dt`. With `P(z)=z/(zᵀz)^(3/2)`,

```
 F = α² [P(Y−αX/2) − P(Y+αX/2)],
 G = −α² [P(Y−αX/2) + P(Y+αX/2)].
```

These are analytic near `Y=e₃, α=0, |X|≤3` using the branch
positive on the real reference. By [factor](../ThreeBody/PairClock.lean)
the clock is `r Φ`, `Φ=1+(2E+1)r/2`. In the following list
multiply **every right hand side** by `Φ` for differentiation in
`s`. Before that multiplication these are derivatives in Sundman
time, `dt=r dτ`:

```
 X′=w,              w′=2E X−A+r²F,
 r′=u,              u′=2E r+1+r X·F,
 E′=w·F,            A′=2(w·F)X−(X·F)w−(X·w)F,
 Y′=α r U,          U′=r G,                 t′=r.               (4)
```

These follow by differentiation on the ordinary arc, using
`X·w=ru`; [oscillator](../ThreeBody/PairClock.lean) checks the
component calculation. Compare the radial equation in
[Baù–Roa (7)](https://arxiv.org/pdf/1912.00795) and the pinned
[energy and vector system](../foundation/three-body-lean/ThreeBody/SpaceFlyoutLinkPoint.lean).
The augmented equations are used **only to prove the promise**.
No conditioning of arbitrary off-graph changes in a KS fibre and
no approximation at a binary contact are being assumed.

### Uniform continuation and physical transport

At `α=0` the reference has `E=−1/2`, `A=e e₁`, `Φ=1`,
`Y=e₃`, `U=0` and

```
 X=(cos s−e, b₀ sin s, 0),     r=1−e cos s,     t=s−e sin s.
```

All state entries except `t` are uniformly bounded, and `t` does
not feed back. The reference variational maps on any subinterval
of `[0,8M]` have norm `O((1+M)²)` uniformly in eccentricity:
`δE,δA,δY,δU` are constant. The two oscillator pairs `(X,w)`
and `(r,u)` have constant homogeneous generators, with bounded
forcing from those constants, including `δΦ=r δE`. Integrate
once more for `δt`. In particular no inverse periapsis length
occurs in this bound.

For complex `|α|≤M⁻¹⁶` the solution of (4) with the `Φ` factor
stays within `O(M³|α|)` of this reference on `[0,8M]`. Indeed
the initial scaled data are unchanged. On a fixed tube the field
after subtracting the reference linearization has remainder
`≤C(|α|+|error|²)` by analyticity, uniformly in `M`. Variation
of constants improves the first-exit bound `2C′M³|α|` for a
sufficiently large fixed `C′` and large `M`. This proves continuation
and holomorphic parameter dependence throughout the disk. The
perturbed variational map is still `O(M²)` by the same integral
estimate with generator difference `O(M³|α|)`; the multiplier on
its sup norm is `O(M⁶|α|)`.

At the real `α=M⁻¹⁰⁰` we have `r≥c M⁻⁶`, `Φ≥1/2` and both
outer lengths at least `1/(2α)`. The reference and perturbed
clocks exceed `H` at `8M`. By uniqueness with the physical
equations until first contact, these margins and bounded physical
velocities exclude loss of ordinary motion through the target.
The map taking physical initial conditions to the data in (4)
and its derivative have size `M^O(1)` by the initial margins.
For fixed physical output time the implicit endpoint correction
is `δs=−δt/(rΦ)`. Undo `Y=αy`, `w=rV`, restore the center and
use the preceding variational estimate. All physical variations
from launch are `M^O(1)` uniformly through `H`. This proves the
original size promise with `L=O(l)`.

### Width at all precisions

Expand (4) **in `α`**, not in time. At each order `n≥0` the
coefficients are finite sums of `s^a exp(i b s)` with integer
`b` and `a+|b|=O(n+1)` uniformly in `M`. Here are details of the
degree bookkeeping.

* The order-zero data are constants, first harmonics and a linear
  term. At positive order the unknown coefficients solve the same
  reference linear equation described above. It adds only a fixed
  amount to the bound `max(a+|b|)` of its forcing. For a constant
  or unit-frequency integrating factor, integrate monomials
  explicitly; resonance adds at most one power of `s`. There are
  only a fixed number of triangular stages.
* In the right hand side expand around the reference state. A
  monomial of explicit parameter order `h` in `d` positive-order
  increments carries coefficient of degree `≤C(1+h+d)`: the only
  nonpolynomial terms are `P` expanded about `e₃` with arguments
  `δY ± α(X₀+δX)/2`. The number of reference factors is bounded
  by the explicit parameter order plus a fixed constant. After
  removing the linearization, either `h≥1` or `d≥2`. For a term
  at order `n`, the child orders sum to `n−h`. In its expansion
  tree the sum of the `h` is `n`, every leaf or unary vertex
  consumes at least one, and branching vertices number at most
  the leaves minus one. Thus the sum of `1+h+d` is `O(n)`.
  Multiplication adds degrees and the linear solve adds a fixed
  cost per vertex. This proves the asserted linear bound.
* The required records use only fixed sums and products, `α⁻¹`
  for outer positions and lengths, and square roots of
  `(Y±αX/2)ᵀ(Y±αX/2)` based at one. The same count holds after
  multiplying the readout by `α`. In particular the three scaled
  velocities are combinations of `w,rU`, with **no division by
  `r`**. The inner length is the slot `r` itself.

The scaled readouts are bounded by `O(1)` on the parameter disk.
At the real parameter the ratio of radii is `M⁻⁸⁴`, so Cauchy
truncation through `O(k+m+1)` terms pays for `α⁻¹` and gives error
`≤2⁻ᵏ` even far beyond the perturbation scale. Each retained
exponential polynomial translates into the common real lag powers
times sines and cosines by the binomial and addition formulas.
There are only `O((k+m+1)²)` such profiles, even for arbitrary
translations on the arc. Neither constructing the series nor
knowing its radius is a learner input.

### Obstruction in physical time

At cut `j=m` use row `i` and lag `k/M`, `0≤i,k<M`. Modulo periods,
the mean anomaly of the reference at this physical time is
`(k−i)/M+O(M⁻¹²)`. The real perturbation changes `t(s)` by
`O(M⁻⁹⁷)` at fixed `s`; this is absorbed in the same error.
On the diagonal, the representative of `s` nearest zero modulo
`2π` has modulus `O(M⁻⁶)` since `1−e≥c M⁻⁶`. There
`r=(1−e)(1+O(M⁻⁶))` and `w₂=b₀ cos s+O(M⁻⁹⁷)`, where the
subscript denotes the second spatial coordinate. Off diagonal
`r≥c/M`: for `|s|≤π`, `|s−e sin s|≤C(1−e cos s)` by integrating
the monotone radius on the positive half and reflecting.

Thus the sampled relative physical velocity component `w₂/r`
has diagonal `M³+O(M⁻³)` and off-diagonal `O(M)` (even the
uniform bound on `w` suffices). An absolute unit error preserves
strict diagonal dominance for large `M`. The sampled fit has
rank at least `M` ([HistoryFit.peaks](../ThreeBody/HistoryFit.lean)).
Since the relative component is a difference, the two individual
velocity widths at two bits sum to at least `M`. The same argument
gives a width obstruction for the inverse radius, with diagonal
`(1−e)⁻¹+O(1)`. The physical state fails the old test while
meeting its growth promise. The large width is caused by when
the rapid motion occurs, not by expensive interaction logic.

## 6. Scope

This extends a launch-only **promise** theorem. It neither tests
the physical growth budget nor supplies a general separation of
easy and hard queries. In particular, when two independent close
passage schedules are present, a clock tied to one pair need not
align the other. Can a single positive clock assembled from all
three scaled pair motions remove moving peaks without hiding a
wide accumulated interaction in the new parameter? Any such test
must include the cost of recovering the requested physical date.

[R30-clock-2](R30-clock-2.md) answers this for slow relative drift
with a common kinetic clock and gives a separation from every
single-pair choice here.

Lean checks the Newtonian pullback, quadratic speed identity and
bound, offset and residual derivative identities, oscillator
calculation and clock comparisons. The estimates on the learner,
bit cost, analytic continuation, widths and physical family are
paper proofs. No external hardness premise is used.
