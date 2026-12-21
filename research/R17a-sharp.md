# R17a-sharp · Sharp precision on every promised row

Version 1 · 21 December 2026 · TB-203 · [Comparison](../PRIOR_WORK.md#tb-203--sharp-precision-without-choosing-a-chart)
· [Lean](../ThreeBody/SharpLabel.lean) · [Contract](../scripts/contracts/SharpLabel.lean)

**Question.** Can we attain the precision of the eleven-reading chart
in [R17a-fixed](R17a-fixed.md) without restricting the family?

**Paper theorem.** Yes for precision. Keep **all** the rows and constants
of [R17a-short](R17a-short.md), including `h`. For any fixed `T₀>0`,
use the finite stencil of R17a-fixed §§1–2 in `[0,T₀]`, with its boxes
chosen to include the physical starts with margin. There is a fixed
rational `c>0` such that the depth `B` and these readings, each with
arbitrary absolute error at most `c/H`, suffice to recover the exact
integer `j` in polynomial bit work for all sufficiently large `B`.
Use fixed-length dyadics, splitting the error budget for rounding if
necessary. This is **`B+O(1)` bits**. The converse holds even for the
whole interval by R17a-short §5. The number of readings here is fixed
but not bounded by eleven in this proof.

As before `H=Ld²`, `d=2^(⌊B/2⌋−h)`. Write `Δ=1/H`, `δ=2⁻ᴮ`,
`λ=λ₀+jΔ` and `X` for the actual rational relative launch. The line
belongs to the old scaled torus witness `X*`, with `|X−X*|∞≤33δ`.
The reader is given neither launch. Its internal calculations extend
to polynomial physical times. The result is a frequency identification
step for the recurrent table, not a predictor for arbitrary motion.

**Idea.** Continuing a noisy jet step by step can cost exponentially
in the continuation length. Compare instead the *changes* in successive
frequency estimates. A closed-ideal theorem charges a fixed finite
number of derivatives for converting their smallness to a Lipschitz
bound in the observed jet. Those derivatives decay fast enough to
sum. A trial launch need not have a known torus: check just enough
derivatives at the trial to justify the same comparison.

## 1. Finite derivative loss, including singular pairs

Let `P_i` be the Lie derivatives of the scalar of R17a-fixed §1,
restricted to the **physical** positive sheet (12 launch variables).
Use that note's order `n`, jet `J=(P₀,…,P_n)` and two-copy generators
`b_i(U,V)=P_i(U)−P_i(V)`. Take an open ordinary launch domain `O`
and a compact subset `K` containing all starts to be compared, with
margin in `O`. We may use fixed size bounds and lower bounds on edge
lengths, with slack for fitting and rounding. Norms below are max norms
or their induced matrix norms.

On `O×O` consider the smooth ideal

```
E = Σ_{i=0}^n b_i C∞(O×O),       d(U,V)=‖J(U)−J(V)‖.
```

The `b_i` are analytic, so `E` is closed in the smooth Fréchet topology
by [Malgrange VI §1](https://mathweb.tifr.res.in/Documents/Publications/Studies/SM_03-Ideals-of-Differentiable-Functions.pdf).
Indeed membership is formal membership at each point; each formal
ideal is closed in the order topology by Krull intersection, so one
can test all finite truncations by closed linear conditions. For
each `F∈E` one has `|F(U,V)|≤C_F d(U,V)` on `K²` by bounding its
smooth coefficients. Hence for **one** integer `m` and constant `C`,

```
|F(U,V)| ≤ C d(U,V) ‖F‖_{C^m},             (U,V)∈K².            (1)
```

Here we use compactly supported `F` and can take the global sup of
partial derivatives through `m`. To see this, the closed sets given
by the pointwise inequalities with `C_F=1,2,…` cover `E`. Baire
gives one with interior. Subtract its center and rescale a basic
seminorm ball at zero. An increasing compact exhaustion with increasing
derivative order defines the topology, so one finite seminorm suffices.
No division at `d=0` and no smooth inverse of `J` are required.

**Why our functions belong.** For any finite set of sample times
where both flows exist on a pair of open neighborhoods, the scalar
differences belong locally to the ideal. In fact along the two
orbits the vector of `b_i` satisfies a linear system: shift rows
and the polynomial last row of R17a-fixed (1). Its fundamental matrix
is smooth in the pair of starts for each fixed time. We need no size
bound for this matrix. Differences of any common smooth function of
the sample lists are also in the ideal locally. Where the lists agree,
integrate its differential on a small convex ball about the common
list. Where they differ, at least one generator is nonzero. Multiplying
by a smooth cutoff supported inside the neighborhoods and extending
by zero gives global membership by partition of unity.

In particular (1) applies to two launches that may be far apart.
Merely proving equality of frequency readouts when `d=0` would not
give (1).

## 2. The same carrier on each side

Write `s=τ+1`. For integer scales `b₀≤b≤B`, use the two averages
`U_b(g),V_b(g)` of [R17a-short §2](R17a-short.md#2-two-lengths-in-a-single-filter)
with `b` replacing `B` **only in the filter**. In particular
`S_b=C₁ b^s`, shift `S_b`, sampling rate `R_b=C₀b`, and the support
ends before `34S_b`. Use the exact averages of a launch `Z` to define

```
Q_b(Z,g) = V_b(g)/U_b(g),
F_b(Z,g) = Re [ g + log Q_b(Z,g)/(2πi S_b) ],
w_b      = 1/(2048 S_b).
```

Use the principal log. In derivatives with respect to `Z` the carrier
`g` is **held fixed**, even when chosen using trial data. A carrier
is good at `b` if `|g−λ|≤w_b`. Allow it to be just outside the search
band. In the box estimates this changes a detuning at the edge of
the no-alias range by at most `w_b/R_b`.

For a good carrier the old target contribution to `U` differs from
its coefficient `z` by at most `|z|/4` by positivity and support.
At depth `B` the sideband and tracking estimates of R17a-short §3
give `|U|≥|z|/2` and

```
|Q_B(X,g)−exp(2πi S_B(λ−g))| ≤ S_B Δ/16,
|F_B(X,g)−λ| ≤ Δ/16.                                           (2)
```

For clarity, even if `g` falls just outside the band, for a retained
sideband `v=(λ_k−g)/R_b` one has `N_b dist(v,ℤ)≥1`, where
`N_b=R_b C₁ b^τ`: use the divisor gap at `λ` for the zero integer
and `|v|≤1/2+w_b/R_b` for other integers. The `b` boxes thus still
give `2⁻ᵇ`. At `B` use exactly the original tail and tracking budget
(2) of that note; the log has derivative bounded by two on the short
comparison segment about 1. No increase of `h` is used.

We will also use, for `b₀` large, `b<B` and good `g`,

```
|F_b(X,g)−λ| ≤ w_{b+1}/4.                                     (3)
```

Indeed leakage and tracking cost `O(2⁻ᵇ+S_b δ)` in the averages,
uniformly since `B≥b`. The log divides this error by order `S_b`.
For good carriers at every scale `|U|>A/2` and `|Q−1|<1/16`
at truth, with `A` the fixed line floor of R17a-short.

## 3. Flat changes near the true launch

Put `p=10s`. For **any fixed** `M` and any good `g,g′` at adjacent
scales `b,b+1`, the difference

```
D_b(Z) = F_{b+1}(Z,g′) − F_b(Z,g)
```

is `O_M(b^(−M))` on a ball of radius `4 b^(−p)` about `X*`.
More precisely the estimate holds for the holomorphic expressions
inside the real parts on the complex polydisk. Hence derivatives of
any fixed order are smaller than any prescribed inverse power on
the half disk, by Cauchy with a larger `M`. Constants and starting
scale may depend on the order. Only finitely many will be needed.

**One normal form for both scales.** Use the uniform analytic section
coordinates and passive variables of [R16d v2](R16d.md#canonical-coordinates-along-the-whole-section-torus)
in the TB-182 budgets, transported by bounded similarity. In period-one
angles the Hamiltonian is `const+ω·I+O(I²)`. For any fixed `l≥2`
write it as `N(I)+O(I^(l+1))` by a canonical change fixing the torus.
Here the remainder notation denotes a norm bound with analytic
coefficients. Only the finite-order part of the normal-form argument
is needed, cf. [Bounemoura–Farré Thm 1](https://arxiv.org/pdf/2105.01297).
At degree `j=2,…,l`, remove the nonconstant angle modes of the
homogeneous term by the time-one change generated by the solution
of the homological equation, dividing by `2πi k·ω` with the cancelling
sign. The Diophantine bound and analytic Fourier decay bound this
generator on a smaller fixed strip. Its angle and action changes are
`O(I^(j−1))` and `O(I^j)`, and brackets with degree at least two have
degree at least `j+1`. Shrinking strips and action radii finitely
often gives uniform bounds from the original budgets. The passive
direction is constant. This needs no smooth choice of charts between
different witnesses.

Let `r=b^(−p)`. For complex starts in the disk the new initial action
is `O(r)`. Through `T=34S_{b+1}` it stays so by first exit since
`T r^l=o(r)`. The action moves by `O(T r^(l+1))` and the angle differs
from translation at `ν=∇N(I_initial)` by `O(T r^l+T²r^(l+1))`.
The imaginary angle displacement is `O((1+T)r)=o(1)`, justifying
the strip restriction by the same first-exit argument. Choose `l`
large for the requested `M`. Up to an arbitrarily small inverse power,
both filters see one translated analytic profile, with
`ν−ω=O(r)` and the same initial phase, action and passive parameters.

**Filtering on the disk.** For either scale `a=b,b+1`, the tail
above `|k|₁=J_cut a` (the cutoff constant of R17a-short) is
exponentially small by a uniform smaller strip,
including the imaginary translation. This only needs some exponential
rate, not the exact `2⁻ᴮ` of (2). In the retained set
`|k·(ν−ω)|=O(br)`. For `k≠ℓ` and `v=(k·ν−g_a)/R_a`,

```
N_a dist(Re v,ℤ) ≥ 3/2,           R_a S_a |Im v| = o(1).
```

Indeed `C₁a^τ γ₁a^(−τ)≥2`, and the losses are `O(1/a+a^(τ+1)r)`;
the alias edge has distance at least `1/2−o(1)`. In the geometric
sum the numerator is at most `2+o(1)` and the denominator at least
`4 N_a dist(Re v,ℤ) exp(−π|Im v|)`. Thus each short box costs at
most `1/2` for large `b`; the long box and shift cost at most `1+o(1)`.
The selected coefficient stays within `O(r)` of `z` and the phase
spread on the support is at most `2π·33/2048+o(1)`. The denominator
stays bounded below, and the shifted quotient for the single line
is exactly `exp(2πi S_a(ℓ·ν−g_a))`. Its log uses the same branch
at both scales. Both holomorphic estimates therefore equal `ℓ·ν`
up to `O_M(b^(−M))`. Subtract **before** bounding `ν−ω`: that
shift itself need not be flat.

## 4. Finite tests on a trial

Fix `m` of (1), `a=4p`, `q=2m+2`. Use `b₀` sufficiently large for
the bounds below. A rational trial `Y∈K` supplies its own rational
carriers `g_b` (§5). Require the following on the trial only:

1. Its physical flight through `34S_B` stays in a fixed compact
   ordinary region with slack for the true family. For all `b`, on
   `[0,34S_b]` all forward state transition matrices have norm
   `≤b^(3s)` (fixed factors may be added).
2. At each scale `|U_b|≥A/3`, `|Q_b−1|≤1/4` at `Y`.
3. For `b<B` every partial derivative through order `q`, including
   value, of `D_b` at `Y` has modulus `≤b^(−am−4)`.

We specify finite sufficient tests with slack below. They only
use the trial and the carriers, not the good-carrier predicate.

**Consequence of the tests.** The complex physical flow over either
scale is bounded and holomorphic in the initial polydisk of radius
`2b^(−p)` about `Y`. Indeed on a uniform complex thickening of the
real compact region the nonlinear remainder about the real path
is bounded by `C|u|²`. For displacement `u` and transition bound
`P=O(b^(3s))`, variation of constants through `T=O(b^s)` gives

```
sup |u| ≤ 2P b^(−p) + C T P (sup |u|)².
```

First exit at `4P b^(−p)` is impossible since `T P² b^(−p)=o(1)`.
This also keeps the filtered values within `o(1)` of the center
ones by positivity. The log expressions are bounded and holomorphic
there. Thus the order `j` Taylor coefficients of `D_b` in real
variables at the center are bounded by `C b^(pj)` (take real parts).

Multiply `D_b` by a fixed smooth unit bump rescaled to radius
`b^(−a)` about `Y`, equal to one at its center. The resulting
`C^m` norm is `O(b⁻⁴)`. In rescaled coordinates the Taylor polynomial
through `q` costs `O(b^(−am−4))` even after `m` derivatives by test 3.
The tail costs `O(b^(−(a−p)(q+1)))`, since fixed-dimensional shell
counts and the differentiation factors are polynomial in the order.
Returning to physical coordinates costs at most `b^(am)` and
`(a−p)(q+1)≥am+4`. The same estimates hold about `X` whenever
both carriers are good, by §3 and `33δ=o(B^(−p))`.

Apply the **product** of the two bumps to `D_b(U)−D_b(V)` on
the two neighborhoods. Cross derivatives obey the same bound by
rescaling both variables together. This is an element of `E` by
§1 because the filters on both sides use exactly the same carriers.
For `k=b−b₀`, increasing the fixed `b₀` absorbs the uniform constant:

```
|D_b(X)−D_b(Y)| ≤ C d(X,Y) [1/(k+1)−1/(k+2)].                  (4)
```

Indeed the bracket is `1/((k+1)(k+2))` and dominates the `C^m` norm
for large `b₀`. Fixed margins ensure the supports lie in `O²`.
The role of the tests is to justify this estimate for *any* accepted
trial, even if its long-run dynamics are unknown.

## 5. Constructing and checking the trials

**List.** Use the polynomial sample fits of R17a-fixed §2 at error
`e=cΔ`, now imposing the positive physical equations for the inverse
lengths and fixed compact size and separation bounds with interior
margin at truth. Partition the bounded 12-dimensional start box into
closed boxes of diameter at most `B^(−2p)`. There are only polynomially
many. For each feasible box use real bisections retaining feasibility
to choose one rational trial within `O(e)` of a feasible point.
The rounded physical variables determine their own positive inverse
lengths. Allow slack in `K` for rounding. True launch feasibility
gives at least one trial within `2 B^(−2p)` of `X`. **All** trials
satisfy

```
d(X,Y) ≤ C₀′ e                                                   (5)
```

by the fixed stencil inequality and bounded derivatives of `J`.
This is a fixed-dimensional real feasibility calculation with
polynomial degrees and bit sizes as in that note, not an enumeration
of the dyadic launches.

**Start and update.** For each trial passing the flight check, use
the original coarse grid at the fixed scale `b₀` to maximize `|U|`
on the trial, computing values within `A/128`. On this fixed time
interval the two-copy linear equation in §1 has bounded coefficients
on the two compact paths, so true and trial samples differ by
`O(d(X,Y))` with a fixed, possibly very large constant. Hence the
selected preliminary carrier has true `|U|≥|z|/2` and detuning
`S_{b₀}|λ−g|≤1/8`: the grid maximum at truth is at least `5|z|/8`
and outside this arc the modulus is at most `|z|/4`, by R17a-short
§3 with error `O(δ S_{b₀})`. On that arc the short boxes suppress
all retained sidebands as before. The preliminary `F` at truth is
within `O(2^(−b₀)/S_{b₀}+δ)` of `λ`, and its quotient is in the
right half-plane with a fixed margin. The trial expression differs
by `O(d(X,Y))`. Round it with error `≤w_{b₀}/4` to obtain the
**first** carrier `g_{b₀}`. For large fixed `b₀` and then large `B`
this carrier is good. The preliminary carrier is not used in (4).

Now evaluate `F_b(Y,g_b)` and round to form `g_{b+1}` within
`w_{b+1}/4` of that evaluation. At the last scale return a rational
`z_out` within `Δ/16` of `F_B(Y,g_B)` and select the nearest bin
`λ₀+jΔ` by rational rounding. Use only trials passing all tests.
All carriers can be kept in a fixed bounded enlargement of the band;
reject exits. At the initial good carrier,

```
|F_{b₀}(X,g_{b₀})−F_{b₀}(Y,g_{b₀})| ≤ C₁′ d(X,Y)              (6)
```

by the same fixed-time estimate and the denominator and log margins.

**Finite flight check and cost.** Here are details to ensure the
universal path and derivative bounds in §4 are not oracle inputs.

* On nested compact ordinary domains use a fixed rational time step
  small enough that starts in the inner guard have a guaranteed
  flight in the larger domain with displacement below the margin and
  both tangent and inverse tangent norms at most two. Uniform field
  and first derivative bounds there suffice. Leave a further fixed
  margin at true paths. Verify the smaller guard at grid points with
  enclosures; insert filter dates and scale endpoints into the mesh.
  For each prefix check transition matrices between all ordered mesh
  pairs against `b^(3s)/8` with absolute error at most one, accepting
  only with the error included. Between mesh points two extra short
  factors suffice, giving test 1 (a single short segment costs two).
* For precision `2⁻ᴾ` the short maps and their derivatives through
  fixed order `q` are computable in polynomial work in `P` and date
  length by R17a-fixed §2, using the physical lift. Square roots on
  the guard use bisection; Cauchy on a smaller uniform start disk
  bounds differentiated tails. Over `n_t` mesh steps one may spend
  `P+poly(n_t+1)` working bits. Indeed each local map is uniformly
  Lipschitz, so rounded state errors grow by at most a fixed factor
  per step plus local errors. Compose the Taylor jets at these starts,
  truncating at `q`. In order `i` the recurrence is linear in the
  top derivative with bounded matrix and a fixed polynomial in lower
  orders. Induction bounds all sizes by `exp(O_q(n_t+1))`. On boxes
  twice these bounds each jet composition has Lipschitz constant at
  most `exp(O_q(n_t+1))`, including dependence on the start by the
  next derivative bound. Perform local polynomial evaluations at
  rational arguments exactly before rounding. Thus `P+O_q((n_t+1)²)`
  fractional bits at step boundaries with sufficiently
  large constants suffice by the error recurrence up to first guard
  failure. Compute transitions from each starting mesh point similarly.
  Reject uncertified starts before continuing; one need never solve
  a collision problem on a bad trial.
* Filter weights, counts and phases have the polynomial costs of
  R17a-short §4. Check test 2 with enclosures before dividing or
  evaluating logs, first checking `U`, then the quotient. Use e.g.
  a smaller guard with slack between the true bounds and test 2.
  For the preliminary log the right half-plane margin suffices
  (or use `|Q−1|<9/10` there). Logarithm series on these disks
  converge geometrically. Differentiate the finite sums and use
  truncated series arithmetic for reciprocals and logs through `q`.
  Accept test 3 with absolute enclosure error below a quarter of its
  threshold and upper bound within threshold. These tests require
  only polynomial precision by the same size estimates and fixed
  denominator margins. Freeze each rounded rational carrier before
  differentiating. No decision of equality between transcendental
  values is needed.

There are polynomially many mesh points, prefixes, carriers and
trials. The fixed constants including `m,b₀,c` are existential, as
are the original family budgets. This is one polynomial bound with
no depth-dependent advice; it does not give practical numerical sizes.

**Why at least one trial passes.** Take the near trial of the list.
At every `b≤B` it lies within `o(b^(−p))` of `X*` uniformly for
large `B` (the ratio is bounded by `O(B^p δ+B^(−p))`). Its path
has the required compact slack. For the transition test, in the
original section coordinates `I=O(B^(−2p)+δ)` over all these times.
The linearized angle/action blocks have sizes
`[O(I), O(1); O(I²), O(I)]`, by the quadratic remainder; passive
variables are constant. On a prefix of length `T`, weighting action
variations by `1+T` bounds the matrix by `O(1/(1+T))`, since
`(1+T)|I|` is bounded. Thus all physical transitions are `O(1+T)`
after undoing the weight and bounded charts. This passes with slack
at all sufficiently large scales.

For good carriers §3 gives the denominator and quotient margins
and the derivative bounds of test 3 with slack. It also gives
`F_b(Y,g_b)=λ+O(B^(−2p)+δ)+O_M(b^(−M))`, because the initial
action is of that size and `ν−ω=O(I)`. Taking `M>s` and `b₀`
large makes this error below `w_{b+1}/4` for `b<B`. Starting from
the preliminary estimate, induction keeps every carrier good on
this trial. It therefore passes without knowing which trial it is.

## 6. Why every passing trial returns the true bin

Fix `c` small enough that (5) pays for both `C d(X,Y)≤Δ/16` in
(4) and `C₁′ d(X,Y)≤Δ/16` in (6). The constants predate this
choice. Write `x_k,y_k` for the exact `F` on truth and trial with
their common carrier at `b=b₀+k`. As long as all carriers through
that scale are good, (4) and (6) telescope to

```
|x_k−y_k| ≤ (Δ/16)(2−1/(k+1)) ≤ Δ/8.
```

But for `b<B` this also implies the next carrier is good: add the
update error `w_{b+1}/4`, the comparison `Δ/8`, and (3), using
`Δ≤w_B` eventually. This proves both claims by induction, with no
assumption that the candidate itself is promised. Finally (2), the
comparison and numerical rounding give `|z_out−λ|≤Δ/4`. Nearest-bin
rounding gives `j` exactly, including at either end of the band.

Lean proves the Baire estimate with abstract seminorms, the guarded
induction and nearest-bin implication. The independent contract
composes them from localized increments. Closedness via Malgrange,
the physical ideal and localization, analytic filter estimates,
trial construction and bit costs are paper dependencies. In particular
the lower bound is for observation precision, not for exact-launch
algorithms. [R17a-count](R17a-count.md) reduces the number to 23
and shows that eleven nonadaptive readings cannot always suffice
on short windows without branch or invariant data.
