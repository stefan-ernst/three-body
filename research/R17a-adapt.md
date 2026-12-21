# R17a-adapt · Choosing dates after noisy answers

Version 1 · 21 December 2026 · TB-218 · [Comparison](../PRIOR_WORK.md#tb-218--switching-dates-after-noisy-replies)
· [Lean](../ThreeBody/AdaptiveLabel.lean) · [Contract](../scripts/contracts/AdaptiveLabel.lean)

**Question.** Can we improve the 23-date guarantee of
[R17a-count](R17a-count.md) by choosing later observations from
earlier replies? What lower bound survives arbitrary switching?

**Paper result.** For **each** family of [R17a-short](R17a-short.md),
with its old constants and maximal nets:

* On every prescribed `[0,T₀]`, `T₀>0`, **20 readings** of the same
  scalar suffice to recover the exact label at error `c/H` per reading
  for some fixed `c>0`. Use two fixed dates, choose a third, then
  choose the last seventeen together. Dates are increasing and rational
  and come from a fixed finite menu. Polynomial bit work suffices.
* On a sufficiently short fixed window, **ten readings cannot suffice**,
  even for arbitrary deterministic adaptive dates. For each `c>0`
  and all sufficiently large `B`, two different labels admit a common
  transcript at error `c/H`. This holds even on the regular selections
  for which [R17a-fixed §5](R17a-fixed.md) gives eleven fixed dates.

Thus the adaptive worst-case count is in **11–20**. The nonadaptive
bounds remain 12–23. These overlapping intervals do not prove a strict
advantage for switching. In particular the eleven-date obstruction of
R17a-count chooses a bad location *after* fixing the complete design.

Use `δ=2⁻ᴮ`, `d=2^(⌊B/2⌋−h)`, `H=Ld²`, `Δ=1/H=Θ(δ)`. The label
`0≤j<d²` specifies `λⱼ=λ₀+jΔ` on an old scaled torus, not necessarily
on the rounded orbit. The reader has `B` and noisy point values of
`f=q_x` only. Use fixed-length dyadic replies with a split rounding
budget as before. This addresses one frequency in recurrent prediction,
not general state recovery.

## 1. Which limiting differences must a policy see?

Write `J` for the finite Lie jet of [R17a-fixed §1](R17a-fixed.md),
of order `n≥1`. Work in the twelve ordinary physical relative launch
variables, with the positive inverse lengths understood. Use compact
rational semialgebraic guards on size and separation with slack, as
in [R17a-sharp §5](R17a-sharp.md). We can also bound the sum of
squared components transverse to the sight axis of the four launch
vectors away from zero. Indeed the closure `W` of the old scaled
witnesses has uniformly bounded, separated trajectories on the whole
real line by the common torus bounds and continuous dependence on each
finite interval. A completely axial launch would stay collinear; the
leftmost body's acceleration toward the others is bounded below by
a positive constant as long as order and the diameter bound persist.
This contradicts boundedness. The same guard with slack therefore
works for the rounded starts for large `B`.

At every `X∈W` the real analytic trace is nonconstant. For example,
average against the target line on a sufficiently long **fixed**
interval. The line floor, small absolute tail and finite retained
gaps bound the modulus below uniformly, while a bounded constant has
average against that line tending uniformly to zero since `λ₀>0`.
Pass to a subsequence of converging frequencies. We do not assume
that `W` is definable or that all its points have chosen charts.

Use a compact guard `K` as above and a slightly larger one inside
the ordinary domain. Take a common short analytic time interval,
inside the polynomial approximation radius of R17a-fixed §2. For
`X,Y∈K` take the closure of the graph

```
(X,Y,v),    v = (J(X)−J(Y))/‖J(X)−J(Y)‖∞,   J(X)≠J(Y).
```

As in R17a-count §1, let `g(t)` be the first coordinate of the
two-flight linear companion system started at `v`. On the graph it is
the scalar difference divided by the jet distance. It is continuous
in the triple and analytic in time with initial derivatives `v`.
Thus no member, including a limit at identical jets, vanishes
identically. Call the equal-jet part the **boundary**. On it the
unscaled traces agree, by the same linear equation.

For design first keep only triples whose first endpoint is in `W`.
This is a compact test set `S`. We will get strict margins on `S`
and then transfer to rounded starts. For dimension estimates we use
definable supersets. Throughout, the functions on compact ordinary
boxes at short times are restricted analytic after finite subdivision;
use the o-minimal structure `ℝ_an` ([Loi §1](https://maths.anu.edu.au/files/CMAProc43_Loi1.pdf)).
We use the fiber dimension formula and the strict dimension drop on
the frontier ([Coste Thms 3.18, 3.22](https://arxiv.org/pdf/2611.32426)).
In particular a definable map with discrete fibers preserves dimension,
and a nonzero analytic function of one date has only finitely many
zeros on a compact subinterval of its domain.

## 2. Two common answers remove two base parameters

Take dates `0,h₁` with `h₁>0` small and rational, leaving open time
intervals for later choices. On all of `K` the map

```
A(X) = (f_X(0), f_X(h₁))
```

has rank two: subtract the first entry and divide the difference by
`h₁`, obtaining uniform `C¹` convergence to `(q_x,q′_x)`. This fact
will remove two directions of a limiting difference. We need a
**separate** fact to remove two dimensions of its base.

**Two-date lemma.** Let `f` be bounded, real analytic and nonconstant
on the whole real line. The map

```
(t,s) ↦ (s² f(t), s² f(t+h₁/s³)),       s>0,
```

has isolated fibers. This is the measurement after a common time
shift and Newtonian similarity `D_s(q,v)=(s²q,v/s)`.

For a prescribed pair `(a,b)` with `a=0`, zeros of `f` isolate `t`.
For fixed such `t` the second equation cannot hold on an interval
of scales: by analyticity it would hold for all `s>0`, forcing
`b=0` as `s→0`, then `f` identically zero. For `a≠0` eliminate `s`.
An accumulation would give an identity on an entire sign interval
`f/a>0`:

```
f(U(t)) = (b/a) f(t),      U(t)=t+h₁(f(t)/a)^(3/2).
```

At a finite endpoint with zero of order `k≥1`, the displacement
is `O(distance^(3k/2))`, hence the quotient tends to one. But
`f` is strictly monotone on a one-sided neighborhood and both
arguments are on the same side there. If the interval is the line,
`U` is onto by bounded displacement, so taking absolute suprema and
using the sign gives `b/a=1`. Now `U` is injective: equal images
give equal `f` and equal displacements. It is increasing, and all
its positive and negative iterates have the form
`t+m h₁(f(t)/a)^(3/2)`. Order preservation for every integer `m`
forces constant displacement, again impossible. This proves the lemma
even where the infinitesimal time/scale determinant vanishes.

## 3. The conditioned boundary has dimension at most seventeen

We give the details since conditioning only the exact, distinct pairs
misses the principal stability issue. Work first with the graph on
the **open** ordinary domain. Its dimension is at most 24, so its
boundary has dimension at most 23. Allowing nonzero arbitrary length
of `v` gives a cone of dimension at most 24, still writing `g` for
the linear response. Locally near `K²` use these two operations:

1. **Common shift and similarity.** Apply `D_s Φ^t` to both endpoints.
   Transform `v` to the initial jet of `s² g(t+·/s³)`. This is an
   invertible local operation: a shift transports the vector by the
   fundamental matrix and similarity multiplies entry `i` by
   `s^(2−3i)`. It preserves the cone, by applying it to approaching
   unequal-jet pairs and passing to the limit. The response transforms
   by this same rule on a smaller time interval by continuity.
2. **Translation in the jet variable.** At fixed endpoints add
   `DJ(X)u` to `v`, excluding zero. The response becomes
   `g+Df_X(·)u`. Indeed write `v` as a limit of jet differences
   divided by positive `r_k→0` and perturb the first approaching
   endpoint by `r_k u`. Take the same limit for the scalar outputs.

Fix any common answer `p` to the first two dates. Keep only bases
with `A(X)=p` at which `(t,s)=(0,1)` is isolated in its fiber
under operation 1. This is a **definable local condition**, using
one short time and scale box and a quantified smaller neighborhood.
It includes `X∈W` by §2. On the cone this restriction leaves dimension
at most **22**. Indeed apply operation 1 with two free parameters
near the identity to this restricted set. The map into the original
cone has discrete fibers: given the image and parameters the preimage
is unique by inversion, and another nearby parameter pair would
give a nearby group element taking the preimage base back to the
same readings. Isolation rules this out. Here shifts and similarities
form a local group by `Φ^t D_s = D_s Φ^(t/s³)`; work within the
larger ordinary boxes. Thus the dimension with two parameters added
is at most 24. No regular-value assumption on `p` is used.

Now impose `g(0)=g(h₁)=0`. Operation 2 with a right inverse of
`DA(X)` adds two arbitrary entries to this zero pair, without changing
the base. This is injective on the product of the restricted set with
the two parameters: read the parameters from the new pair and subtract.
Use the same position and velocity columns as in §2. The dimension is
at most **20**. Restoring `‖v‖∞=1` removes one by radial scaling.
Finally quotient the two independent axial rotations, removing two
more. More explicitly, on finitely many patches put a nonzero
transverse vector of each start along a fixed positive transverse
axis. The two free circle angles recover the patches, with `v,g`
unchanged by invariance on approaching pairs. The guards may be
taken axially invariant. We obtain **17** as claimed.

For unequal jets with both answers `p`, each endpoint instead has
dimension at most `12−2−1=9` after the axial slice. We need one more
observation before selecting the last block.

## 4. The third reading and the final seventeen

For each `p` choose a third date `u` in a later open interval satisfying
both conditions below.

* The boundary set of §3 with `g(u)=0` has dimension at most 16.
  The incidence with `u` has finite fibers over the set of triples
  because `g` is nonzero analytic. Thus almost every `u` works by
  fiber dimension.
* Among the single starts with `A=p` the **jet image** at every
  further reading `f(u)=q` has dimension at most eight. Indeed
  the jet image before that reading has dimension at most nine.
  The evaluation at `u` is a well-defined definable function of
  the jet there, since equal jets give equal traces. On each
  nine-dimensional cell take a countable base of relative open sets
  and two distinct jets in each. Each pair has equal values only at
  finitely many dates. Outside this countable union no level contains
  a relative open subset of such a cell; a definable subset of full
  dimension would do so. Lower-dimensional cells already qualify.

For every `q` the surviving distinct-jet pairs are now parametrized
by at most sixteen dimensions: use the two **jets**, since the
normalized trace on distinct pairs depends only on them. On the
boundary use the sixteen-dimensional bound just obtained, even
ignoring `q`. Therefore almost every tuple of seventeen later dates
detects all survivors, by the same finite-zero incidence argument.
Take them in disjoint ordered open intervals. Equivalently, on `S`
we have the exact order of choices

```
∀ p  ∃ u  ∀ q  ∃ dates D  ∀ (X,Y,v)∈S :
    A(X)=p and f_X(u)=q  ⇒  max_{t∈{0,h₁,u}∪D} |g(t)| > 0.       (1)
```

If an earlier normalized difference is nonzero it already detects the
pair. Otherwise both endpoints have the same earlier readings, justifying
the use of both single-start fibers above.

## 5. Why noisy switching works in polynomial time

Take closed bounded reply boxes with spare margin. Replace the
conclusion of (1) by strict positivity of the maximum of the displayed
gap and the two answer discrepancies `‖p−A(X)‖∞, |q−f_X(u)|`.
This test is continuous in all arguments. Universal quantification
over a compact set preserves openness by closed projection of the
complement; existential quantification over choices takes a union of
open sets. Apply these operations from the inside out, also allowing
the threshold to vary. Some common threshold `a>0` works instead
of zero. In particular the first decision still precedes `q`.

The choices can be made finite and rational. For fixed `p,u` that
work with strict slack, cover the compact `q` box by open sets on
each of which a particular last block works. Use rational blocks
by joint openness and take a finite subcover with smaller closed
rational boxes whose interiors still cover. The same choices work
on a neighborhood of `(p,u)` by compactness. Take a rational `u`
there, and similarly cover the `p` box by finitely many closed
rational boxes with interiors covering. On overlaps choose the first
matching box. This gives a fixed table, with no tests of exact real
equality or depth-dependent advice.

For all large `B` the same table works with threshold `a/2` on the
actual rounded starts against **all** trial starts in `K`. Otherwise
pass to a subsequence in fixed closed decision boxes with converging
replies and normalized triples. The first endpoint converges into
`W` since the rounding distance is at most `33δ`. The limit is in
`S` and contradicts strict slack. In particular, for noise `e=cΔ`
below `a/2`, the two answer discrepancies at truth cannot supply the
margin. Every trial fitting the readings to `3e` therefore has

```
‖J(X)−J(Y)‖∞ ≤ 8e/a.
```

This is automatic at equal jets. Use the **realized** dates in the
polynomial fits of R17a-sharp §5, without asking how a noiseless
trial would itself have branched. Truth is feasible, every feasible
trial has the stated discrepancy bound, and the box near truth still
supplies a passing trial. Shrink `c` to pay for that bound and trial
rounding. The same comparison of changes of frequency estimates then
gives the true bin in polynomial bit work. The table constants, like
the family budgets, are existential.

## 6. Ten adaptive readings still fail

We prove this on **each** original maximal-net family, without adding
witnesses. The point is to find many rows of a single label that are
separated for *every* possible ten-date design in divided-difference
coordinates. This is stronger than choosing separate points after
each design.

**A transverse time coordinate.** Use a positive-outer-measure subset
of the original witnesses for counting only. Discard the null set
where the first eleven Taylor readings lack rank eleven
([R17a-fixed §5](R17a-fixed.md#5-eleven-readings-on-one-chart)).
Use small local coordinates

```
X = R_α D_s Φ^t Z(v),          v∈ℝ⁹,
```

where `R_α` rotates about the observation axis. Flow is transverse
to rotation and scale by the nonzero side-ratio derivative; rotation
and scale are independent. Take a transverse section and use the
inverse function theorem, then a countable cover by smaller bounded
boxes. The projection `E` to `(v,t)` has positive ten-dimensional
outer measure, since otherwise its product with the two remaining
bounded intervals would be null.

At frequency `λ₀` the scale in these coordinates becomes a positive
Lipschitz function `a(v)` of `v` alone, on the retained projection.
Apply [R17a-count §4](R17a-count.md#4-one-family-with-enough-variations-at-fixed-frequency)
after undoing the axial rotation and the short phase shift: the latter
changes no frequency or coefficient modulus. More explicitly subdivide
by small normalized scale intervals, retaining positive outer measure.
Move both launches to section time zero at their normalized scales
and change the second scale to the first. The starts are `O(|v−v′|)`
apart and the target frequencies are `λ₀` and `λ₀(a′/a)³`. Tracking
for `κ/|v−v′|` with small `κ` and averaging against the first line,
as in that proof, forces `|a−a′|≤C|v−v′|`. At identical `v` take
arbitrarily long averages. Use uniform chart bounds also at the
shifted phases. Keep `E` for the resulting positive projection.

Ignoring axial rotation, the ideal starts for frequency `λ` are

```
Y(v,t,λ) = D_b Φ^t Z(v),       b=a(v)(λ₀/λ)^(1/3).              (2)
```

Every such point from `E` at `λⱼ` is represented up to rotation and
`O(δ)` by an actual row of that label, by maximality and both rounding
steps. This uses the original net even if its chosen centers came from
outside the counting subset.

**Ten independent variations.** Extend `a` Lipschitz. Fix an interior
`λ*`. At almost every `v` it is differentiable. At any such `v` in
the projection, the ten variations of the signal with respect to
`(v,t)` at `λ*` are independent as analytic germs. Indeed at a
retained time the first eleven readings have rank eleven with only
the axial kernel, still true under similarity. The ten variations
are independent modulo that kernel, being a graph over section and
time in the local coordinate system. To see this also after scaling,
`D_b` transports those coordinates with a nonsingular scale change.

We need the **first ten** Taylor rows. Put
`F(v,z)=f_{D_b Z(v)}(z)` at `λ*`. The observed expression is
`F(v,z+b³t)`. Its variations are the time translates of the nine
`F_v` and `F_z`, up to adding multiples of `F_z` to the first nine
and multiplying the last by `b³`. Thus this same list of ten analytic
functions is independent, and its Wronskian is not identically zero
by [Bostan–Dumas](https://arxiv.org/abs/1301.6598). Consequently the
first ten rows are invertible except at isolated `t` for each such
`v`. This exclusion is null even if `E` is not measurable: the
determinant defined using the Lipschitz extension and its measurable
derivative is measurable. Remove the measurable set of fibers where
it vanishes identically (test rational times); none meet the retained
differentiability points. On the remaining fibers use Fubini. Work
on small boxes of common analytic time existence throughout.

**Uniform separation.** On a subset `E′⊂E` of positive outer measure
there is a single `κ₀>0` such that, for `λ` in a fixed interval
about `λ*` and **all** ten dates in a sufficiently short `[0,T₀]`,
the vector of successive Newton divided differences of the ideal
trace on (2) separates any two parameters in `E′` by at least
`κ₀` times their distance. Here is the uniformity argument. At
`λ*` with all dates zero the vector is the Taylor list. Subdivide
the differentiability points by a lower singular value bound `1/m`
and a radius `1/n` on which the linearization error from that point
is at most `1/(2m)` times distance. Keep one positive-outer-measure
piece of diameter less than `1/n`. The Taylor list has the required
lower bound there. The change in the list for nearby frequencies and
small dates tends to zero in Lipschitz norm: before substituting
`a(v)` it tends to zero in `C¹` on smaller compact boxes by the
divided-difference contour formula of R17a-count §2. Composition
with the fixed Lipschitz graph suffices. Repeated dates are allowed.

Choose `≳δ⁻¹` labels in this frequency interval. For each take
`≳δ⁻¹⁰` parameters in `E′` separated by `Mδ` for a large fixed `M`,
using maximal packing and outer volume. Their actual rows differ
from the ideal divided differences by at most `Rδ` uniformly over
all designs, by the same contour bound and rotation invariance.
Thus within a label the selected rows are separated by more than
`2εδ` for every common schedule, by fixing `M` large enough for
any desired fixed `ε>0`.

**Online word count.** Run any deterministic policy on each selected
row. At step `k=1,…,10`, after the policy chooses `t_k`, form the
true divided difference on `t₁,…,t_k`, quantize it within `εδ`,
and append this symbol to a word. Divided differences are uniformly
bounded, so the alphabet has size `O(δ⁻¹)`. Answer with the Newton
polynomial at `t_k` using the quantized coefficients so far. Its
error is bounded by `εδ Σ_{i=0}^9 max(1,T₀)^i`, since only products
of differences of dates multiply the errors. Take `ε` small compared
with `cΔ/δ`, leaving room for deterministic dyadic rounding. This is
an adversarial reply construction; it gives no derivatives to the
policy. Repeated nodes also give correct point values.

Identical words force identical dates and replies by induction,
without continuity of the decision rule. Within a label they are
impossible by the uniform separation on that common schedule. There
are `O(δ⁻¹⁰)` words for `≳δ⁻¹¹` selected label-row pairs. Hence
two different labels admit a common transcript. Shorter policies
can be padded. This proves the lower bound.

Lean checks the invariant-displacement argument for an increasing
onto shift, the order of decisions and uniform positive slack under
compact quantification, its use with noisy replies and the final
word-count contradiction with schedule-dependent measurements. The
physical and definable dimension arguments, selection of the finite
rational menu, Wronskian and volume arguments, online realization and
polynomial decoder cost remain on paper. **Open:** do eleven adaptive
dates suffice on every family, or is there a switching obstruction
at the critical count?
