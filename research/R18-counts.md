# R18 v5 · Letting the minimum return count grow

[Law and event](R18-survivors.md) · [Joins](R18-chain.md) · [Flight bound](R18-strip.md) · [Comparison](../PRIOR_WORK.md#tb-83--a-growing-number-of-returns-under-the-same-law) · [Lean](../ThreeBody/ReturnTrace.lean)

**TB-83, 18 December 2026. Paper results.** Keep exactly the masses,
diameters and uniform spatial scattering law of v4. Let `N` be the
supremum of the lengths of lists of alternating `D>4, D≤3` pairs on
the ordinary future, starting inside. `A_k(T)` requires such a list
of length `k` with its last inside date at least `T`. The list need
not be maximal. `G_k(T)` means the procedure certifies these witnesses
and a last-exit bracket

```
T ≤ L ≤ τ₃ < U ≤ 2L
```

with ordinary continuation, permanent escape and a separated bounded
binary. No information about the list goes to the procedure. In
particular `A_k(T)` includes all histories, even ones with no escape.
These events are measurable: on each compact ordinary time interval
use closed time simplices with rational positive lower bounds on
the time gaps and the strict outside margins, then a countable union.

### What holds without a statistical assumption

For some fixed positive `c,C`, all sufficiently large integers `T`
and **all** integers `k ≥ 1`,

```
 c exp(−Ck) T^(−2/3) ≤ P(G_k(T)) ≤ P(A_k(T)) ≤ C T^(−2/3).        (1)
 E[N] < ∞,                  P(N ≥ k) = o(1/k).                  (2)
```

The algorithm in (1) has polynomial bit cost in `k + log T` per
launch, hence polynomial in `log T` for any polylogarithmic minimum.
Its counted successes even have all `k` inside readings **after** `T`.
They occur by `O(T)` for `k ≤ b log T` with some `b>0`; for larger
counts we allow a later visit (§3). The event imposes no upper date.
The conditional guarantee is at least `c' exp(−Ck)`: for example,
at `k=floor(log log T)` it is inverse polynomial in `log T`. For
`k=o(log T)` both probabilities in (1) are `T^(−2/3+o(1))`. Equal
logarithmic exponents do **not** imply a positive limiting ratio.
Equation (2) contrasts with the infinite mean of the last-visit time
on qualifying escapes, by v4. It implies `P(A_k(T))=o(T^(−2/3))`
when `k ≥ const · T^(2/3)`, but is too weak at logarithmic counts.

There is a simple logical obstruction to going further with only
these estimates. In an abstract population take independent lifetime
and count with tails `T^(−2/3)` and `1/k²`, respectively (`T,k≥1`).
On count `n` mark a proportion `2^(−n)` as predictable. The marked
tail above `k` is at least `2^(−k)(k⁻²−(k+1)⁻²)`, yet its conditional
fraction is at most `2^(−k)`. All the bounds (1)–(2) and the positive
fixed-count ratios hold. Marking everyone instead also satisfies the
bounds. This is a counterexample to the **inference**, not a model
or counterexample for gravity.

### What would suffice for a uniform fraction

We isolate [R18-P, the parabolic section question](#4-r18-p--a-null-set-on-an-incoming-section).
If almost every incoming parabolic state in the indicated section
charts reaches an ordinary strict escape guard, a single enlarged
polynomial-budget search has

```
 P(A_k(T) \ G_k(T)) = o(T^(−2/3))   for each fixed k.             (3)
```

In fact the exceptional set can be taken common to all counts. Hence
for **some nondecreasing `k₀(T) → ∞`**, the conditional success
fraction tends to **one**, uniformly for `1 ≤ k ≤ k₀(T)`. The
existential schedule is not an input to the search. This implication
gives neither a specified growth rate nor a proof of the section
hypothesis. Even if the hypothesis fails, some other way of proving
a positive fraction might work.

## 1. Counting the crossings in a bounded annulus

Use internal coordinates, the launch region `B`, exclusion time `Δ`
and energy shell of [v4 §1](R18-survivors.md). For any nonnegative
measurable weight `f` on relative phase space,

```
 ∫_B ∫_[0,lifetime) f(Φ_t x) dt dx ≤ Δ ∫ f(z) dz.               (4)
```

Indeed at fixed offset `a∈[0,Δ)`, use the ordinary domains in `B`
of the maps at `a+iΔ`, `i≥0`. They may differ. Their images are
pairwise disjoint by the backward exclusion, and each map preserves
volume. Sum with zero after stopping, then integrate the offset by
Tonelli. [ReturnTrace.occupation](../ThreeBody/ReturnTrace.lean)
checks the countable sum step.

Take `f` equal to the sum of relative pair speed norms on the energy
shell and `3≤D≤4`, zero elsewhere. Each completed return costs at
least one in this integral: between an outside and an inside reading
take the first hit of 3 and the last preceding hit of 4. The max
of the three distances changes by at most the integrated weight.
These intervals are disjoint. At fixed positions with positive
potential `V`, the shell volume is `O(1+V²)` as in v4 and the speed
factor is `O(1+√V)`. The resulting singularities are bounded by a
constant times `1+∑ r_ij^(−5/2)`, locally integrable in three space
dimensions. This proves finite mean, even without a minimum gap.
Summability of the decreasing tail gives (2) by summing from
`⌈k/2⌉` to `k`. In particular the unconditional probability of
infinitely many such returns is zero. Dividing this mean bound by
the rare-event mass in (1) loses a factor of order at least `T^(2/3)`.

## 2. A uniform cost for adding a return

**Terminal target.** In [v4 §6](R18-survivors.md) take the same
large join integer at every site, fixed independently of `k`. Keep
the fixed first row `L(c₀)=0` and last row `R(c_last)=r₀>0` there.
The contraction constant does not deteriorate with length: in
[v3 §4](R18-chain.md) every row uses at most two neighbors and the
site inverses are fixed. Choose the small site boxes, terminal offset,
then the join once. For `k=1` use the original strict arc. For every
`k>1` this yields a point on the incoming axial parabolic graph at
the **original** section `S₀` with a central reading, `k−1` more
excursions and a guard. This is a volume witness, not a restriction
on the law.

All joins are in one compact family of ordinary arcs of bounded
time: fixed alphabet, central speeds separated from zero, and
elliptic base in the original compact range. The terminal offset
has a uniform positive speed floor at sufficiently large height by
the work estimate in v4 §6. The terminal states range over a compact
piece of that offset curve, so a finite list of guard times with
strict slack suffices. Choose alternating readings well inside the
thresholds. The duration from `S₀` to the guard is `≤C₀ k`; gaps,
time spacings and reading margins have positive floors independent
of `k`. Gronwall on a fixed enlargement up to first exit now gives
a **spatial** radius

```
 r_k = r₀' exp(−a k)
```

around the reference at `S₀` preserving every reading with slack.
Use the same conclusion for all rotations about the axis. The graph
is Lipschitz there, so an incoming phase arc of length `≳ r_k` is
available, with a further perturbation allowance `≳ r_k`. The
outgoing arc for membership in `B` stays fixed.

**Moving the comparison section.** The compactness argument of v4
§4 alone would give no rate. Use a dyadic comparison height `S`
comparable to `D₀ exp(d k)` with `d,D₀` large enough that
`C/√S` is a sufficiently small multiple of `r_k`. At the apex take
`K∈[H,2H]`, `H=A₀ T^(2/3)` as in v4. Let the apex mean anomaly
vary around the circle and use a fixed periapsis interval. Use
half-width `δ` about the axial reference in the eight other entries
(axis length, eccentricity, two tilts, two direction and two outer
angular momentum coordinates). We will choose
`δ=δ₀ exp(−d' k)` and require `K≥D₁ exp(d'' k)`.

Here are the errors on each side of the turn, in order of use.

1. By v4 (1)–(2), the actual mean anomalies at `S` differ from
   `θ_* ∓ ω_* P(K,|J_*|,S)` by `O(S^(−1/2))`, uniformly. **Keep**
   `ω_*` and `J_*` at their actual values in this formula.
   Transport the two `S₀` arcs along the axial parabolic graphs to
   `S`. Their lengths are bounded below by constant multiples of the
   original lengths by the determinant argument of v4 §4. Target
   their inner halves in the two ideal phases, so the actual phases
   remain inside.
2. At `S` compare with an axial state of the **same actual phase
   and energy coordinate** `w=|ẏ|²/2−m/S`, with v3's exact total
   energy and spin, choosing the in-plane orientation to match.
   The state discrepancy in Cartesian section data is bounded by
   `C S^p (δ+1/K)` for some fixed `p`. Indeed v2 §3 gives transverse
   errors `O(δ)` all the way from the apex, since the transverse
   field vanishes on the axis and the integrated coefficient is
   bounded. At the apex internal energy differs by `O(δ+1/K)`
   and spin by `O(δ)` from the reference integrals. At `S` subtract
   outer spin to recover the inner spin. At fixed phase and `w`
   the remaining inner action follows from the total energy with
   derivative bounded away from zero (v3 §1); the eccentricity stays
   away from zero. Converting direction and radial speed to Cartesian
   data costs at most a power of `S`. In particular there is no
   phase comparison over time `K^(3/2)` in this step.
3. The axial state's `w` differs from the axial parabolic value at
   that phase by `O(S⁻³+1/K)` by the integrated work from the apex
   and the graph estimate. Pull this **axial** error back to `S₀`
   first. The inverse section derivative in `(θ,w)` is `O(S^(5/2))`:
   use the forward bound of v3 §2 and the determinant bounded away
   from zero. The estimate holds along the interpolation in `w`:
   continue the inverse branch until first exit from the corridor.
   The same derivative bound to every intermediate height follows
   by starting the forward estimate there. More precisely, the
   bottom row of the inverse of `[a b; c d]` is `(-c,a)/det`,
   and its top row is bounded by `C S^(5/2)`. To check the energy corridor
   without losing another factor `S`, at intermediate radius `s`
   the forward column from unit **phase** variation has
   `|Δw|≤C/s³`, `|Δθ|≤C(1+S^(5/2)/s³)`. Indeed integrate v3's
   `g_θ,g_w` to bound the phase variation at `t` by
   `C(1+t^(5/2) sup|Δw|)`, then integrate `Df=O(t⁻⁴)` and absorb
   `C/√s`. Thus `s` times the inverse energy displacement is at most
   `C(S+S^(5/2)/S₀²)(S⁻³+1/K)=o(1)` for `K≥S³`; the parabolic
   graph has slack. This closes continuation, including the compact
   action range. At `S₀` the error is `O(1/√S)`.
4. For the spatial discrepancy in step 2 use the polynomial tube
   bound of [v2 §6](R18-strip.md) **only from `S` to `S₀`** on this
   corridor, reversing time as needed. Its loss and reciprocal
   admissible radius are bounded by fixed powers of `S`. Thus after
   increasing `p`, it suffices that `C S^p(δ+1/K) ≪ r_k`.
   Choose `d'`, then `d''` large and the prefactors with slack.
   All requirements now hold for `k≤b log T` by taking `b>0`
   sufficiently small. The finite past extension then puts the
   launch in the same `B` as before.

**Volume.** The moving cut preserves `∂_K P≍√H` for `K≥S³`.
In the substitution `s=p+z²` of v4 §3, `p` here denoting Kepler
pericenter, the subtracted integral to `S` has derivative in `1/K`
bounded by `C(1+S^(5/2))`: the factor
`√(A/(K−s))` and its derivative are `O(1)` and `O(1+s)`, and
`p` and its derivative are bounded. Multiply by `K⁻²`. The main
half-period derivative is comparable to `√K`.

Fit intervals of length `≳r_k` in both `θ_*` and `ω_* P` modulo
`2π` as in v4 §5. Every complete winding contributes height at least
`c r_k/√H`, and there are `≳H^(3/2)` windings. The retained area
in `(K,θ_*)` is `≳H r_k²`. The other widths cost `δ⁸`, apex flux
density is `≳H⁻²`, and the admissible launch time interval has
fixed positive length. The first high maximum is unique from each
such launch. Hence the mass is at least `c δ⁸ r_k²/H`, proving
the asserted exponential form. No independence of successive joins
is involved.

## 3. Search and bit costs for (1)

Use the v4 procedure through the first large flight from `S₀` and
back. Do not compute `S`, `K`, the joins or their phases. From
the incoming band use a compact extension of length `C₀ k+O(1)`
with a fixed small mesh for the readings, including the earlier
outside witness on the high flight. Keep a chronological list of
strict interval readings. Greedily match the earliest possible next
witness, reserving the `≥T` requirement for the last inside reading.
Earlier choices leave at least as much room as any later choices.
Try all orderings for the guard. Return inconclusive on exhausted
budget, failed tubes or insufficient margins. Check the whole prefix,
the guard and the rational clock inequalities as in v4 §7. On the
counted family the last inside reading is at least `2T−O(1)` and
the guard follows within `O(k+1)` time.

The long flight takes `O(log T)` blocks, with polynomial-in-`T`
error amplification. The additional compact steps cost `O(k)` and
amplify by at most `exp(O(k))`. Target precision `O(log T+k)` bits
per coordinate therefore suffices, with the polynomial internal
costs of v2 §6 for construction and independent rechecking.

**Removing the restriction `k≤b log T`.** Choose a fixed integer
`q` with `b q log 2>1`. Also run the same search with internal
date `T'=max(T,2^(qk))`. A certificate for that later date still
works for `T`. Since `T'≤T 2^(qk)`, the mass lower bound at `T'`
loses at most another `exp(−(2q log 2)k/3)` relative to (1).
Absorb this into `C`. Writing `T'` takes `O(k+log T)` bits.
This charges the numerical value of `k`, not just its bit length,
and the constructed visits can now be as late as `O(T')`. At fixed
large `T` this also gives `P(N≥k)≥c_T exp(−Ck)`.

The same proof gives (1) for the fraction of accepted dyadic cells among
all cells, and the ratio bound among **robust** `A_k(T)` cells
of v4 §7. Exact rational centers, uniform indexing and the rational
inverse Jacobi map cost polynomial work in the bit length, with
`O(log T+k)` expected random bits. There is no effective upper count
here for pointwise survivors on that mesh. Rejection from independent
unconditional draws takes between `c T^(2/3)` and
`C exp(Ck) T^(2/3)` draws in expectation.

## 4. R18-P · A null set on an incoming section

**Question.** For the fixed masses, consider each Jacobi ordering,
at large fixed outer radius `s=R` on the **inward** crossing. Use
the ten coordinates `ξ=(x,ẋ,d,J)` (six inner, two direction and two
tangent angular momentum), and `w=|ẏ|²/2−m/R`, `m` total mass.
Work on compact elliptic charts of negative inner energy separated
from zero, nonzero inner spin, `0<e<1`, and bounded `J`. Take `R`
sufficiently large for the chart. Set `w=W_R(ξ)` so the backward
orbit is parabolic at infinity. With respect to
`dξ=dx dẋ dΩ(d) d²J`, is it true that **almost every** such
state has an ordinary future up to a strict six-sign guard with
outer radius `>3`, in some ordering? It suffices to resolve this
on a countable exhaustion of the ranges below, with time reversal
included. A positive-measure failure in any such chart disproves
the corresponding null claim.

This asks about ten-dimensional measure on an eleven-dimensional
crossing section. The [ambient collision-null theorem](https://arxiv.org/pdf/1802.08564)
does not settle this slice. Nor does the [Hausdorff dimension of
oscillatory sets in restricted systems](https://arxiv.org/html/2610.25750).
The issue for prediction is a long wait or failure on **either**
side of a large turn, including a long history before that turn.
The rest of the note proves the reduction to this question.

### 4.1. Reduction to one macroscopic turn

Write `h=T^(2/3)` and fix `0<λ<1<M`. Outside mass at most

```
 C (√λ + 1/M)/h + O(1/T),                                      (5)
```

every launch with an ordinary inside visit at or after `T` has a completed
excursion before such a visit with maximum `λh≤K≤Mh`. Indeed for
prefixes to a late visit with no apex above `λh`, the sampled region
of v4 §1 costs `O(1+√(λh))` volume. Divide by the number of samples.
For a completed higher excursion use the apex flux: any set of
section states met by the launches has launch mass at most a fixed
constant times its flux, counting even repeated hits for this upper
bound. To see this, flow each section point backward over the times
at which it could have been launched in `B`. These times have diameter
at most `Δ` by backward exclusion. The section-time Jacobian is the
absolute flux by Liouville; the area formula on countably many
ordinary charts bounds the volume of the image. This works on
either radial crossing too. At the apex the flux is bounded by
`C K⁻² dK dξ`, and the inner phase volume is uniformly finite by
v4 §1. Integration above `Mh` costs `O(1/(Mh))`. The argument
does not select the longest flight measurably or assume it is unique.

In the remaining band the inner energy at the apex lies in a compact
negative interval, by total energy and bounded `J`. Restrict to
compact elliptic charts as in §4 at a further cost `≤η/h`, for
any fixed `η>0`: the ambient inner volume is finite, radial and
circular states are null by the Kepler velocity equations, and
`λ` is already fixed. On these charts both half-flights down to
a sufficiently large **fixed** `R` stay in enlarged charts, by the
shell and work estimates of v4 §3. They hold for every ordering:
the two offsets about a pair's center have zero mass-weighted sum,
so the outer monopole error is `O(s⁻⁴)` by Taylor expansion, and
the inner tidal force is `O(s⁻³)`. The time between the crossings
is uniformly

```
 c_m K^(3/2) + O_R(√K+1),       c_m = 2π/(2^(3/2) √m),          (6)
```

by the common Kepler clock, using `A=K/2+O(1)`. Thus an apex band
`|c_m K^(3/2)/T−1|≤η` costs `O(η/h)` for small `η`, by the same
flux estimate. Exclude it to avoid a date exactly at the deadline.

### 4.2. Marginal energy strips

In each sign chart both crossings belong to

```
 |w−W_R(ξ)| ≤ C_R/(λh),          absolute flux = dξ dw.           (7)
```

The outgoing version uses reversed time. For detail, run the radial
equations of [v2 §2](R18-strip.md) to `B'=√K`. The bounds there
use only elliptic compactness, bounded `J`, and the derivative orders
`O(s⁻³),O(s⁻⁴)` just checked, with `m` and the corridor width
adjusted by fixed factors. The `w` slope is between `.9` and `1.1`
after increasing `R`. The dyadic zero graphs have bounded first
derivatives in `ξ` and converge uniformly, so `W_R` is locally
Lipschitz. On the actual arc `|w(s)|≤C/K+C/s³` by work from the
apex. At `B'` this is `O(1/K)`, whereas the graph has `O(B'⁻³)`.
The monotone brackets of v2 §2 therefore give (7). The flux formula
is the exact cancellation `R² |u| du d²J/R²=dw d²J` of v2 §5.
No joint density of the two crossings is required.

Under R18-P almost every graph point has an ordinary finite extension
to strict escape on its core side. We can also discard graph points
whose core-side extension has a local extremum of `D` at 3 or 4.
Here is why this last exclusion is null, including nonsmooth maxima
of pair distances. Newton similarity scales positions by `a`, speeds
by `a^(−1/2)` and time by `a^(3/2)`. For `a` near 1, after scaling,
re-cross `R` by a small time shift. This defines locally bi-Lipschitz
maps of the parabolic graph in `ξ`, with inverse scale `1/a`, by
transversality, graph uniqueness and local Lipschitz regularity.
Use nested chart interiors and a slightly enlarged ordinary time
interval around the section. On each orbit the set of local extremum
**values** is countable: each is a maximum or minimum on some
rational closed subinterval. Only countably many scales can put
one at 3 or 4. Fubini in `ξ,a` and the inverse maps show the
exceptional set is null on each smaller chart (use a common image
neighborhood for all sufficiently small changes of scale). These
events are measurable by the same rational subinterval description.

### 4.3. From the two traces to a search

For each sign exhaust the good graph points by finite unions of
open neighborhoods supporting ordinary compact extensions to a
strict guard. On the backward side a guard bounds the possible time
to launch: beyond it `D>3`. On the forward side it bounds the time
to every later inside witness. Thus on any fixed finite subcover
the two pieces outside the high flight have bounded lengths,
uniform positive gaps and bounded speeds, up to launch and up to
the forward guard. The long middle piece stays outside 4.

We detail the robustness needed here. At a good graph point take
a finite ordinary segment through a guard, extended slightly. On
the backward piece allow **any** launch in the compact `B` on
that segment. For nearby arcs, ordered threshold readings persist
as strict readings with uniform slack whenever the requested list
exists. Otherwise take converging arcs and launch times with
vanishing best slack. The number of alternating readings on the
bounded pieces is bounded by their speed and time bounds; successive
opposite thresholds have separated times. Replace any outside reading
in the high piece by one at a section, using the fact that no inside
reading occurs there. Pass to a subsequence with fixed list lengths
on both pieces and convergent witness times. A limiting equality at
3 or 4 can be moved arbitrarily little to the strict side since
the value is not a local extremum. At launch there is strict inside
slack, at the sections strict outside slack, and the forward guard
can be taken with `D>3` and ordinary room beyond. Hence the limiting
list admits strict readings in order, still valid nearby, a
contradiction. This argument is local on each piece; take smaller
neighborhoods and then finite unions. For a visit after `T` following
the selected turn, (6) and the excluded date band force the inward
crossing to be later than `T` by order `T` once both compact pieces
are fixed. All inside readings on the return piece qualify. If a
given list ends earlier, its last inside reading can be replaced by
the later visit following the selected turn. The
bracket test also has slack since only bounded time remains to guard.

Over any such finite cover the procedure can find the dates without
knowing a turn in advance. Try bounded compact integrations from
launch to outward crossings, every ordering and both the compact
and high-flight continuation at candidates; take `R` integral.
For the required crossing there is an ordinary segment of bounded
duration, transverse with a speed floor, so a fixed sufficiently
fine mesh, local bracketing and interval refinement suffice. Use
the v2 power algorithm on the single high flight, then a bounded
mesh search for the return readings and guard. The high-flight
argument applies to these enlarged elliptic compacts by exactly
the cancellation and one-period identity in v2 §§2,6. No other
long arc is needed on the fixed cover. Count all trials.

One algorithm suffices as the covers increase: enumerate finite
budgets for compact time, mesh, tube bounds, section, error constants
and block parameters. Test enclosures, transversality and analytic
tail bounds rather than trusting the parameters. For each fixed
choice on a successful compact cover the number of short steps is
bounded and the power computation costs `C (1+log T)^p` with `p`
independent of the cover: the dimension, Taylor recurrences, table
composition and guard-bit exponents of v2 are fixed. Compact
constants can use rational overbounds and short Picard disks;
inequalities on a compact tube with slack need only finitely many
subdivisions. Dovetail the first `⌈log₂ T⌉` trials with a per-trial
bit cap `(1+⌈log₂ T⌉)^(p+2)`, increasing the fixed exponent for
bookkeeping. Use `⌈log₂ T⌉²` input bits per coordinate so every
fixed multiple of `log T` eventually fits, and retain the §3
procedure as a separate trial. Caps include construction, failures
and verification. The trace covers are proof devices, not advice
or inputs to the program.

For a fixed number of neighborhoods let `E_j` be their uncovered
base set on a compact chart. Choose increasing finite unions so
`E_j` decrease to a null set under R18-P. The whole strip over
each chosen smaller neighborhood works for sufficiently large `T`
by (7) and the reserved tube margins. By (7) and the section-time
bound of §4.1 the missed launch mass from this chart is at most

```
 (C_R'/λh) vol(E_j)
```

when `T` is sufficiently large for the chosen budgets. Sum over
both signs and the finite charts. [ReturnTrace.strip](../ThreeBody/ReturnTrace.lean)
checks the normalized thin-strip estimate with decreasing residuals.
First send `T` to infinity and `j` to infinity at fixed cuts; then
make `η`, `√λ` and `1/M` arbitrarily small in (5). This proves (3).
The exceptional mass estimate concerns whole-cell certification,
so also bounds the missed mass of robust survivor cells.

### 4.4. What the reduction buys

Apply [ReturnTrace.staircase](../ThreeBody/ReturnTrace.lean) to
`h P(A_k(T))` and `h P(G_k(T))`, indexing `k` from one. By (1) the
first has a positive eventual floor for each fixed `k`. By (3)
their difference tends to zero. For each `m` choose a date after
which the first `m` fractions are all at least `1−1/(m+1)`. Take
increasing dates, delayed further to ensure `m≤b log T`. This gives
the claimed unbounded minimum, without a computable growth estimate.
For a prescribed `k(T)` a sufficient quantitative replacement is
that the common missed mass times `h` be `o(exp(−C k(T)))` with
`C` from (1). For example a bound `O((log T)^(−p))` would suffice
for `k≤b' log log T` with `Cb'<p`.

Conversely if this search fails to approach full coverage even at
some fixed count on the `1/h` scale, some parabolic chart must have
positive exceptional measure. A nonvanishing failure **ratio at a
specified growing count** need not imply that conclusion: its
denominator could itself be `o(1/h)`. Neither (2) nor the v3 word
counts control the residual in (7).

## Checks

Root `lake build` and `lake env lean Play.lean` check the weighted
occupation sum, strip limit and monotone staircase. The Newtonian
estimates, algorithm and probability applications are paper arguments.
No simulations or independence assumptions enter. R18-P and an
unconditional uniform positive fraction at growing count remain open.
