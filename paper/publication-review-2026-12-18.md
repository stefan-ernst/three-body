# What to publish from direct three-body prediction

18 December 2026 · [Main `058b9a8`][main] · [Integration branch `849cd2d`][integration] · [Prior work](../PRIOR_WORK.md)

**Keep the exact-grid theorem as the main research goal. Circulate the
compressed checker and the slow-escape argument independently.** Since
the [previous snapshot][old], there is a stronger formal-methods paper
and a more compelling algorithms question: when can one find a short
certificate from the launch itself?

| Decision | Paper and audience | What a reader can assess independently |
|---|---|---|
| Prepare first | [Compressed certificates][checker] · formal methods / validated numerics | Acceptance proves an ordinary arc, uniqueness and endpoint accuracy. No planetary theorem needed. |
| Send for specialist review now | [Slow escape][turns] · celestial mechanics | How small the **actual** surviving binary gets in the radial limit. No computational model needed. |
| Develop as the main paper | [Exact planetary grids][grid] and [launch-only learning][learn] · computational complexity / dynamics | One algorithm, a specified input distribution and a bit bound including discovery. |
| Circulate as a companion | [Finite time rank][rank] · approximation theory | The finite lower bound stands on its own hypotheses. The separation from fast prediction needs the upper bound. |
| Keep as independent manuscripts | [Series prefixes][prefix] and [last exit][strip] | The first connects series and complexity. The second prices discovery of a physical event under a specified sampling law. |

This is a comparison of selected primary sources, draft arguments and
exported Lean statements. It does not establish priority. No fresh proof
build, external artifact verification or numerical experiment was part of
this review. The branch result below is more recent than the proof map
on main.

## 1. Why the planetary theorem should drive the project

The [pinned series][series] already gives a general representation. In
the other direction, [Doron-Arad–Mossel v1, Theorem 1 and (11)][hard]
give a worst-case PSPACE-hard distance problem on varying rational,
collision-free planar inputs. Their quantitative reduction separates
small and large distances by an additive gap, so even a sufficiently
accurate fixed absolute state error would distinguish the cases. It
says little about the cost for one fixed rational launch, or the
fraction of easy launches on a fixed spatial grid.

**The headline worth earning.** For some fixed rational masses
`(1,μ,μ)` and a fixed unit cube in twelve relative coordinates, a fixed
positive fraction of **every sufficiently fine** `2⁻ᴮ` grid works.
The same good launches work for **all** signed rational
`|T| ≤ 2^floor(B/5)` and **all** precisions `p`. One machine gets the
centered rational launch, masses, date and precision. It must certify
all 18 components to Euclidean error `2⁻ᵖ` in work polynomial in
`B + bits(T) + p + 1`, including failed attempts. No good-set test,
known torus or sampled trajectory is supplied. See the actual
[target, especially `Paid` and `Predicts`][target].

Three distinctions carry the originality argument:

1. [Chierchia–Pinzari, Theorem 11.2][cp] give real analytic
   Diophantine five-tori for two planets, suspended over a passive
   pair. A positive-volume set can miss every rational point. Here
   one counts **cells meeting** a uniform witness family and controls
   the exact motion from their rational corners. Counting alone is
   elementary. The uniform neighborhood estimate makes it useful.
2. [Lindsey, Proposition 2][lindsey] bounds tensor ranks by smoothness
   on a fixed interval; [Awerbuch–Kleinberg, Proposition 2.5][spanner]
   use determinant exchanges with a linear optimization oracle.
   [R16][blocks] needs a common approximant per duration across the
   relevant starts **of one launch**. It learns labels by recursively
   splitting only when interpolation weights get too large. Neither
   the approximant nor an oracle for the long flow is given. This
   implication from existence to construction is the algorithms
   contribution to highlight. Show why errors in learned left endpoints
   still give admissible right starts.
3. [Bounemoura–Farré, Theorem 1, (3.1)–(3.3)][bf] already supply the
   exponentially small remainder. [R16d v2][long] recenters at the
   rounded launch's transformed action. The reference bounds the
   **true flow** used in approximation, so the requested error may be
   much smaller than that remainder. The longer `exp(c 2^(B/m))`
   horizon is a paper argument. Near its end the date itself can take
   exponentially many bits in `B`. Theorem A's even longer stability
   on a large open set gives no count on a prescribed lattice.

**Publication gate.** On [the integration branch][integration],
`of_normalization` has exactly two inputs: `RPS.Normalization` and
`Trial.Columns`. The [quartic reduction][quartic] is one route to
the first: exhibit the canonical change, cancellation and nonsingular
torsion. The second must write the actual arrays on the binary machine
even for failing budgets. An operand-size bound is insufficient.
Resolve those two for the short horizon before promoting the long
horizon as formalized. The older checklist asking for all the
intermediate transport bounds separately overstates what remains on
that branch. A complete spatial KAM formalization could warrant its
own paper once the witness exists; credit [LeanPool's cylinder
theorem][pool] and CP explicitly.

This is a theorem about a positive fraction, not expected runtime over
the box or a single infinite-time rational example. Keep the [fixed
launch question][blocks] open: does constrained polynomial variation
in Newtonian gravity imply a learnable common approximation? R16 §7
already shows why a proof using that growth alone for arbitrary
polynomial ODEs cannot work.

## 2. First submission: verifying a compressed physical interval

**Suggested title:** *Checking compressed three-body trajectories in Lean*.

[Birrell, Theorem 6 and Appendix D][birrell] already use a piecewise
polynomial two-time Green function and a residual bound to prove
invertibility for boundary-value problems. [Dolgov, Algorithm 1][dolgov]
already solves for multiple times in tensor trains with adaptive time
splitting. [Dolgov–Vejchodský][dv] give guaranteed energy-norm error
bounds for tensor approximations of elliptic equations. [Immler][immler]
formally verifies ODE enclosures and Poincaré computations in Isabelle.
These are concrete precedents for each ingredient.

What merits a paper is the combination: exact rational contractions
check joins, the nonlinear defect, a backwards error kernel and its
diagonal across an implicitly addressed mesh. The proof uses a sum
over `8^n` address words; the verifier contracts digit matrices.
Bounding the reciprocal distances on existing prefixes then forces
ordinary continuation up to the requested endpoint.

| Statement inspected | Exact scope |
|---|---|
| [`BlockCheck.sound`][sound] | For **any** query and candidate, acceptance alone implies existence, agreement on the signed segment and the 18-coordinate error bound. |
| [`local_acceptance`][local] | Every valid rational launch and precision admits a common candidate for all sufficiently small dates of both signs. |
| [`Sites.passes`, `Trial.checked_program`][networks] | The network tests work on general cases. The assembled [`Trial.Verifier`][verifier] quantifies over `build x` and charges `data.len x`, including the trial budgets. It returns a success bit. |
| [`general_prediction`][whole] | A **different** exact-real test has a witness iff the date belongs to the maximal ordinary interval. Its [order floor][floor] exceeds `2^107004`. |

The most useful extra theorem for this paper would quantify over all
valid encodings `(q,c)` and price the success bit in `len(q)+len(c)`.
The existing [sampling and composition proof][readout] specializes to
`build x` before the final cost conversion. Try composing the general
passes first. The [wire format][wire] already charges unary degrees,
depths and widths. Until that statement is exported, quote the narrower
machine result. Neither local acceptance nor the older converse proves
long-horizon completeness of the compressed format.

Keep the whole-curve equivalence as a companion theorem or appendix
rather than making two similar formal-methods submissions. Include
the [polynomial source inverse][inverse] with the learner: its value
is avoiding general inversion of a compressed matrix, beyond the
classical determinant identity itself.

## 3. Best short mechanics paper: actual minima in slow escape

For three positive masses on an ordinary spatial future, let the inner
distance `r` stay bounded and the outer Jacobi radius `ρ` grow comparably
to `t^(2/3)`. [Turn-index §§2,10–11][turns] give the paper bound
`r(t) ≥ c(1+t)^(-10/3)` with an orbit-dependent constant. No
rationality is required. [Lévy, chapter II §§15–19][levy] treats close
approaches and limiting elements. The pin's [fourth, sixth and eighth
powers][linear] require at least linear escape. Its [slow periodic
profile][slow] has absolute displacement error tending to zero, which
does not bound the actual distance from below at zeros of that profile.

**A stronger statement to check before circulation.** The previous
review asked about matching upper bounds. Here is a conditional
derivation using the pin's [outer limit][outer] and [periodic
prediction][profile]. It assumes the draft's nonzero torque expansions,
not just its final lower bound. It is a review calculation, not a
formal theorem.

In the radial case `J∞=0`, put `A=lim ρ/t^(2/3)>0`. Then
`I(t)=∫ₜ^∞ρ⁻² du ∼ 3 A⁻² t^(-1/3)`. Write the draft's normalized torque
`U=ρ³ J′/m₃` as `t^(-s)(V r^l + o(1))` with **constant** `V≠0`,
absorbing the limiting factors of `I` or `1/ρ` into `V`.

| Surviving term of §11 | `s` | `l` | Predicted power of `t` multiplying the minimum |
|---|---:|---:|---:|
| Oblique | 0 | 2 | 2 |
| First change in outer direction | 1/3 | 2 | 8/3 |
| Balanced perpendicular, unequal inner masses | 2/3 | 3 | 10/3 |

Let `M_l` be the period mean of the limiting radial distance to
power `l`. It is positive. The actual `r^l` differs from that periodic
function by `o(1)` since both are bounded. The centered periodic part
has a bounded primitive, so integrating it against `u^(-2-s)` from
`t` to infinity costs `O(t^(-2-s))` by parts. The absolute `o(1)`
costs `o(t^(-1-s))`. Hence

```
t^(1+s) J(t) → C = −m₃ V M_l / (A³ (1+s)).
```

The radial profile has zeros between positive peaks, so there are
arbitrarily late interior minima. At any such minimum,
`|J|² = 2 k r + 2 h r²/μ` in §2 notation. Since `h→h∞<0`, the only
possible positive subsequential limit of `r` is `−μ k/h∞`. There
`r″ = |J|²/r³ − k/r² + O(r/ρ³)` would be strictly negative. Thus
`r→0` along the minima, and `t^(2+2s) r → |C|²/(2k)` there.

Check the bridge to the pin's radial branch, the uniform **absolute**
torque remainders and both zero-coefficient symmetry exclusions.
Ask a specialist which geometries occur on ordinary futures and
whether the constants are known. A conditional limit does not exhibit
an orbit attaining the last exponent. The [local Lean file][torque]
checks algebra including the torque factorization, not these limits.

## 4. What else deserves a separate audience?

**R17 — yes, as a companion note.** [Gao, Theorem 1, (1)–(7)][gao]
already gives linear shared time rank on confined positive-volume
families, even allowing two one-sided terms. Credit [draft §§5–6][rank]
as a transfer. Lead with §§2–4 instead: on a finite table of rational
dates and the same successful grid rows, fixed small RMS error in one
relative position component requires `r ≥ C min(H,2^B)`. The key step
is separating retuned Fourier lines after rounding, with two different
injectivity arguments. [`spectral`][spectral] checks the finite
inequality given the row models. Keep the Newtonian model construction
explicit. There is no linear-in-`H` conclusion past inverse mesh and
no lower bound on a nonlinear single-query algorithm.

**R5 — yes, independent of KAM.** [Flajolet–Odlyzko, Theorem 1][fo]
already transfer singularity estimates by contour deformation.
[Hankel's formula][gamma] makes a useful control: on a scalar mode
`φ_y(v)=exp(iωy)v`, the draft's transform is just multiplication by
`1/Γ(1+iω/2)`. The interesting result is the **uniform nonlinear**
`32/N` transfer estimate and stable inverse on the normalized ball.
Audit the two slits, contraction and shallow-level algorithm first.
Present the [external hardness][hard] application separately as a
Turing reduction for a varying rational launch and **binary** `j`
in `N=2^j`. It concerns a vector prefix, not a single coefficient.

**R18 — yes, after a dynamics review.** Combine the [last-visit test
and delay counterexample][event] with [one long return][strip].
The first varies the radius on one launch. The second fixes diameter
3 and claims a factor-two bracket on at least 1% of an **outgoing
energy strip of thickness `Θ(1/H)`**, with two encounters separated
by `Θ(H^(3/2))`. [Guardia et al., Theorems 1.3–1.4][returns] establish
mixed final motions and symbolic dynamics in the plane. [Gelfreich–
Vieiro, proof of Theorem 1][homotopy] already use the scalar map
homotopy. The candidate contribution is powering the perturbed map
**with its clock**, then transferring the section flux count to
distinct rounded inputs with polynomial conditioning. Check the
shooting slope, error through the turning point and buffer after
rounding. [`one_percent`][percent] assumes coverage, Jacobian and
transfer on eleven coordinates. The Newtonian verification and seven
extra coordinates are paper work. The fraction says nothing about
typical lifetimes or arbitrarily many encounters.

**Defer separate announcements** for the distance-jet order, determinant
identity and intermediate tube estimates. The [pin's fifth-order
comparison][five] is particularly close; the analytic inverse on the
phase image belongs with the rotation-slice application. Keep the
[analytic-clock obstruction](clock-obstruction.pdf) as a specialist
option after differential-algebra review: [Hillar, Proposition 1.1][hillar]
already gives the reciprocal implication, and the exceptional null
set for one fixed analytic clock can include every rational launch.

[main]: https://github.com/stefan-ernst/three-body/tree/058b9a85bb2b074906a8a340e8ae665d62681ae9
[old]: https://github.com/stefan-ernst/three-body/tree/0bcaabf624acfc8b0a8c9f17d31023e48257b330
[integration]: https://github.com/stefan-ernst/three-body/blob/849cd2d54f9d2ecbb1307d9aa37730a36a9a5d0c/kam/Prediction.lean
[target]: https://github.com/stefan-ernst/three-body/blob/849cd2d54f9d2ecbb1307d9aa37730a36a9a5d0c/ThreeBody/PredictionTarget.lean
[checker]: https://github.com/stefan-ernst/three-body/blob/058b9a85bb2b074906a8a340e8ae665d62681ae9/research/R16-check.md
[grid]: https://github.com/stefan-ernst/three-body/blob/058b9a85bb2b074906a8a340e8ae665d62681ae9/research/R16c.md
[long]: https://github.com/stefan-ernst/three-body/blob/058b9a85bb2b074906a8a340e8ae665d62681ae9/research/R16d.md
[blocks]: https://github.com/stefan-ernst/three-body/blob/058b9a85bb2b074906a8a340e8ae665d62681ae9/research/R16.md
[learn]: https://github.com/stefan-ernst/three-body/blob/058b9a85bb2b074906a8a340e8ae665d62681ae9/research/R16-learn.md
[quartic]: https://github.com/stefan-ernst/three-body/blob/058b9a85bb2b074906a8a340e8ae665d62681ae9/kam/SpatialKAM/QuarticStep.lean#L130-L211
[rank]: https://github.com/stefan-ernst/three-body/blob/058b9a85bb2b074906a8a340e8ae665d62681ae9/paper/shared-curves.typ
[turns]: https://github.com/stefan-ernst/three-body/blob/058b9a85bb2b074906a8a340e8ae665d62681ae9/paper/turn-index.typ#L424
[prefix]: https://github.com/stefan-ernst/three-body/blob/058b9a85bb2b074906a8a340e8ae665d62681ae9/paper/prefix-state.typ
[event]: https://github.com/stefan-ernst/three-body/blob/058b9a85bb2b074906a8a340e8ae665d62681ae9/research/R18.md
[strip]: https://github.com/stefan-ernst/three-body/blob/058b9a85bb2b074906a8a340e8ae665d62681ae9/research/R18-strip.md
[sound]: https://github.com/stefan-ernst/three-body/blob/058b9a85bb2b074906a8a340e8ae665d62681ae9/ThreeBody/BlockCheck.lean#L132
[local]: https://github.com/stefan-ernst/three-body/blob/058b9a85bb2b074906a8a340e8ae665d62681ae9/ThreeBody/BlockStart.lean#L119
[networks]: https://github.com/stefan-ernst/three-body/blob/058b9a85bb2b074906a8a340e8ae665d62681ae9/ThreeBody/BlockNetworks.lean
[verifier]: https://github.com/stefan-ernst/three-body/blob/058b9a85bb2b074906a8a340e8ae665d62681ae9/ThreeBody/BlockTrial.lean#L14-L25
[readout]: https://github.com/stefan-ernst/three-body/blob/058b9a85bb2b074906a8a340e8ae665d62681ae9/ThreeBody/BlockReadout.lean
[wire]: https://github.com/stefan-ernst/three-body/blob/058b9a85bb2b074906a8a340e8ae665d62681ae9/ThreeBody/BlockWire.lean#L146-L178
[inverse]: https://github.com/stefan-ernst/three-body/blob/058b9a85bb2b074906a8a340e8ae665d62681ae9/ThreeBody/BlockVolume.lean#L149
[whole]: ../ThreeBody/ClippedDomain.lean#L153
[floor]: ../ThreeBody/ClippedGuard.lean#L44
[torque]: ../ThreeBody/TurnIndex.lean#L101
[spectral]: https://github.com/stefan-ernst/three-body/blob/058b9a85bb2b074906a8a340e8ae665d62681ae9/ThreeBody/SharedCurves.lean#L439
[percent]: https://github.com/stefan-ernst/three-body/blob/058b9a85bb2b074906a8a340e8ae665d62681ae9/ThreeBody/ReturnStrip.lean#L115
[series]: https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialFormula.lean
[five]: https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialSideFive.lean
[linear]: https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/LongRange.md
[slow]: https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/SlowPair.md
[outer]: https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpaceFlyoutCoulombReport.lean#L73-L79
[profile]: https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpaceFlyoutCoulombOrbitPrediction.lean#L79
[pool]: https://github.com/LeanPool/lean-pool/blob/44167a341e1a72c107bf50790045832b41a12247/LeanPool/FixedSunPlanetaryKAM/Frozen/Planetary/Theorems/ProperlyDegenerateKAM.lean
[hard]: https://arxiv.org/pdf/2612.22767v1
[cp]: https://www.mat.uniroma3.it/users/chierchia/REPRINTS/Invent11.pdf
[bf]: https://arxiv.org/abs/2105.01297
[lindsey]: https://arxiv.org/abs/2311.12554
[spanner]: https://www.cs.cornell.edu/courses/cs683/2007sp/papers/OLSP.pdf
[birrell]: https://arxiv.org/abs/1410.0785
[dolgov]: https://arxiv.org/abs/1403.8085
[dv]: https://arxiv.org/abs/1905.08572
[immler]: https://doi.org/10.1007/s10817-017-9448-y
[levy]: https://www.numdam.org/item/THESE_1943__252__1_0.pdf#page=36
[gao]: https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/temporal-rank.tex
[fo]: https://algo.inria.fr/flajolet/Publications/FlOd90b.pdf
[gamma]: https://dlmf.nist.gov/5.9.E2
[returns]: https://arxiv.org/abs/2207.14351
[homotopy]: https://arxiv.org/abs/2411.03188
[hillar]: https://arxiv.org/abs/math/0309124
