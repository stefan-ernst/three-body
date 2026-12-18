# Publication review: direct three-body prediction

17 December 2026 · [Reviewed snapshot `0bcaabf`](https://github.com/stefan-ernst/three-body/tree/0bcaabf624acfc8b0a8c9f17d31023e48257b330) · [Research register](../RESEARCH.md) · [Source comparisons](../PRIOR_WORK.md)

**Decision.** Prepare the physical-time certificate paper for formal-methods
review. Send the slow-escape separation argument to a celestial mechanician
as a short, independent note. For a more ambitious algorithms paper, lead
with the reversible relation between a series prefix and a state. These
three choices have different audiences and different proof obligations.

This is a targeted comparison of theorem statements, selected proof steps
and formal coverage. It is not an independent verification of every draft
or a finding of priority. In particular, the two inverse-source comparisons
below use the publishers' abstracts and the project's earlier equation-level
notes. Recent preprints and repository drafts are identified as such.

## 1. Closest to submission: a complete certificate in physical time

**Suggested title:** *Certifying the maximal collision-free interval of
spatial three-body motion in Lean*. Audience: interactive theorem proving,
e.g. ITP or the *Journal of Automated Reasoning*.

The key statement in [whole-curve §§2–6](whole-curve.pdf) is an equivalence.
For positive masses, distinct initial positions, arbitrary velocities, any
signed date and any requested precision, a five-integer witness passes
exactly when the whole closed interval from launch to that date is ordinary.
Every accepted witness bounds all 18 components throughout that interval.
Any sequence of increasingly precise accepted expressions converges
uniformly there. A second test characterizes complete **linear** escape
of all three pairs on an ordinary future.

**Closest work.** [Antoñana et al., Thm 3 and Rem. 9](https://arxiv.org/abs/2001.01221)
give a global expansion in a transformed clock. Much closer,
[the pin's `MaximalFlight.certificate_iff` in `SpatialForecast.lean`](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialForecast.lean#L53-L83)
already relates time membership to position certificates and can include
binary contact. [Lessard–Reinhardt, Thm 2.1](https://math.mcgill.ca/jplessard/ODEs_files/chebyshev.pdf)
already validate solutions in a space of coefficients. [Féjoz–Knauf–Montgomery](https://arxiv.org/abs/2103.13717)
already characterize free trajectories by eventual entry into a free region;
[Duignan et al., Thm 4.1](https://arxiv.org/abs/1910.05871) derive convergent
power-log expansions near infinity.

**What survives the comparison:** a machine-checked construction from the
finite launch, with direct physical-time readout, a uniform full-state bound,
and a converse proving completeness of this particular finite test. Show the
dependency chain from [`Accept.bound`](../ThreeBody/ClippedState.lean#L128)
to [`general_prediction`](../ThreeBody/ClippedDomain.lean#L153) and
[`escape_iff`](../ThreeBody/ClippedExistence.lean). Explain why the finite
node checks imply a continuous interval bound and why the witnesses glue.

**Before submission:** put the [order floor](../ThreeBody/ClippedGuard.lean#L44)
in the introduction: the general test requires degree greater than
`2^107004` even at zero. Five integers do not mean five cheap operations.
The exact-real predicates are formalized; the dovetailed interval search
is a paper algorithm. Absence of a witness is not a terminating collision
test. Move §8 to an appendix: the 7.3× result concerns a different, restricted
implementation at one launch, date and precision. Its five 256-bit timeouts
belong beside the speedup.

## 2. Best short mechanics candidate: how close can the surviving pair get?

**Suggested title:** *A lower bound on binary separation in parabolic–elliptic
three-body escape*. Audience: *Celestial Mechanics and Dynamical Astronomy*.

Extract [turn-index §2](turn-index.typ#L77) and [§§10–11](turn-index.typ#L424). With three positive
masses in space, an ordinary future, bounded inner distance `r` and outer
distance comparable to `t^(2/3)` at late times, the draft derives

`r(t) ≥ c (1+t)^(-10/3)` for every `t ≥ 0`, with `c > 0` depending on the motion.

No rationality assumption or uniform positive clearance is required.
The hard case has zero limiting inner angular momentum. An orbit can be
close in absolute position to a model with periodic collisions and still
miss those collisions by an unknown amount. This theorem would put a
floor on the **actual** distance. By energy conservation, even the largest
speed would then be at most a constant times `(1+t)^(5/3)`. That controls
output size, independently of the cost of computing an answer.

**Closest work.** Read [Chazy (1922), p. 86](https://www.numdam.org/item/ASENS_1922_3_39__29_0.pdf#page=59)
and [§13, pp. 96–106](https://www.numdam.org/item/ASENS_1922_3_39__29_0.pdf#page=69)
separately: the former discusses instantaneous perihelion for fast escape;
the latter treats parabolic–elliptic motion and limiting elements.
[Jacques Lévy (1943), ch. II, §§15–19](https://www.numdam.org/item/THESE_1943__252__1_0.pdf#page=36)
addresses arbitrarily close approaches, including the parabolic–elliptic
boundary in §19. The pin's [fourth/sixth/eighth powers](../foundation/three-body-lean/docs/LongRange.md)
require at least linear escape. Its [slow-escape theorem](../foundation/three-body-lean/ThreeBody/SpaceFlyoutCoulombOrbitPrediction.lean#L72)
gives a periodic limiting displacement, allowing a radial limit. Neither
that approximation estimate nor the faster escape hypothesis supplies the
displayed bound. The restricted problem in [Guardia–Lamas–Seara](https://arxiv.org/abs/2407.17343)
has a massless body and prescribed primaries.

**Review priority:** spell out the three surviving torque orders in a table.
The draft integrates a signed leading term over `[t,2t]` using an average
lower bound for powers of `r`. A pointwise relative expansion at a near miss
would be unsafe. Check uniform absolute remainders and the tail contraction
in both symmetric cases. As a consistency test at an actual local minimum,
`|J|² = 2 k r + 2 h r²/μ` in the draft's notation, since radial speed is
zero. Ask whether matching upper estimates there follow, and which cases
are realized. Do not claim sharpness or existence of an extremizing
orbit. [`TurnIndex.torque`](../ThreeBody/TurnIndex.lean#L101) checks the
factorization, not the asymptotic argument. This is the first proof I would
send to an outside specialist.

## 3. Best algorithms candidate: a series prefix as a state query

**Suggested title:** *What a partial sum of a regularized three-body series
encodes*. Audience: *Journal of Complexity* or computable analysis.

[Coefficient blocks §§1–4](coefficient-blocks.pdf) and
[prefix-state §§1–6](prefix-state.pdf) fit in one paper if the two input
encodings are explicit on page one:

| Query | What is charged | Draft result |
|---|---|---|
| Weighted block of `2^j` terms, supplied dyadic disk argument | Value of `j`, launch and argument lengths, precision | Polynomial bit work; no list of block entries |
| Unweighted 26-vector prefix of `2^j` terms | **Bit length** of `j`, launch length, precision | Interreducible with normalized state access; PSPACE-hard for varying rational launch |

For example `j = 2^40` is a 41-bit input. An algorithm polynomial in `j`
can be exponential in those 41 bits. The second query also uses the
boundary weight 1, outside the first theorem's open disk. Neither result
alone answers the fixed-launch physical-time question.

**Closest work.** [Bostan et al., Thm 3](https://arxiv.org/abs/cs/0604101)
compute the first `N` coefficients; [Schädle et al.](https://arxiv.org/abs/math/0504461)
compress active memory for `N` convolution steps. [Flajolet–Odlyzko,
Thm 1](https://algo.inria.fr/flajolet/Publications/FlOd90b.pdf) is a precedent
for transferring analytic information to coefficients by contour deformation.
The distinctive claim is that the prefix differs by at most `32/N` from
a transform of the state at auxiliary time `log(2N)/2`, **and the transform
can be stably inverted**. This makes the result meaningful even in isolation
from the application to hardness.

**Before submission:** independently check both slit contributions, the
norm conversion in the `<4/5` contraction, and polynomial cost of evaluating
the inverse to requested precision. Compare the block algorithm against
direct contour quadrature given the same analytic continuation bounds.
Separate the analytic theorem from the application of
[Doron-Arad–Mossel v1](https://arxiv.org/abs/2612.22767v1). The latter is
their physical hardness theorem; the proposed contribution is its transfer
by a polynomial-time **Turing reduction**. Audit the nonzero centered spin
after rounding and scaling, the additive gap and every oracle precision.
Do not advertise hardness for a single coefficient or one fixed launch.
[Lean coverage](../ThreeBody/PrefixInverse.lean) includes conditional
inverse estimates; the transfer and complexity proof are on paper.

## 4. Other results: what to keep and what to defer

| Result | Literature comparison and recommendation |
|---|---|
| [Analytic clock obstruction](clock-obstruction.pdf) | **Serious independent candidate for symbolic computation.** [Hillar, Prop. 1.1](https://arxiv.org/abs/math/0309124) gives the reciprocal theorem; [Chenciner–Féjoz §1.1](https://arxiv.org/abs/0807.0427) give the vertical variation; [Singer, Prop. 1.3.20](https://arxiv.org/abs/0712.4124) supplies the differential-field structure. The proposed step forces an algebraic phase from the variations and contradicts infinitely many turns. Lead with the direct theorem. Have a differential algebraist check the quotient extension and specialization. One **fixed jointly analytic clock family** must cover unbounded time on the reference ellipse. The measure-zero exception could contain every rational launch. [Lean](../ThreeBody/ClockPole.lean) covers the pole lemma. |
| [R1](../research/R1.md) + [R10](../research/R10.md) | **Short note if strengthened.** [El Badia–Ha-Duong](https://doi.org/10.1088/0266-5611/16/3/308) and [Nara–Ando](https://doi.org/10.1088/0266-5611/19/2/307) already recover sources from boundary data using moments and projection. The interesting bridge is from derivatives of one output at one launch to local field moments, labeled positions and velocities, including a mass derivative at a tie. This is not one measurement. Give a worked degenerate case and an explicit list of required derivative combinations. Pair the decoder with the fixed-point derivative-size counterexample, whose instability mechanism is already in [AA](../foundation/three-body-lean/docs/drafts/fast_forecast.md#an-input-precision-obstruction). R2 and R3 are useful comparisons. |
| [R11 compact family](launch-rows.typ#L260) + [Euler check](euler-check.pdf) | **Plausible second short note.** [Hu et al., Thm 2.9(ii), (7.12)](https://arxiv.org/abs/2308.00338) already establish instability. [Avdonin–Ivanov, Thm 2](https://arxiv.org/abs/math/0103160) and [weakened-gap Ingham theory](https://arxiv.org/abs/0903.3361) supply the spectral machinery. The interesting combination is rational launches on one compact energy/spin level forcing a linear window scale at error `1/T` with bounded cluster occupancy. Compare [Batenkov–Goldman–Yomdin](https://arxiv.org/abs/1904.09186) on resolving individual sources versus predicting their sum. Five simulated departures and two capped runs illustrate the mechanism. The changing launch and restriction to rounded observations matter. |
| [R7 long-turn solver](turn-index.pdf) | **Defer the broad speed claim.** [AA](../foundation/three-body-lean/docs/drafts/fast_forecast.md) already skips turns; [AL3](../foundation/three-body-lean/docs/drafts/intrinsic_length.md#statement) already prices escaping positions. Compare [Gelfreich–Vieiro](https://arxiv.org/abs/1711.01983) on interpolating iterates. Assess whether one coefficient solve, an independently checkable residual and launch derivatives add enough after the gap theorem is isolated. Count the encoded history. |
| [R9](../research/R9.md), [R12](../research/R12.md), [R13](../research/R13.md) | **Hold the combined prediction claim.** Compare [Figueras–Haro](https://arxiv.org/abs/2304.10205) on invariant tori, [Ruth–Kulik–Burby](https://arxiv.org/abs/2505.08715) on extracting frequencies from a trajectory, and [Fontich et al., Prop. 8.18](https://arxiv.org/abs/0903.0311) on two-sided solutions. Pinning the exact launch is a meaningful difference. Seek a nontrivial rational example for the stronger hypotheses. Eventual correctness supplies no stopping certificate. The lower bound concerns [restartable sets](https://arxiv.org/abs/1210.0888) in a specified representation charged by expanded degree, not arbitrary programs. |
| Earlier formula and linear-model exclusions | Use as motivating controls. [Liouville and later differential algebra](../archive/PRIOR_WORK.md#tb-49--which-general-formulas-can-be-excluded) substantially predate the Kepler inverse obstruction. A fixed matrix failing on many circular frequencies is expected. The [single parabolic orbit](../ThreeBody/UniformError.lean) makes a better example of a small nonlinear formula evading a linear model. |

## Evidence and next decision

The root `lake build` and `lake env lean Play.lean` passed. The committed
`Play.lean` at the reviewed snapshot was also replayed separately: 235
axiom reports, using only `propext`, `Classical.choice` and `Quot.sound`
or a subset. This checks the named Lean statements, not the prose or Go
implementations. The [pinned foundation](https://github.com/flyryan/three-body-lean/tree/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec)
was inspected, not independently rebuilt; the external hardness proof
artifact was not audited. Ongoing work beyond the snapshot is excluded.

For the first submission, have one independent reader reproduce the
proof build at the manuscript revision and check the theorem-to-code
table against the abstract. For the second, ask a specialist specifically
about post-Lévy results on **actual minimum separation in the rectilinear
limit of parabolic–elliptic escape**. That is a much more discriminating
priority question than whether three-body motion has a series solution.
