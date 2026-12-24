# Auditing the Lean claims

## Pre-push regression checks

Once per clone, from the root (requires Python 3, Go and Git):

```sh
git config --local core.hooksPath .githooks
```

This selects the repository's hooks. If you already use a custom
hooks directory, call `.githooks/pre-push` from your existing hook with Git's
stdin intact instead. Linked worktrees share the config.

`git push` runs `go test -short ./...` only. Short mode skips integration
tests that invoke Lake or a compiled Lean checker. Lean checks are manual.
A deletion-only push needs no checks. Push the checked-out commit from
a clean worktree; the hook refuses other revisions and checks cleanliness again
after testing. A failure stops the push.

## Manual Lean checks

For development, ask Lake to check the main contracts and their imports:

```sh
python3 scripts/audit_lean.py --claims main --contracts-only
```

The first run builds the selected contracts. Later runs use Lake's import
traces to rebuild affected contracts, including dependents of a changed
definition. This works for uncommitted edits without guessing a Git base.
Use `--claims core` for just the Cartesian equations and ordinary interval.
`--contracts-only` still scans sources but omits executable builds and the
project-wide axiom audit. Use it with the foundation or KAM command below
without `--review` to work on those contracts.

To run the full suite, including Go tests, the root Lean build, `Play.lean`,
the dependency audit, contracts, TB-204 rank calculation, foundation and
KAM checks, use the pinned
Lean toolchain and prepare the sources once per worktree:

```sh
git submodule update --init foundation/three-body-lean
sh kam/fetch.sh
python3 scripts/regression.py
```

The manual commands share a lock across linked Git worktrees. Lake uses
`LEAN_NUM_THREADS=3` unless already set. An audit extends the selected
Lake configuration in `.lake/audit/` and builds entry points, contracts
and axiom checks as ordinary Lake targets. Contract elaboration still
treats Lean warnings as errors. The generated axiom checks use plain
imports so private proofs are dependencies too. Cached results are local
to the evaluated worktree. The console summarizes Lake output; the full
logs, including replayed `#print` messages, are in `.lake/audit/` in each
workspace. `--review` and `--extra` always run their reports afresh.

**Sharing Mathlib.** Once per clone and set of pins, from a prepared root
with clean dependencies and a populated Mathlib cache, run:

```sh
python3 scripts/lean_workspace.py
```

This copies external Git packages and their build artifacts once into
`lean-packages/` in the common Git directory (copy-on-write where supported).
Manual audits in linked worktrees automatically use this snapshot via Lake
`--packages` when the toolchain and package pins match. They check the
revisions and clean status before use. A different key uses local packages
until seeded. The foundation submodule, LeanPool, project outputs and
ordinary `lake` commands stay local. To stop sharing, remove the printed
snapshot directory when no audits are running. Don't run `lake update`
inside the snapshot.

Run `python3 scripts/test_audit.py` to check the pipeline on a temporary
Lean project, including invalidation, rejection of private dependencies,
warnings, statement review, worktree locking and snapshot isolation.

The main suite checks [TidalTilt](contracts/TidalTilt.lean): the physical
oscillator, signed invariant and unavoidable loss for a form depending
only on scalar tide, uniformly over equal subdivisions. It also checks
the signed edge reconstruction from dyads, conserved pairing derivative
and four-dimensional vertical gain under explicit frame and short-step
hypotheses. The sliding-cycle test checks slope margins, a conserved
quadratic form, the residual lower bound and the weighted gain.
The nonperiodic test checks frequency rank, Fourier division and
mean correction, the clock change and the lift from the momentum kernel.
The resonance test checks the small shear in triangular powers,
perturbed products with both frame costs and the discounted step gain.
The gap test checks fast nonresonance through length 67 from the
archived eigenvalue boxes, the short-label congruence and the
width implication under explicit angular inequalities.
The window test checks the projective equation, uniform boundary
division and its maximum-modulus extension, finite detection of
a nonzero contraction observable and the length implication given
a moment bound and readout errors.
The mirror test checks the reversing frame identity, the signed
logarithmic jump, the line-angle parity sign, interval Parseval
for the signed indicator and the two-tail truncation inequality.
The physical identifications and application to R20d are on paper.
It checks [ScalarSamples](contracts/ScalarSamples.lean):
fixed forward differences, shift selection and rounded correction under
explicit derivative, polynomial and margin bounds. The R25 degree theorem,
Newtonian grid application and bit-cost argument are on paper.
It checks [EncounterAudit](contracts/EncounterAudit.lean):
the quantified formula word, two explicit examples, propagation of local
errors, Newtonian scaling and the conditional distance comparison. The
[audit note](../research/TB-175.md) explains the independent integer
enclosures and the missing physical reduction.
For [R15-A](../research/R15-A.md), [EncounterAddress](contracts/EncounterAddress.lean)
checks all assignment cuts in one word, their exact bit indices and
the decision margin. The open formula, clock calibration, scaling and
complexity consequences are on paper, conditional on DAM and R29-G.
For [R29-C](../research/R29-C.md) the same contract checks a cut in
the word, a two-window rank test and the one-bit threshold under an
explicit physical response estimate.
For [R29-D](../research/R29-D.md) it checks the rational decision
from three noisy pair distances and the adjacent precisions for a window
minimum under the respective error models.
For [R29-E](../research/R29-E.md) it checks the tidal coefficient and
single-date decision given componentwise Kepler expansion errors.
For [R29-F](../research/R29-F.md) it checks the uniform anomaly rate
and both distance thresholds given a bounded rotation and residual.
For [R29-G](../research/R29-G.md) it checks a nested cut, its expanding
and decaying coefficients, reciprocal accumulation and the conditional
adjacent-bit decision.
For [R29-H](../research/R29-H.md) it checks wire-column recovery,
the single-flip order, near-boundary clock ambiguity, the distance
error given a bounded signed correction and the reverse scalar readout.
The construction of the dates and the Newtonian estimates are on paper.
It checks [EndpointPrice](contracts/EndpointPrice.lean): physical
soundness of the simultaneous affine tests, strict margins, relative
sign, nearby-start obstruction and squared costs. The convex search
and size estimates of [R31](../research/R31.md) are on paper.
For [R31-A](../research/R31-A.md), [ReturnClosure](contracts/ReturnClosure.lean)
checks phase alignment from return limits, finite contraction windows,
clock tracking, scheduled sampling and both price obstructions.
The symbolic dynamics, physical transfer and
fixed computable launch construction are paper arguments.
It checks [HistoryFit](contracts/HistoryFit.lean): determinant growth
for failed regularized fits, transfer to child joins, the prefix refit
estimate and the separated peaks test. The discovery and Newtonian
arguments of [R30](../research/R30.md) are on paper.
For [R30-A](../research/R30-A.md), [HistorySecant](contracts/HistorySecant.lean)
checks axis-pair selection, secant and quadrature width transfer, and
one layer of a rounded witness. The ensemble and promise complexity
theorems are on paper.
For [R30-B](../research/R30-B.md), [DelayFit](contracts/DelayFit.lean)
checks the constrained refit comparison, transfer from the initial
window, noisy doubling and the identical-window obstruction. The
binary algorithm and applications are on paper.
For [R30-C](../research/R30-C.md), [EncounterBlock](contracts/EncounterBlock.lean)
checks two incoming columns, robust detection after a turn, a single
addressed readout in the compiled word and closure under quantification.
The interval construction, complexity transfer and physical estimates
are paper or external inputs.
For [R30-D](../research/R30-D.md), [RadialTransport](contracts/RadialTransport.lean)
checks the Newtonian mixed derivative, impulse duality and reciprocity,
the similarity tangent, Gram kernel, spin-image and axial reconstruction, and vertical
blindness. The six-date span, conditioning and bit bounds are on paper.
For [R30-E](../research/R30-E.md), [ProjectedClock](contracts/ProjectedClock.lean)
checks the projected Newtonian curvature, interior edge comparison and
free-fall bound, and a common clock majorant from an approximate fit.
The complex disk and resulting width and bit bounds are on paper.
For [R30-G](../research/R30-G.md), [PointPrediction](contracts/PointPrediction.lean)
checks the perturbed correction, weight `14j` from the Newtonian seed
rows and operator identities, real lag widths for value and derivative,
and the actual-length grid implication. Physical realization, transfer
to the full lift and the R30 learner are paper inputs.
For [R30-H](../research/R30-H.md), [CoOrbital](contracts/CoOrbital.lean)
checks the secular coefficient sign, cancellation in the quadratic
energy and the sampled rank bound. The orbit, averaging, freezing
and discovery arguments are on paper.
For [R30-I](../research/R30-I.md), [HistoryBranch](contracts/HistoryBranch.lean)
checks the forced child tests, separation under restriction, projected
start estimate, hidden-row charge and both precision reserves.
The search, analytic estimates and promise bit bound are on paper.
For [R30-J](../research/R30-J.md), [HistoryMetric](contracts/HistoryMetric.lean)
checks the free-start miss, generator error and exit comparison,
plus three inequalities and identities used by the two rotation laws.
The certificate search and Hamiltonian obstruction are on paper.
For [R30-K](../research/R30-K.md), [HistoryFold](contracts/HistoryFold.lean)
checks the paired derivative, restart and sampled energy estimates,
the two-tide bound and supporting mass, clock and flight comparisons.
The compressed search, smooth example, spectral argument and gap
subdivision are on paper.
For [R30-L](../research/R30-L.md), [HistoryPhase](contracts/HistoryPhase.lean)
checks a change of generator, the remainder budget, moving projectors,
energy cancellation, a curvature coefficient and the reflected sweep.
The analytic reduction, width theorem and Newtonian application are on paper.
For [R30-clock](../research/R30-clock.md), [PairClock](contracts/PairClock.lean)
checks the clock factor and lower bound, pulled Newtonian equations,
cleared derivative, binary oscillator and stopping bracket. The learner
transfer, bit cost and fixed-mass width separation are on paper.
For [R30-clock-2](../research/R30-clock-2.md), [CommonClock](contracts/CommonClock.lean)
checks the kinetic and harmonic clock formulas, derivatives, local
cancellations, torque, cycle sum and variable-height rank obstruction. The long
analytic return estimates and complexity transfer are on paper.
For [R30-clock-3](../research/R30-clock-3.md), [ReturnSwing](contracts/ReturnSwing.lean)
checks energy transfer, the negative derivative of the radial force
integral, clock cancellation, leading invariant and phase error sum. The Newtonian
return expansion, analytic annulus and prediction proof are on paper.
For [R8-A](../research/R8-A.md), [EndpointSign](contracts/EndpointSign.lean)
checks the signed endpoint size inequality, unit-time Newtonian
transformation, comparison margins, terminal clearance under conditional
rates and noisy secant. Integer encoding, search and bit costs are on paper.
For [R8-B](../research/R8-B.md), [EndpointTurn](contracts/EndpointTurn.lean)
checks the common virial sample, exterior norm and two turn arguments
under curvature bounds. Deriving the bounds and pricing the events
are paper steps.
For [R8-C](../research/R8-C.md), [OrderExchange](contracts/OrderExchange.lean)
checks the lifetime of a fixed coordinate ordering from the Cartesian
equations for a pair with a distant outsider or for all three bodies.
Selection of the two intervals and the arithmetic comparison are on paper.
For [R20k](../research/R20k.md), [RelativeLength](contracts/RelativeLength.lean)
checks the clock bound from the three radial projections and normalized
rate hypotheses. The polynomial lift, physical identification, coefficient
solver and bit costs are on paper.
For [R20l](../research/R20l.md), [PerimeterClock](contracts/PerimeterClock.lean)
checks the two-ended dilation and spin bound and the logarithmic
clock estimate from radial identities and the Sundman inequality.
The normalized spatial lift, series algorithm and bit costs are on paper.
For [R32](../research/R32.md), [DelayTransport](contracts/DelayTransport.lean)
checks the nonlinear sign bound, balanced copies, calendar margin,
phase error, threshold, reversible bit update and reuse of single-bit effects. The physical
expansion and complexity transfer are paper dependencies.
For [R32-A](../research/R32-A.md), [GramNormal](contracts/GramNormal.lean)
checks the moment curvature, adjoint frame, frozen normal coordinates, decomposition
and forced lift of Gram errors. Conditioning, widths and the prediction
argument are on paper.
For [R32-B](../research/R32-B.md), [ReturnReuse](contracts/ReturnReuse.lean)
checks the rational triangle, Newtonian rotation, the tidal bound,
the marked iteration disk and Taylor tail,
linear substitution powers and the cut identity. Discovery, jet
construction, width and bit costs are paper arguments.
It checks [ShiftWidth](contracts/ShiftWidth.lean): polynomial
binary distance readout from a joint state and a start/lag width lower
bound under a physical near-passage estimate. The application to the
external reduction and the analytic upper bound are on paper.
It checks [SectionClock](contracts/SectionClock.lean): a
one-step metric defect after changing speed, the conserved angular row,
vertical oscillator bounds, time shear and noisy-prefix endpoint error.
The reduced geometry and binary construction are on paper.
It checks [LunarGrid](contracts/LunarGrid.lean) from a positive
volume of stable physical reference graphs for any fixed positive rational
masses. It checks the centered inputs, a single machine, full-grid density,
Cartesian equations, joint error and cumulative cost. Existence of the
lunar family is on paper.
The suite also includes [BinaryClearance](contracts/BinaryClearance.lean):
the continuous-time tube tail, an inverse-square floor in both clocks,
two-probe clock comparison and the velocity division bound. For TB-198
it compares the limiting action coefficient with the quartic average
and checks the sign of the full scaled determinant. The volume
and speed inputs, regularized dynamics and prediction algorithm are on paper.
The [CellScale contract](contracts/CellScale.lean)
checks the inverse-mesh implication from Cartesian torus motion to the
ordinary signed orbit, independent complex restart balls, enlarged
learner zones and a common polynomial per duration. The suite also includes
`Grid`, [Returns](contracts/Returns.lean)
and [Endpoints](contracts/Endpoints.lean). The return contracts cover
ordered products, the finite mesh bound, signed physical acceptance
and termination of the separate rational endpoint search on tori.
They also require guarded squaring with bounded table sizes and the
analytic shear obstruction to replacing every run by one power.
The polynomial running-time target is open.
`Endpoints` requires the endpoint verifiers, including the algebraic
constraint check, to give existence, uniqueness and joint position/velocity
accuracy on the signed interval. For R16w it checks an interior signed
date on a different horizon's ladder and the `H⁻¹⁷` compensated response
from a complex drift bound. For R20f it also checks the executable
search against the Cartesian equations in both directions, including
the first passing trial and accuracy for one motion at every precision.
For R20h the same signed output is required with one stop and one
polynomial bounding the sum of binary table lengths over all levels and
attempts through that stop, for every precision on a fixed ordinary query.
[Direct](contracts/Direct.lean) checks actual TM2 time for R20i, all
reachable terminal configurations, joint physical accuracy at every
precision, the R16k geometric regime on the supplied query and the
two implications between short runs and early block
success. The [KAM suite](contracts/VerifiedGrid.lean) requires the
same machine to meet the long-date grid bound. Its closed `Inverse.checked`
contract tests the full mesh, signed inverse-mesh horizon `2^(B−b₀)`,
real-time confinement and clearance, Cartesian accuracy, centered input,
first success and cumulative cost. `Inverse.ordinary` requires that
horizon on the ordinary-domain machine too.
[ClosedCells](contracts/ClosedCells.lean) checks the common `2^129`
launch domain, trained signed setup and ordinary bounds at every real
address on the inverse-mesh grid. `Closed.checked` takes the collected
estimates transfer and two binary bodies explicitly, then requires a
single first hit before all real addresses and dates, joint error,
cumulative training and storage charges, and exact priced readout.
[CellDegree](contracts/CellDegree.lean) checks the unconditional signed
degree lower bound on a globally ordinary similarity arc strictly inside
each selected cell. The same indices and offset must give whole-cell
training, ordinary bounds and the charged binary corner machine.
[FormatRows](contracts/FormatRows.lean) fixes `0 < μ < 1/3` and the
paid rows before counting zeros of any nonzero complex polynomial.
Its growing-size test takes the contact and projection estimates and
properness of the all-jet images explicitly. Compilation of R28 formats
and the generic exclusion for these masses are separate dependencies.
[RotationGrid](contracts/RotationGrid.lean) checks the transfer from
R22's frequency bands, open-set tests, row bounds and proximity to
one subset for all horizons under the local prediction implication.
Its `scaledGrid` contract replaces the frequency bands with R22a's
mixed overlap, first moments and two-match bounds, and checks the
transfer at the `3/2` exponent.
`shiftedGrid` checks R22c's `188/125` transfer with the three-length
tail, coarse fourth moments, disjoint cluster balls and individual
row-pair estimates. The geometric bounds are on paper.
[StripGrid](contracts/StripGrid.lean) checks the capped strip charge
and the `9/5` transfer at `m=6` from finite-cutoff sampling, a coarse
moment, widened strip estimates, row support and the local implication.
The KAM chart, physical comparison and long-horizon costs are on paper.
[Spectrum](contracts/Spectrum.lean) checks R22b's shared-rank
inequality from finite spectral models, including repeated rounded
bins and arbitrary complex fits. The grid bound on the sum of
squared bin counts is on paper.
For R17a, `competing` tests the finite two-library bound after offset
averaging. Newtonian row selection and the tensor correlation price
for the two displayed pairings are explicit paper inputs.
For [R17a-label](../research/R17a-label.md), [RowLabel](contracts/RowLabel.lean)
checks an independent sign recursion with perturbed windows and rotations,
the depth marker and inverse rounding for positions and velocities.
The endpoint queries, uniform filter, grid and table transfer are on paper.
For [R17a-short](../research/R17a-short.md), [ShortLabel](contracts/ShortLabel.lean)
checks box attenuation and an independent half-bin reader from the
two filtered values, including phase rounding. The physical spectrum,
sample-to-filter estimates and short-query cost are paper inputs.
For [R17a-fixed](../research/R17a-fixed.md), [FixedLabel](contracts/FixedLabel.lean)
derives a uniform stencil bound on a compact two-copy domain, checks
the output budget with fresh representatives and tests the separated
free-flight kernel. Physical specialization, effective fitting, exact
algebraic recovery and the chart argument are on paper.
For [R17a-sharp](../research/R17a-sharp.md), [SharpLabel](contracts/SharpLabel.lean)
checks the finite seminorm bound, shared-carrier induction and exact
integer readout from localized changes. Closedness of the smooth ideal,
the analytic filter comparison, trial tests and bit costs are on paper.
For [R17a-count](../research/R17a-count.md), [LabelCount](contracts/LabelCount.lean)
checks compact normalized separation and the finite packing obstruction
including launch rounding. `python3 scripts/label_rank.py` reproduces
the two exact modular calculations in §3 (also in manual regression).
The incidence, physical specialization and volume arguments are on paper.
For [R17a-adapt](../research/R17a-adapt.md), [AdaptiveLabel](contracts/AdaptiveLabel.lean)
checks invariant shifts, compact margins through two noisy decisions
and a schedule-dependent word count. The dimension arguments, rational
policy construction, physical specialization and cost are on paper.
For R17b it tests the clipped two-moment decoder, signed matched
factorization and adjoint argument from derivative integrals. Obtaining
and enclosing those integrals and producing a passing spectrum remain
paper arguments. For R17c the contract specifies the preconditioned
iteration and its Taylor readout independently and counts sums of rates.
The physical disk estimates, discovery and bit bounds are on paper.
For TB-176 [PhaseAmplitude](contracts/PhaseAmplitude.lean) checks the
finite five-label gap implication, alternative primitive at any signed
rate and date, horizon charge, coefficient weights and shared truncation.
The search, full polynomial compiler and grid transfer remain on paper.
For TB-173 it checks the weak-line estimate, a collected row at arbitrary
real cell addresses and signed dates with five address-dependent rates,
and the inverse test from two differential defects and the initial
pairing. It also checks the guarded primitive against the signed integral
and bounds its difference from the zero-rate value. Common-label
discovery and the physical cell theorem are on paper.
[Lambert](contracts/Lambert.lean) tests R23's obstruction in Cartesian
positions and mass-weighted velocities against `Review.newton`'s equations.
It passes the physical short-arc jets and the complex slice comparison as
explicit premises. The rational determinant, two continuations, rigid
directions and vanishing of both sets of side rates are checked in Lean.
[Synchronized](contracts/Synchronized.lean) checks R24's exclusion of
exponential clocks from local factorization data and independence of
products of launch, first state, doubled state and date functions.
The constants tests on independent products, the Newtonian infinity
chart and the identification with Taylor germs are on paper.
[ScalarJet](contracts/ScalarJet.lean) checks R25's free-flight kernel
from cubic numerator coefficients and spin variations, and the
variable-axis and spin-sign implications. Rank persistence, the
moving-place analysis and global branch count are paper proofs.
[ImplicitGate](contracts/ImplicitGate.lean) checks R26's traceless
jet generation, nonvanishing under deformation, constant correction
and independent-row bound from the differentiated implicit equations.
The Newtonian lower bound, passage to generic launch and assembly
of the equations are on paper.
[ReturnIdentity](contracts/ReturnIdentity.lean) checks R27's two
homological equations, matrix alternation and a separating word for
every width under the leading Witt bracket rule, including the
descending-chain correction for bounded codimension. Analytic return,
Galois comparison and recentering are on paper.
[ScalarGate](contracts/ScalarGate.lean) checks R28's nilpotent transport,
particular solution in a common constant field, scalar identity and
nonzero Poisson word at every width and scale. The substitution group,
physical realization and joint mass/launch transfer are paper arguments.
[PlanetaryReturn](contracts/PlanetaryReturn.lean) checks the parametric
homological equations, opposite shears, physical angle derivative and
finite-order nonresonance. The scaled eigenvalue and cubic limits are
explicit inputs to persistence. [FormatRows](contracts/FormatRows.lean)
requires the slope and frequency bounds at the same rational mass as
the charged machine. The physical holonomy and generic exclusion are
on paper.
[EightSuspension](contracts/EightSuspension.lean) checks the simultaneous
physical-time and angle change, nonperiodicity from finite fibres, and
selection of one launch budget and grid fraction from positive section
slices. The return tori, compact cover, change of measure and both local
cost implications in R16-eight are paper inputs.
For [R16-tilt](../research/R16-tilt.md) the same contract checks the
pole signs and block determinants, mixed coefficients from two
invariances, the quartic derivative and the spatial `(2,6,4)` slice
transfer. `python3 scripts/eight_match.py` (Python 3.10+) separately
checks the twelve shooting coordinates against interior targets in
the Kapela–Simó archive using the published Maissouradze contraction.
It uses integer intervals. The two external computations, reduction
and KAM argument are outside Lean.
[MassSplit](contracts/MassSplit.lean) checks the restricted-edge
physical split obstruction and simultaneous exclusion for countably
many finite code books. Physical projection, parameter derivatives,
sheet estimates, grid transfer and prediction are paper arguments.
[EulerBatch](contracts/EulerBatch.lean) checks the transverse frequency
gap and the joint bound for noisy signs in [R15-C](../research/R15-C.md).
The spatial reduction, mixed solution, list algorithm and complexity
consequence are on paper.
[SaddleEnds](contracts/SaddleEnds.lean) checks exponential localization
and launch width from the differential inequalities for actual
differences, the normalized inverse, absolute data ambiguity,
exit log and subdate identity.
The Newtonian bounds, mixed existence and list cost are on paper.
[SaddleBand](contracts/SaddleBand.lean) checks the launch flag with
drift, outgoing-face timing error, thickened product area and mean
cost transfer. Normalization, the physical chart, cycle computation,
grid transfer and the two individual cost bounds are on paper.
[SexticExchange](contracts/SexticExchange.lean) checks the final
modular determinant, invariance, survival on the split plane, cone
growth and a necessary variational bound for an approximate adjoint.
The [degree-six jet](../research/r17g.py) is external. Its identification,
mass transfer, shooting and physical growth estimates are on paper.
[ResonanceLayer](contracts/ResonanceLayer.lean) checks the restricted
signs and interior cancellation, scaled product constraint, regular
energy test, substitution budget and periodic shear. Transfer to
positive masses, normal forms, cycle recovery and costs are on paper.
[TriangleSpectrum](contracts/TriangleSpectrum.lean) checks the mass
conic, two-axis cancellation, restricted frequency shift from the
forced equations, fast and slow gradient multipliers, and the scalar
Hamilton–Jacobi induction. The monodromy argument, positive-mass
continuation, analytic construction and cost are on paper.
[KickWindow](contracts/KickWindow.lean) checks the isosceles energy
shell, rotation defect, slow-time bounds from opposite mode equations,
exact low jets from a degree bound on discarded terms, rounded matrix
ladder and arbitrary joins. The normal coordinates and application to
the Newtonian monomial rows are on paper.
For R20a-drift it also checks confinement between iterates,
phase transport, the quartic angle from the reduced action estimates,
integer clock misses and the whole-shell degree implication.
The invariant curve argument is a paper dependency.
For R17d it checks the acceleration coefficients, cubic-start budget,
nilpotent shear, inverse residual and the primitive of the nonzero
clock labels. Constructing the normal jet, the physical application
of the R17c disk test and the bit bound are paper arguments.
[TidalClock](contracts/TidalClock.lean) requires the finite-launch phase
coefficient from scalar differential inequalities, including the two
oscillating moments. For returns it also checks the mode estimate with
instantaneous rates, spin recovery from conserved quantities and the
two-clock phase estimate. For R7-spatial it checks the phase shear
from fractional action error, weighted stability and the nonradial
bound from angular momentum. For R7-lock it checks the complex paired
inverse with two derivatives gained and a unique solution on the
explicit disk from large-ball holomorphy, a bound and a vanishing
first jet. For R7-burrau it checks the physical-time weight of the
projected quadrupole, cancellation of the oscillating moment in the
energy bound, scalar mean residual and cubic radius estimate through
unit eccentricity. Newtonian estimates and the
time-72 numerical handoff remain outside these contracts.
[ReturnGrid](contracts/ReturnGrid.lean) checks corrected transport, the
short return offset and the noisy distance band of [R15-B](../research/R15-B.md).
The physical error estimates and interval reduction are on paper.
[KickClock](contracts/KickClock.lean) checks the two oscillator
corrections, action freezing, signed angular shift and rounded join
at arbitrary shared states. The energy and force bounds are on paper.
[SplitClock](contracts/SplitClock.lean) requires action drift and
phase error from the two local skew equations, and a rounded join
whose second rotation uses the midpoint actions. The force remainders
and physical readout are on paper.
[Rigidity](contracts/Rigidity.lean)
requires one earlier date for all 18 coordinates and tangent probes
under the stated filling, remainder and growth budgets. It also
checks the signed physical translation law from a constrained
forward-orbit bound and an explicit mesh rate.
[FixedLaunch](contracts/FixedLaunch.lean) checks the additional one-cell
geometry needed for common polynomial fits and a single binary machine
with signed Cartesian output, including free center drift. It also
checks both R16l hypotheses without visits: one-step rows on real
arguments or local sheet values with static tangent and momentum data.
`RealInput` tests R16m from real analytic germs and qualitative density:
the derivative rank is required only at launch, and the isotropy and
momentum identities only on its germ. Both the common polynomial and
the signed machine are checked from those inputs.
`OneDisk` tests R16n from a compact invariant enclosure, one injective
disk and finitely many bounded-lag translation formulas. It checks the
converse from R16m, the consecutive-visit equivalence, the shared
polynomial and the timed inertial answer.
`VariationInput` tests R16o from first derivatives at launch in a
five-dimensional chart. It checks both growth with quantitative visits
and bounded transport with qualitative density, through the finite
rules, shared fit and signed machine.
`StateInput` tests R16p on actual visits, with an analytic relation for
doubled indices and four simultaneous first-order limits. It allows
the cofactor equations themselves to supply the static cut, checks
equivalence with R16o and requires both prediction conclusions.
`RowInput` tests R16q from a one-cell identity at visits and eventual
joint rank, or from velocity transport with R16o's growth alternatives.
It checks the state tests, minimality on the rank branch, the finite
rules, the shared polynomial and the timed inertial answer.
`ShiftInput` checks both routes without ambient closedness, and
R16r's alternative via pointwise state limits at fixed visits. It
requires equivalence with the R16p state test under a rotation and
controlled paths, finite rules, a shared fit and timed prediction.
`WindowInput` tests R16s from independent bounded holomorphic fits
on finite visit prefixes, five one-sided secants and minimality or
the transport alternatives. It checks the exact analytic histories,
pointwise shift law, additive chart, finite rules and both outputs.
`MomentInput` checks R16t's signed sums with a finite cutoff in
degree, visit and lag. It requires equivalence up to fixed observation
scale with the analytic histories, and both prediction conclusions.
`ProbeInput` checks R16u from only three projected launch variations
at nearby visits. It requires the analytic frame, an all-lag bound on
carrier velocities, a common fit and the signed machine with qualitative
minimality and short paths based only at launch.
`ThreeInput` checks R16v with no path assumption. It requires one
complex disk for all decoded iterates, derived short paths and both
prediction conclusions. With adapted secants fixed it also checks
that the cut plus three tests is equivalent to analytic history.
[Discovery](contracts/Discovery.lean)
requires the R20a recursive call and Boolean query bounds, acceptance
from geometric margins and first success with classical tests exactly
on the signed ordinary domain. It also requires one record for a two-sided
neighbourhood of every ordinary rational launch at any requested depth,
one polynomial for the serialized singleton-launch records under the
geometric promise, and the retained log bound through first capped success.
The same contract checks compilation of the adaptive real questions,
uniform conditional solver and checker charges, and the signed result
through failed slots. A hit requires only checker correctness.
`IntegerSigns` independently interprets the three-state formula language,
checks the two reductions, denominator and atom-length bounds, and requires
the physical domain and answer from a single sign oracle. It checks
the collected jet's factorial denominator, both full encoded lengths,
the price through failed trials and the public-budget bound on grid
communication, including the final check. It also recovers elimination
parameters and requires success but superpolynomial counter growth
under fixed-date rescaling. `LaunchCost` tests the sequential TM2
lower bound, rational distance-gap readout, and the separate block
machine's first acceptance, bit time and cumulative lengths under
one admissible scale in the original query length. The fixed-mass
`shortest_separation` contract checks the one-stage record, positive
date, actual combined length, unrestricted minimum and existence of
a passing trial despite the exponential first-index lower bound.
`one_stage` requires an executable query-only program, its exact
weak safety threshold, equivalence with arbitrary one-stage records,
physical correctness and linear expanded size. `first_cell` requires
that program to recover the first cell at any precision for every
passing record of arbitrary depth. `one_stage_machine` requires one
polynomial-time binary machine emitting the full expanded record or
a correct rejection, and a bound on the sum of stack lengths at
every reachable configuration.
`one_bit` compares the unrestricted shortest lengths for the exact
flow ball and the jet test. `middle_room` checks inclusion of graph
balls at every level for every admitted start. `disturbances` requires actual signed
cells, domain membership, room and terminal accuracy for arbitrary
valid perturbations after each cell at a scale set by record length.
`dictionary` recovers all levels and a rational answer from an
ungrouped vocabulary of signs, with inclusion in every compatible
passing ladder. `dictionary_price` bounds calls, tape width and
the expanded result even for unsuccessful trials.
`vocabulary` also recovers the radius and chooses order and depth.
`vocabulary_size` relates the dictionary to the unrestricted minimum;
`vocabulary_price` charges the complete prefix of decision requests,
including retries, without a truthful-answer assumption for cost.
`weak_signs` and `weak_wire` check the polynomial pattern bound in
arbitrary dimension and on the actual 42-coordinate wire. `first_prefix`
bounds the first accepting cap, decision calls, message and output
lengths without a row-count assumption. `prefix_source` recovers the
cover and numerical bounds from any hit on the same list sequence.
`from_separators` requires a query-only prefix with a polynomial
decision bound from pointwise real polynomial separation, with no
supplied sign list. `joint_buffer` requires simultaneous metric
thickening of every premise from an arbitrary passing record, with
linear bit bounds relative to the unrestricted minimum and explicit
quadratic separators. `buffer_scan` checks first acceptance at the
resulting exponential cap. `hull_local` requires both the prescribed depth
and the unrestricted prefix to succeed on a signed interval.
`relative` fixes the equation family before considering any table
at the specified signed step. It checks the round and rank bounds,
equivalence with arbitrary bounded-degree cofactor families, and
physical soundness through the three-state integer formula.
`one_family` requires the same equations for all nonzero signed dates,
precisions and depths. `relative_domain` requires ordinary-domain
completeness for every pair of degree caps.
`short_mask` checks the encoded constraint on all three states against
every short row of the full space. `relative_search` spells out the hidden cofactor law, generator
heights, relative rules and pointwise separation. It requires polynomial
decision and guard lengths through first acceptance, the guarded
integer check, full invariant support and physical prediction.
`relative_local` checks nonvacuity on a signed interval.
`four_features` fixes the eccentric clock, the four polynomial slots,
the depth, the radius, the order and the answer budget. It requires
acceptance and physical prediction from the leaf and one-cell law
without supplying a long-time answer or higher links.
`ellipse_trial` specializes this to fixed masses and launch, leaving
the algebraic coverage premise. `ellipse_replay` goes directly from
local rounding bounds and one scalar residual to the signed Newtonian
motion and joint error, without the guard or a decision oracle.
`seed_prediction` requires only evaluated launch zeros and polynomial
recurrences before checking a table with the seeds alone. `seed_kernel`
adds finite span coverage and requires all-order kernel equality and
table equivalence for arbitrary finite formal identity lists.
The foundation [EulerOrder](contracts/EulerOrder.lean) contract fixes
the exact rational launch, integer dates and precision 88. It requires
existence, an order bound for every passing record, and superpolynomial
growth of the minimum wire length in binary query length.
It also bounds every passing block proof and requires the combined
R20i machine to halt on every such input while taking at least
`((n−13)/18)²` steps for integer dates `n ≥ 13`.
For the same input at all precisions it checks the quadratic binary
length of the rational rotation table, closure on arbitrary unit
triples and joint physical accuracy for every accepted table.
The KAM suite
[supplies the actual R16c proof](contracts/VerifiedGrid.lean) to `Grid.target`.
The main [ProbeArea contract](contracts/ProbeArea.lean) tests recovery
of a mixed derivative from four independent noisy samples, including a
nonzero bilinear instance. `signed_mixed` checks the complete physical
readout from rational signs and `actual_mixed` requires one passing
certificate and a nonzero readout for both signs near every ordinary
rational launch, at arbitrary precision and depth. `affine_domain`
and `affine_all_bits` check R19h's executable program for arbitrary
affine changes of all positions and velocities. They require the exact
signed domain and a single physical map for every precision.
The optional external PaperLib proof remains source-scanned only by default.

**Protecting a new result.** Put an independent statement in `contracts/`
and add its module to `SUITES` in `audit_lean.py`. Spell out the physical
conclusion and quantifier order, and apply the exported theorem. A closed
result must not acquire a new hypothesis. For a conditional result keep
the missing input explicit and check a nonvacuous instance when available.
Review changes to contracts separately from proof refactors. Git hooks are
local; they cannot verify a paper argument or detect every change in meaning
behind an imported definition.

## Manual audit

Run `audit_lean.py` **in the checkout being evaluated**. The script and
reference statements can live in a separate checkout. For example, set
`AUDIT="$PWD/scripts/audit_lean.py"` here before changing directories.
Use a fixed revision rather than a worktree being edited during a build.

```sh
# Core motion and maximal interval, including older revisions.
python3 "$AUDIT" --review core.jsonl --claims core

# Main. For the optional PaperLib proof, set
# PAPER_PATH as in ../research/proof-reuse.md and include --extra as below.
LEAN_PATH="$PAPER_PATH" python3 "$AUDIT" --extra CheckPaperLib.lean --review main.jsonl --claims main

# From foundation/ at the same revision, with the pinned submodule initialized.
python3 "$AUDIT" --review foundation.jsonl --claims foundation

# Spatial KAM and the closed prediction theorem after sh kam/fetch.sh.
python3 "$AUDIT" --lakefile lakefile.kam.toml --root kam --review kam.jsonl --claims kam

# Inspect the grid specification without building the optional KAM proof.
python3 "$AUDIT" --review grid.jsonl --claims grid
```

The main command also works without `LEAN_PATH` and `--extra` if the
PaperLib file is to receive only the source scan. The foundation and KAM
builds have separate module paths. Do not combine their totals with those
of overlapping branches. For each run use a fresh output path: the report
is written only after the checks finish.

## What fails the command

* Suspicious source tokens, including suppressed `warn.sorry`, fail the
  conservative text scan. Comments may also trigger it. This includes
  anonymous examples that may disappear after elaboration.
* Lean checks the transitive axioms of **every compiled declaration** in
  the selected modules (including private declarations), plus the selected
  contract modules. Any project axiom or dependency outside `propext`,
  `Classical.choice` and `Quot.sound` fails.
* `--claims` compiles the named suite with warnings treated as errors.
  Each file in [contracts](contracts/) states a specific obligation in
  Lean. A missing dependency or a proof that no longer establishes the
  obligation fails the run. Keep these reference statements independent
  when changing definitions in the implementation.

## What requires review

`--review` writes one JSON object per theorem, sorted by module and name.
[Review.lean](Review.lean) inspects elaborated types. It looks for direct
repetitions of the conclusion, conjuncts, contradictory premises, strict
self-comparisons and trivial conclusions. It also unfolds one layer of
named predicates and checks direct proof fields of structure arguments.
`premises` counts proposition-valued binders, not assumptions embedded in
data. For example, an `Algorithm` argument carries an `implements` proof.
Inspect `proof_fields` and the original definitions, including inherited
fields, before calling a result unconditional.

```sh
jq -r 'select(.flags != []) | [.name, .flags, .statement]' main.jsonl
jq 'select(.name | endswith("BlockCheck.sound"))' main.jsonl
git diff --no-index old.jsonl new.jsonl
```

`REVIEW` is advisory. Some perfectly valid lemmas prove contradictions
or extract a field. Conversely, absence of flags cannot establish that
premises are consistent. The inventory is pretty-printed, not a canonical
representation of proof terms. Changes behind the same named predicate
can leave a statement unchanged. The independent contracts check selected
consequences; they are not an exhaustive comparison with the manuscripts.

## Reviewed snapshots, 18 December 2026

| Revision and scope | Theorem declarations | Flagged |
|---|---:|---:|
| `d253180` root, including PaperLib | 5,675 | 16 |
| `d253180` foundation, including escape window | 833 | 0 |
| `05f59aa` additional ApsidalBudget module | 11 | 0 |
| `a7f7249` spatial KAM modules and Check | 679 | 0 |
| `57d14ed` integration root, excluding optional PaperLib | 5,992 | 16 |
| `57d14ed` optional bridge with `dd942a8` spatial modules | 407 | 0 |

The same 16 names recur on the integration branch. Ten are reflexive
equalities generated for simplification, arithmetic or encoding. One
extracts continuity from a conjunction (`Arrays.residual`); one extracts
`Fin.isLt` (`Book.time`). Four prove impossible branches: two `0 < 0`
cases (`Rows.read`, `Rows.drift`), `i ≤ x` together with `x < i`
(`Search.reaches`), and an out-of-range `Fin` index (`Book.time`).
None is a main theorem assuming the result it advertises.

### Findings by claim

* [Newton](contracts/Newton.lean) checks equivalence to three-dimensional
  Cartesian equations with positive masses, distinct positions, ordinary
  time derivatives, and the sum over the other two bodies at `G = 1`.
  [Ordinary](contracts/Ordinary.lean) checks the whole-curve ticket in
  both directions and a positive time neighborhood at every valid launch.
* [Certificate](contracts/Certificate.lean) derives existence, uniqueness
  on the signed closed segment and the joint Euclidean error bound on nine
  positions and nine velocities from the checker return alone. It checks
  nonzero dates of both signs for every valid rational launch at every
  precision, including an explicit unequal-mass spatial example. The time
  may shrink with precision. The separate search bound assumes `Promised`.
* [Machine](contracts/Machine.lean) supplies an actual caller for the
  polynomial checker subroutine, removing the possibility of an impossible
  linking premise. The input is the query and **generated** candidate;
  the bound is in the length of the generating data. The one-machine
  construction still takes `Trial.Columns` and the analytic promise.
* [Spectrum](contracts/Spectrum.lean) instantiates the finite bound for
  arbitrarily many separated unit-amplitude signals and exhibits an exact
  dictionary. These signals do not prove the Newtonian population argument.
* [Exit](contracts/Exit.lean) checks that acceptance yields a last visit
  of the actual three-pair diameter, a bounded pair and a receding third
  body. `Delay.delay` supplies a different existence result. No witness
  that `Window.check` returns true was established by this audit.
* [Planetary](contracts/Planetary.lean) instantiates the spatial chart at
  zero eccentricity and inclination for arbitrary longitudes. The positive
  volume result still requires `Normalization`, including torsion and
  potential-jet conditions. The rational parameter is a mass.
* [Grid](contracts/Grid.lean) checks that distinct grid launches encode
  distinctly and that the **proposed** `R16c` would give one machine and
  polynomial before the grid depth, a fixed positive fraction, and one
  motion per launch before all signed rational dates through `2^⌊B/5⌋`
  and all precisions. It assumes `R16c` to inspect its meaning. It does
  not prove `R16c` or the longer paper horizon.

Negative controls on temporary copies: Lean rejected reversing the
force, dropping the velocity contribution to the norm, and enlarging the
grid horizon to `2^B`. The inventory flagged direct and packaged assumptions,
opposite hypotheses, a false premise, and a predicate defined as `True`.
