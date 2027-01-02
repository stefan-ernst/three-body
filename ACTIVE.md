# Direct prediction: working set

**Goal (TB-1).** For every positive mass triple, distinct initial
positions and arbitrary velocities in three dimensions, recover the
exact state at any signed physical time in the maximal ordinary interval
containing launch. Seek a representation that can be evaluated efficiently
without reconstructing the intervening orbit. Treat positions at binary
contact and triple collision separately.

## The open question for TB-1

**Can one algorithm predict all 18 coordinates directly from launch
at every ordinary date, with cost polynomial in the input length and
requested precision?**

For the bit-cost question, take explicit rational masses, positions,
velocities and signed physical date `T` of total binary length `L`.
Require joint error at most `2⁻ᵖ`. One polynomial in `L+p` must cover
setup, discovery, failures, evaluation and verification on **every**
ordinary query. For `T = 2^b`, the date costs `b+1` binary digits.
No orbit data, return pattern or growth bound is supplied.

[R20i](research/R20i.md) already proves general rational prediction in
Lean. Its polynomial in `p` can depend on the launch **and date**.
The missing step is a uniform cost bound for a direct evaluator, or
an obstruction to such a bound under the same input contract.
Compare the [conditional rational hardness result](research/R15-A.md);
the [computable-real result](research/R31-A.md) uses different inputs.

**Priority · TB-255 · Can denominators vary with the coefficient index?**
[R33](research/R33.md) gives a paper discovery cost `poly_M(Q+R)`
for a fixed implementation of the launch-coefficient method. Here
`R` measures binary matrix ranks of one calculation, including
scratch digits; `Q` counts input, precision, terminal gap bits and
log clock duration. Local rules give the first wrong bit of a
compressed guess. [Lean](scripts/contracts/DigitalTrace.lean)
checks the first-defect and rank arguments. [TB-250](research/R33-A.md)
shows that exposing a single launch fraction at working precision
can already force exponential rank. [TB-251](research/R33-B.md)
keeps launch ratios exact and charges rational ranks of stored
words and control. [Lean](scripts/contracts/WordCarry.lean) checks
the carry reduction. A normalized product can have exponential
rank even for low-rank factors. [TB-252](research/R33-C.md)
decides single signs on raw columns and certifies all coefficient
solves by one squared residual bound. [Lean](scripts/contracts/ColumnSign.lean)
checks the key inequalities. [TB-253](research/R33-D.md) checks
a joint backward certificate without exposing the binomial tables.
[TB-254](research/R33-E.md) shows that every common-denominator
proposal can require exponential width, even for a position
coordinate. [TB-255](research/R33-E.md#5-what-must-change) asks
if entrywise division can avoid the obstruction while preserving
verification. Keep TB-247 open as a separate
obstruction to methods requiring a common answer on nearby launches.

**TB-248 · Can one large derivative force a different answer?**
[R31-D](research/R31-D.md) gives a sufficient growth threshold on
paper. The failed reading can be at an earlier short rational date.
On the good part of a rational grid even the full physical derivative
works, with no interior pair gap charge. The [growth test at actual
rational launches](research/R31-D.md#7-what-would-decide-tb-247-negatively)
remains open in TB-247. [Lean](scripts/contracts/PrefixStrip.lean)
checks the analytic estimate and finite reductions.

**TB-247 · Which nearby starts must give the same answer?**
[R31-C](research/R31-C.md) reduces the required stability to a smooth
local set at every rational launch. In dimension one only time shifts
remain. On a rational grid with `H` choices per coordinate, equations
through degree `D` leave the whole local energy and spin level except
at a fraction at most `C(1+D)¹⁶/H`, simultaneously for all dates.
The [physical separation test](research/R31-C.md#5-the-rational-test-that-remains)
on actual rational launches is open. [Lean](scripts/contracts/GermGrid.lean)
checks finite parts of these paper reductions.

**TB-246 · One route through the clock comparisons.**
[R31-B](research/R31-B.md) carries the mean physical rate between
two regularized states. On paper, one compatible path of weak prices
of size `W` suffices for `poly(Q+W)` discovery and prediction, with
`Q=1+L+p+⌈g⌉+⌈log₂(1+S)⌉` and `S` the R20m duration. No path is
supplied. At nonzero spin `log(1+S)=O(1+L)`. A uniform bound on `W`
remains open. [TB-247](research/R31-C.md)
asks whether polynomially many degrees of exact equations at a
rational launch suffice to exclude nearby starts with different
answers. This is necessary for small prices, not known sufficient.
[Lean checks](scripts/contracts/MeanTransfer.lean) cover finite steps.

**TB-245 · [Decision and obstruction map](research/TB-245.md).**
Keep the exact representation and the cost bounds below. No uniform
fast predictor or general impossibility theorem is established. The
next test is to bypass many turns at the exact rational point, bound
the remaining size losses, or exclude a specified method under this
input contract.

**TB-240 · Paying for turns without binary clearance.**
[R20m](research/R20m.md) gives a direct paper bound
`poly(L+p+1+g+Z+N)` on every promised query. Here `g` counts final
inverse-gap bits, `Z` is logarithmic total compression and `N` counts
fixed changes of edge direction. This replaces R20l's large mass and
energy scales by `N`. At nonzero spin the integer sign now costs
`poly(L+1+N)`. No turn dates or intervening gap floor are supplied.
[Lean checks](scripts/contracts/TurnBudget.lean) cover pair
cancellations, rate integration and a degree obstruction for scalar
transport. Mixed endpoint prices and aligned history reuse remain open.

**TB-240 · The R20i machine cannot meet the uniform `poly(L+p)` bound.**
[R20j](research/R20j.md) shows that every short block certificate
necessarily tolerates nearby real launches, even on exact rational
input. For one fixed rational launch at integer date `N` and precision
88, the combined R20i machine needs `t` steps with `N ≤ 18√t + 13`.
The endpoint itself has a short proof. [Contract](scripts/contracts/EulerOrder.lean)
· [Comparison](PRIOR_WORK.md#tb-240--does-early-block-success-cover-the-ordinary-domain).

**TB-240 · A general upper bound in relative length.**
[R20k](research/R20k.md) gives one paper algorithm costing
`poly(L+p+1+V)` where `V` is the length traced by the three unit
directions and log gaps together. It computes from launch coefficients
without being given `V`. [Lean](scripts/contracts/RelativeLength.lean)
checks the clock estimate from radial projections and rate bounds.
The worst-case loss for a common answer on a launch ball is linear
in `V` bits. Skipping large `V` at the exact point remains open.

**TB-242 · Two necessary and jointly sufficient tests.**
[R8-A](research/R8-A.md) reduces the uniform question on paper to
integer launches at time one with body 0 initially at the origin.
Can the final inverse gaps need more than polynomially many bits?
Even with all final distances at least one, can we decide which
side of a plane body 0 reaches with unit margin? The second question
alone retains the external conditional hardness. The reduction uses
only the requested endpoint and one nearby inward date.

**TB-240 · What does an intervening near collision cost?**
[R20l](research/R20l.md) removes the smallest intervening pair gap
from the direct promise bound on paper. The integer sign costs at
most `2^O(L+1) poly(1+Z)`, where `Z` measures the logarithmic depth
of compression of the whole system. At nonzero angular momentum
this gives `2^O(L+1)`. [Lean](scripts/contracts/PerimeterClock.lean)
checks the radial estimates. The clock can cross binary contact,
so this method relies on the ordinary promise.

**TB-244 · Which short dates see a small gap?** [R8-C](research/R8-C.md)
reduces Size to the timing and depth of coordinate order exchanges
and the timing of the finite ordinary boundary. The event and endpoint
bit costs differ by at most linear input cost. This removes the
additional zero-spin test of [TB-243](research/R8-B.md) by changing
events. [Lean](scripts/contracts/OrderExchange.lean) bounds how long
the same bodies can remain extreme along each axis. Can a short rational
date lie exceptionally close to an exchange of an exceptionally close
pair, or to collision?

**Where the general argument stops.** [TB-239](research/R32-B.md)
can certify reuse when a short return passes its test. [TB-226](research/R30-I.md)
can learn a compressed history under width and growth assumptions.
Even a short normal guard need not give a short time-labelled
polynomial price ([TB-223](research/R20m.md#7-a-cost-of-the-scalar-conversion-even-on-the-exact-leaf)).
Can we certify the exact launch through many turns without
having to cover a whole ball of nearby starts? A negative result must
also address methods that exploit the exact rational input.

**Before pursuing a special case**, write the general proof step it
would establish or refute. Stop when that step is decided. If the
result only adds another family where a sufficient test works, return
to the general question.

## Results and open subproblems (reference)

**[Premise audit, TB-184–198](research/premise-audit.md).** TB-158
and TB-159 stand independently. [TB-198](research/R16-close-T.md)
repairs the collision limit on paper. Lean checks the determinant
algebra; R16-close still assumes the physical family.
The audit identifies the external and paper inputs for each extension.

The [public problem register](RESEARCH.md) includes the scalar route
[R1](research/R1.md): a differentiable expression for one Cartesian
component at one date. Its launch derivatives would reveal
the other two gravitational sources. [R2](research/R2.md) gives a
fixed-date identity and boundary condition for checking a candidate.
For a distance-only approach see [R3](research/R3.md).

**TB-239 · Can forces certify reuse at launch?**
[R32-B](research/R32-B.md) searches for a short return up to rotation
with a small shift and controlled gain on nearby starts. Passing gives
full-state prediction and the R32-A widths on paper. At one rational
state two mass splits have identical distance records but linear
versus exponential growth of perturbations. Can reuse be found when
no single short return works? [Lean](scripts/contracts/ReturnReuse.lean) ·
[Comparison](PRIOR_WORK.md#tb-239--finding-reuse-in-one-short-return).

**TB-238 · Is reusable relative geometry enough?**
[R32-A](research/R32-A.md) gives polynomial distance prediction on
paper under a fixed intrinsic growth bound if any five of the three
squared lengths and three reciprocals have polynomial width at each
cut and precision. A conserved normal pairing controls Gram errors
outside the physical states. Can we recover orientation too in space
and in a zero-spin plane? [Lean](scripts/contracts/GramNormal.lean) ·
[Comparison](PRIOR_WORK.md#tb-238--predicting-distances-without-learning-absolute-rotation).

**TB-237 · What does one physical time shift do to readable information?**
[R32](research/R32.md) shows, conditional on DAM and R29-G/H, that
early and late distance readings can display the same binary words,
each exactly once. Predicting which word follows which can be
PSPACE-hard even when only one bit can change and almost never does.
Can the forces certify a reusable law for the change without a known
Boolean layout? [Lean](scripts/contracts/DelayTransport.lean) ·
[Comparison](PRIOR_WORK.md#tb-237--information-in-common-physical-delays).

**TB-236 · What can change exponentially many times?**
[R30-clock-3](research/R30-clock-3.md) derives a restoring interaction
between two nearly radial planets with equal initial Kepler periods.
On paper the time between their close passages swings by a fixed
amount exponentially many times, with polynomial prediction. A
periodic leading response leaves a bounded phase error in scaled
coordinates. Can one also handle a large accumulated frequency change?
[Lean](scripts/contracts/ReturnSwing.lean) ·
[Comparison](PRIOR_WORK.md#tb-236--many-exchanges-of-physical-return-timing).

**TB-234, TB-235 · When is the time coordinate the obstacle?**
[R30-clock](research/R30-clock.md) transfers the R30-I promise solver
to a pair clock without knowing when to stop in that clock. On paper,
at fixed masses `(1/2,1/2,1)` even the physical velocity histories
can be wide while the retimed records are narrow.
[R30-clock-2](research/R30-clock-2.md) handles two drifting passage
sequences with one kinetic clock even when every pair choice fails.
The scaled cycle map has bounded total drift despite an angular
momentum change comparable to the initial value.
[Pair](scripts/contracts/PairClock.lean) ·
[Common](scripts/contracts/CommonClock.lean) ·
[Comparison](PRIOR_WORK.md#tb-235--one-clock-for-different-close-pairs).

**TB-92, TB-233 · Can one rational launch keep its clock?**
[R20a-return](research/R20a-return.md) recovers the reduced crossing
state from two successive physical durations on paper. Timing
oscillations persist. Are the accumulated errors about one slope
bounded for all signed indices? An analytic quasiperiodic sequence
of durations would suffice for fast launch-only prediction in
vertical phase, even without a divisor bound. [TB-232](research/R20a-annulus.md)
rules out a shared clock on nearby starts, even with a radial turn
correction. Its three cycles need not lie on the launch orbit closure.
[Lean contract](scripts/contracts/KickReturn.lean) ·
[Comparison](PRIOR_WORK.md#tb-92--physical-return-clocks-at-one-fixed-kick).

**TB-226 · Which phases can a certificate discard?** [R30-L](research/R30-L.md)
derives one narrow conserved form from separated spectral blocks
on polynomial slow time. It covers the full variation of R30-H
even though exact paired maps there are wide below a sharp panel
threshold. Can the argument survive a closing spectral gap or a
longer slow evolution without assuming narrow variations?
[Lean contract](scripts/contracts/HistoryPhase.lean) ·
[Comparison](PRIOR_WORK.md#tb-226--removing-the-phase-from-the-error-bound).

**TB-226 · Can a learner certify cancellation?** [R30-K](research/R30-K.md)
learns independent local bounds, transport between reflected dates
and a form at panel boundaries. The check covers the smooth reversible
sweeps in R30-J. For gravity, comparing the full paired map to
identity only covers rows already controlled by a free-fall clock.
Can a nonconstant comparison or a restriction to part of the variation
space cover every narrow orbit with moderate intrinsic growth?
[Lean contract](scripts/contracts/HistoryFold.lean) ·
[Comparison](PRIOR_WORK.md#tb-226--checking-both-halves-together).

**TB-226 · Can the learner certify its own error?** [R30-J](research/R30-J.md)
removes the supplied growth bound on paper if one conserved positive
quadratic form on physical variations is moderate, well conditioned
and narrow. The learner finds the initial matrix too. Two reversible
rotation laws defeat even a relaxed version for a polynomial Hamiltonian.
What rules this out in Newtonian motion, or bypasses the need for a form?
[Lean contract](scripts/contracts/HistoryMetric.lean) ·
[Comparison](PRIOR_WORK.md#tb-226--learning-a-growth-certificate).

**TB-226 · Learning one orbit without its variations.** [R30-I §7](research/R30-I.md#7-polynomial-time-on-a-fixed-size-promise)
gives a deterministic polynomial-time predictor on paper for narrow
centered state and inverse gaps with a fixed polynomial bound on
their log sizes and that of intrinsic transport. A shared prefix
fit charges failures to true blocks. One distance guess lasts until
the dimension increases.
[Lean contract](scripts/contracts/HistoryBranch.lean) ·
[Comparison](PRIOR_WORK.md#tb-226--locating-a-missing-central-block).

**TB-210 · A narrow orbit can have a wide response.** [R30-H](research/R30-H.md)
gives a paper counterexample for two equal planets at varying positive
rational masses. A small displacement excites an oscillation absent
from the central motion. A difference of squared distances detects
exponential width on the remaining many-turn rows. A scalar energy
controls growth, and exact symmetry still gives fast verified point
prediction on this family. TB-226 drops the symmetry requirement
for prediction on a fixed size promise.
[Lean contract](scripts/contracts/CoOrbital.lean) ·
[Comparison](PRIOR_WORK.md#tb-210--can-an-unseen-co-orbital-mode-sweep-through-many-frequencies).

**TB-221 · Where can a wide response hide?** [R30-E](research/R30-E.md)
shows on paper that on a narrow orbit with controlled growth, a wide
response requires many time blocks each with many changes of edge
direction at the same cut. Even the fast inverse-mesh family has
that geometry. [R30-H §5](research/R30-H.md#5-a-distance-test-on-the-remaining-rows)
exhibits the accumulation on a different family.
[Lean contract](scripts/contracts/ProjectedClock.lean) ·
[Comparison](PRIOR_WORK.md#tb-221--how-much-motion-fits-in-one-projected-order).

**TB-224 · Point prediction without finding the rates.** [R30-G](research/R30-G.md)
uses first launch derivatives of a five-torus model before winding
its phases. On paper, the chart and R30 learner give point answers
through `N²` for a positive fraction of each fine grid at fixed
`(1,μ,μ)`. The learner builds a compressed history from the query.
[TB-225](research/R30-G.md#7-from-values-to-derivative-profiles-in-lean)
checks the lag fits for the correction and its derivative.
[TB-241](research/R30-G.md#8-the-newtonian-recurrence-in-lean)
derives the `14j` weight bound from Newtonian seed rows and operator
identities in Lean. This leaves the general question above: how can
the endpoint cost be controlled without a supplied width guarantee?
[Lean contract](scripts/contracts/PointPrediction.lean) ·
[Comparison](PRIOR_WORK.md#tb-224--point-prediction-without-spectral-identification).

**TB-222 · One unknown for a whole stay.** [R15-C](research/R15-C.md)
gives direct spatial prediction near any circular Euler shape, up
to one unknown terminal scalar per direction, for small `(1+T)ρ²`
in spin units. On paper, the joint answer list rules out R15-A
in this regime unless `P=PSPACE`. Can repeated departures and
returns defeat this bound? [Lean contract](scripts/contracts/EulerBatch.lean) ·
[Comparison](PRIOR_WORK.md#tb-222--can-the-missing-spatial-direction-remember-the-marks).

**TB-220 · What can a pair transmit?** [R30-D](research/R30-D.md)
selects at most eight infinitesimal pair impulses from the launch.
Under the state conditions, short distance-response histories are
equivalent on paper to short tangent histories in the space of the
motion. Can these responses become wide on a narrow orbit with
controlled growth? In the nonzero-spin plane no extra reciprocal
is needed. [Lean contract](scripts/contracts/RadialTransport.lean) ·
[Comparison](PRIOR_WORK.md#tb-220--which-newtonian-responses-have-to-be-composed).

**TB-219 · Can the state record the selected returns?** [R15-B](research/R15-B.md)
implements the full ordered schedule with masses `(20/7,2/7,20/7)`.
On paper one rational launch per size gives NP-hard occurrence and
#P-hard visit counts in a moving window. Each individual date is
easy. A fixed-mass endpoint needs a dynamical response to the marks.
[Lean contract](scripts/contracts/ReturnGrid.lean) ·
[Comparison](PRIOR_WORK.md#tb-219--fixed-masses-for-the-schedule).

**TB-217 · Can the masses be fixed for one date?** [R15-A](research/R15-A.md)
uses one explicit rational launch per binary date length. On paper,
conditional on DAM and R29-G, all same-length TQBF inputs can be
read by varying only the integer observation date, at unit absolute
accuracy. Even the sign of one Cartesian coordinate suffices. The
mass ratio still grows with length. [R15](research/R15.md) asks for
one launch across all lengths. [Lean contract](scripts/contracts/EncounterAddress.lean) ·
[Comparison](PRIOR_WORK.md#tb-217--can-every-question-of-a-given-length-use-the-same-rational-orbit).

**TB-216 · What makes a long block easy to skip?** [R30-C](research/R30-C.md)
compares intervals on the same rational launch per size, at the same
precision and with identical net linear action. Under DAM and R29-G/H,
one common rule for combining successful branch choices gives fast
prediction; failure gives PSPACE-hardness with unrestricted wiring.
Can the interacting choices be found from return dynamics without
a compiler layout? [Lean contract](scripts/contracts/EncounterBlock.lean) ·
[Comparison](PRIOR_WORK.md#tb-216--reading-the-effect-of-a-whole-block).

**TB-215 · What changes with an explicit rational launch?** On paper,
using GMPS, [R31-A](research/R31-A.md) makes one distance at `Wk²`
EXPTIME-complete for a fixed recurrent polynomial-time computable real
launch. At every long signed date the [joint endpoint search](research/R31.md)
needs size at least linear in elapsed time even given all exact state
equations. Can this happen for explicit rational inputs whose length
is polynomial in date length? Rounding to linear precision spends
the lower bound. See also [R15](research/R15.md) for one fixed launch.
[Lean contract](scripts/contracts/ReturnClosure.lean) ·
[Comparison](PRIOR_WORK.md#tb-215--when-the-other-start-is-in-the-same-orbit-closure).

**TB-179 · Does any instability interval open?** [R20d-mirror](research/R20d-mirror.md)
uses the Newtonian reversal to express total unstable spin length
as a sum of squares on the [near-eight family](research/R20d-window.md).
The short-map symmetries allow opening. Does the force law make
one of the coefficients nonzero or force additional cancellations?
[Lean contract](scripts/contracts/TidalTilt.lean) ·
[Comparison](PRIOR_WORK.md#tb-179--a-curvature-test-on-a-bounded-variation).

**TB-176 · One scalar list for a closed cell.** [R17-cell-A](research/R17-cell-amplitudes.md)
removes frequency tests at readout through `|t|≤N²` on paper. Five
phase laws and polynomial amplitudes suffice across the cell at every
precision, conditional on the R17-cell seed. On the same cells the
R25a promise reduction applies through `N²/2`.
Can the seed itself be learned from one component's moments?
[Lean checks](scripts/contracts/PhaseAmplitude.lean) ·
[Comparison](PRIOR_WORK.md#tb-176--polynomial-amplitudes-through-resonances).

**TB-174 · Fixed samples of one component.** [R25a](research/R25a.md)
uses energy, spin and a fixed stencil of one light body's position
with error at most `2^−(p+C)` per reading
to recover all 18 entries at every signed inverse-mesh date on a
positive fraction of each fine grid. The paper reduction uses R25's
rational inverse (TB-177) and charges the scalar calls separately.
[Lean contract](scripts/contracts/ScalarSamples.lean) ·
[Comparison](PRIOR_WORK.md#tb-174--fixed-samples-of-one-light-body).

**TB-210 · One orbit or a neighborhood?** [R30-A](research/R30-A.md)
derives short witnesses for either side of a gapped prediction from
the orbit's aligned widths and size bounds. Nearby position histories
can supply the missing response widths. [R30-B](research/R30-B.md)
learns a single record if its early shifts suffice. On the R29-G
examples, identical response windows later diverge. Can a predictor
use the exact launch when the early shifts do not suffice?
[Secant](scripts/contracts/HistorySecant.lean) · [Delay](scripts/contracts/DelayFit.lean) ·
[Comparison](PRIOR_WORK.md#tb-210--what-an-orbit-alone-certifies).

**TB-205 · Discovering reusable stretches of motion.** [R30](research/R30.md)
gives a launch-only polynomial bit algorithm on paper when the orbit
and its first variations have polynomial aligned widths and polynomial
log size. It covers the R29 flyby even in physical time.
[Contracts](scripts/contracts/HistoryFit.lean) ·
[Comparison](PRIOR_WORK.md#tb-205--discovering-reusable-histories).

**TB-202 · Direct access to regular encounters.** [R29-H](research/R29-H.md)
recovers the schedule from the rational launch on paper. Under DAM
and R29-G, uniform prediction through the regular probe is equivalent
up to constant bit loss to estimating a projected matrix product in
the stated range. How fast can the visible component grow?
[Contracts](scripts/contracts/EncounterAudit.lean) ·
[Comparison](PRIOR_WORK.md#tb-202--recovering-the-regular-schedule).

**TB-200 · Hardness before the exceptional encounter.** [R29-G](research/R29-G.md)
finds an intermediate signal even when the completed formula is
always false. Under DAM and the paper estimates each nested gate
saves a bit at a prescribed date, then the leading effect cancels.
R29-H answers the follow-up about locating the unmatched kick.
[Contracts](scripts/contracts/EncounterAudit.lean) ·
[Comparison](PRIOR_WORK.md#tb-200--a-hard-prefix-inside-a-false-formula).

**TB-199 · Precision at every date.** [R29-F](research/R29-F.md)
gives separate thresholds for all three pair distances on the bounded
launch family, conditional on DAM and the paper estimates. Between
the all-date algorithm and one-date PSPACE-hardness bounds there is
at most one undecided binary precision per pair. Can we locate the
threshold before the exceptional impulse?
[Contracts](scripts/contracts/EncounterAudit.lean) ·
[Comparison](PRIOR_WORK.md#tb-199--uniform-distance-precision).

**TB-183 · One distance before the encounter.** [R29-E](research/R29-E.md)
uses the central field's effect on a velocity rotation. Under DAM's
estimates one predetermined date gives adjacent easy and PSPACE-hard
precisions on the same launch. The fine request becomes easy halfway
closer to alignment.
[Contract](scripts/contracts/EncounterAudit.lean) ·
[Comparison](PRIOR_WORK.md#tb-183--one-date-on-the-incoming-arc).

**TB-181 · Reading the response in physical distances.** [R29-D](research/R29-D.md)
recovers the bit from three predetermined dates before the encounter
using DAM's bounds. Coarser predictions are cheap throughout the horizon.
The minimum over a window has an adjacent-bit transition after rescaling.
[Contract](scripts/contracts/EncounterAudit.lean) ·
[Comparison](PRIOR_WORK.md#tb-181--recovering-a-gap-from-physical-distances).

**TB-178 · Schedule or accumulated response?** [R29-C](research/R29-C.md)
shows that the encounter schedule alone can force exponential rank.
Under the external estimates, one interior normalized gap is easy
at `7n−1` bits and reveals the truth bit at `7n`.
[Contract](scripts/contracts/EncounterAudit.lean) ·
[Comparison](PRIOR_WORK.md#tb-178--schedule-or-accumulated-response).

**TB-175 · Independent hardness audit.** [Two quantified examples](research/TB-175.md)
pass the nonlinear encounter rules with the allowed errors. The
[Lean checks](scripts/contracts/EncounterAudit.lean) include the Boolean
compiler and conditional readout. The physical reduction remains external.

**TB-169 · Distance at a start plus a delay.** [R29](research/R29.md)
derives polynomial shift width from the block hypotheses on paper.
Under Doron-Arad–Mossel (DAM) v1's estimates the fixed-date hard
construction needs exponential width already at the first pass,
as do fast flybys with the same masses. Can normalized
encounter gaps distinguish the computation from a single close pass?
[Lean contract](scripts/contracts/ShiftWidth.lean) ·
[Comparison](PRIOR_WORK.md#tb-169--reusing-one-orbit-across-time-shifts).

**TB-152 · Fixed physical time windows.** [R22d](research/R22d.md)
reaches `N^(−9/5)` proximity and signed `exp(c N^(3/10))` prediction
on paper at `m=6`, conditional on the R16-lunar hierarchy for each
positive rational mass triple. The proof charges fine resonance strips
to a coarser lattice average. Can
[R22d-V](research/R22d.md#6-proof-boundary-and-open-question) reach
`12/7` from volume alone? [Lean contract](scripts/contracts/StripGrid.lean) ·
[Comparison](PRIOR_WORK.md#tb-152--fixed-time-windows-and-thin-frequency-strips).

**TB-151 · Time shear.** [R16x](research/R16x.md) derives polynomial
endpoint cost on paper from one short transverse metric test and a
positive circle clock on a compact analytic Lagrangian carrier, with
the derivative and preservation bounds of §1. Physical (J)
then amounts to a polylog bound on one elapsed-time derivative.
Do polynomial variations alone suffice for a rational launch?
[Lean contract](scripts/contracts/SectionClock.lean) ·
[Comparison](PRIOR_WORK.md#tb-151--a-clock-on-the-rotation-quotient).

**TB-173 · Five frequencies for a closed cell.** [R17-cell](research/R17-cell.md)
reaches `|T|≤N²` on paper with one record for all addresses and
precisions on a positive fraction of a fixed `(1,μ,μ)` grid, assuming
the chart, normal form and paid seed search. The same cells have the
TB-159 lower bound.
[Lean estimates](scripts/contracts/Spectrum.lean) ·
[Comparison](PRIOR_WORK.md#tb-173--one-spectrum-for-a-whole-launch-cell).

**TB-159 · Degree beyond inverse-mesh time.** [R16-cell-degree](research/R16-cell-degree.md)
proves `d+1 ≥ c|T|/2^B` for one polynomial in launch coordinates at
one signed date, even on a globally ordinary arc inside each selected
cell. The same indices support the binary corner machine and TB-156
training. The bound concerns degree, not single-query work.
[Contract](scripts/contracts/CellDegree.lean) ·
[Comparison](PRIOR_WORK.md#tb-159--degree-on-the-same-inverse-mesh-cells).

**TB-149 · Arbitrary rational masses.** [R16-lunar](research/R16-lunar.md)
assumes `Family m` for each fixed positive rational mass triple.
The five-torus family and patch estimates are on paper. Box, fraction
and polynomial can depend on the masses. The
[Lean contract](scripts/contracts/LunarGrid.lean) checks the transfer
to one paid binary machine through `2^⌊B/5⌋`.
[Comparison](PRIOR_WORK.md#tb-149--arbitrary-masses-on-a-spatial-lunar-grid).

**TB-156 · Closed inverse-mesh cells.** [R16e-cell-scale](research/R16e-cell-scale.md)
gives one record per cell and precision through `2^(B−b₀)` on paper
assuming `Transfer` and `Bodies`. Lean proves selection, ordinary bounds
and training with complex radius `2^129`.
[Priced contract](scripts/contracts/ClosedCells.lean) ·
[Comparison](PRIOR_WORK.md#tb-156--one-inverse-mesh-record-for-a-closed-cell).

**TB-148 · Arbitrarily close encounters.** [R16-close](research/R16-close.md)
assumes the [almost-collision family](research/R16-close-T.md) with
unequal inner masses. The paper predictor uses a dyadic oracle and an ordinary
motion promise. [Independent verification](research/R16-close.md#7-what-an-independent-ordinary-check-costs)
still scans the interval. Exact grids are TB-170.
[Lean reductions](ThreeBody/BinaryClearance.lean) ·
[Comparison](PRIOR_WORK.md#tb-148--predicting-through-arbitrarily-small-binary-gaps).

**TB-158 · Inverse-mesh time.** [R16-cell-scale](research/R16-cell-scale.md)
extends the checked binary machine to every signed rational date through
`2^(B−b₀)` on a positive fraction of each sufficiently fine full grid.
This theorem covers individual rational queries at one selected `(1,μ,μ)`.
[Lean](kam/Prediction.lean) · [Contract](scripts/contracts/VerifiedGrid.lean) ·
[Comparison](PRIOR_WORK.md#tb-158--binary-prediction-at-inverse-mesh-time).

**TB-168 · Spatial triangles near a saddle.** The physical applications
of R17h–j depend on [R17g](research/R17g.md)'s external exact jet and
paper transfer. [R17j](research/R17j.md)
prices the [R17i](research/R17i.md) signed logarithm for all eligible
binary launches at almost every regular mass, on paper. Whole-interval
prediction covers all active launches whose length and horizon bits
fit the normal order. A finite grid version uses longer mass inputs.
Can the first-exit bound hold at a specified rational triple? Can
one handle longer launch codes through repeated returns?
[R17h](research/R17h.md) gives mean work at fixed masses.
[Lean estimates](ThreeBody/MassSplit.lean) ·
[Comparison](PRIOR_WORK.md#tb-168--mass-variation-at-a-fixed-physical-launch).

**TB-161 · Clocks from the force.** [R17d](research/R17d.md) derives
all-precision interval lists on paper through `exp(a/e)` at small
isosceles deviations `e`, including equal masses. No orbit fit or
torus is supplied. See R17e for a resonant extension of the
[elliptic criterion](research/R17d.md#7-what-transfers-beyond-this-symmetry).
[Lean estimates](ThreeBody/KickSpectrum.lean) ·
[Comparison](PRIOR_WORK.md#tb-161--a-launch-jet-instead-of-a-nearby-torus).

**TB-160 · One spectrum for all precisions.** [R17c](research/R17c.md)
uses the exact force to refine a checked coarse spectrum on the whole
interval. On paper the short-window distance now depends on the horizon
alone. Can recurrent launches outside that domain supply a passing
frame cheaply? [Lean reductions](ThreeBody/RateRefinement.lean) ·
[Comparison](PRIOR_WORK.md#tb-160--refine-a-single-coarse-spectrum).

**TB-171 · Spatial equal masses.** [R16-tilt](research/R16-tilt.md)
argues for positive twelve-volume near the eight and a positive fraction
of spatial grid launches through `2^⌊B/5⌋` on paper, assuming Maissouradze
and Kapela–Simó's external inputs. The reciprocal
rotation responses give the tilt twist; two symmetries remove the
leading coupling. [Python orbit match](scripts/eight_match.py) ·
[Lean reductions](ThreeBody/EightTilt.lean) ·
[Comparison](PRIOR_WORK.md#tb-171--the-spatial-pair-near-the-eight).

**TB-150 · Equal masses near the figure eight.** [R16-eight](research/R16-eight.md)
uses the external Kapela–Simó return and Ding–Shang theorem in a
paper argument for polynomial prediction on a fixed positive-volume
set of nonperiodic planar launches and on a positive fraction of exact
dyadic launches through `2^⌊B/5⌋`. Time and rotation together give
the full planar torus. [Lean reductions](ThreeBody/EightSuspension.lean) ·
[Comparison](PRIOR_WORK.md#tb-150--from-the-figure-eight-to-physical-launch-volume).

**TB-147 · Matched frequencies from launch.** [R17b](research/R17b.md)
recovers a separate label per term for all 18 coordinates on paper.
Near physical five-tori two finite moments per frequency cell suffice;
integrating squared defects checks the interval despite close fitted
rates. R17c removes the precision cutoff on longer horizons.
[Lean reductions](ThreeBody/MatchedRates.lean) ·
[Comparison](PRIOR_WORK.md#tb-147--recover-matched-frequency-labels-from-launch).

**TB-218 · Adaptive scalar dates.** [R17a-adapt](research/R17a-adapt.md)
uses two fixed readings, one chosen from those replies and seventeen
chosen together after the third, at `B+O(1)` bits. Ten adaptive dates
fail on sufficiently short windows for every maximal-net family on
paper. Is eleven enough with switching on the full promise?
[Lean contract](scripts/contracts/AdaptiveLabel.lean) ·
[Comparison](PRIOR_WORK.md#tb-218--switching-dates-after-noisy-replies).

**TB-204 · How many scalar dates?** [R17a-count](research/R17a-count.md)
gives 23 fixed rational dates at sharp precision for every TB-182
family on paper. On one admissible family every eleven-date design
in a sufficiently short window admits ambiguous labels, even with
depth-dependent dates. Where in 12–23 is the worst-case nonadaptive
count? TB-218 gives 11–20 with adaptive dates.
[Lean contract](scripts/contracts/LabelCount.lean) ·
[Comparison](PRIOR_WORK.md#tb-204--counting-fixed-scalar-dates).

**TB-203 · Sharp precision on every row.** [R17a-sharp](research/R17a-sharp.md)
recovers the bin with `B+O(1)` bits per reading on the entire TB-182
promise on paper. Changes between successive estimates have summable
sensitivity to the observed jet. TB-204 bounds the observation count.
[Lean contract](scripts/contracts/SharpLabel.lean) ·
[Comparison](PRIOR_WORK.md#tb-203--sharp-precision-without-choosing-a-chart).

**TB-201 · Fixed-duration frequency readout.** [R17a-fixed](research/R17a-fixed.md)
uses a fixed number of readings with `O(B)` bits on every TB-182 row
on paper. A finite jet can be continued even when the launch is ambiguous.
On one positive-fraction selection, eleven readings attain `B+O(1)`
bits. TB-203 extends the precision bound to all the original rows.
[Lean contract](scripts/contracts/FixedLabel.lean) ·
[Comparison](PRIOR_WORK.md#tb-201--fixed-observations-for-the-frequency-bin).

**TB-182 · Early scalar observations.** [R17a-short](research/R17a-short.md)
recovers the exact frequency label from one coordinate on a window
of length `T=O(B^(τ+1))`. On paper the worst-case tolerable noise is
`Θ(T/H)` for that window. TB-201 replaces the observations by a fixed stencil.
[Lean contract](scripts/contracts/ShortLabel.lean) ·
[Comparison](PRIOR_WORK.md#tb-182--short-scalar-samples-for-the-exact-bin).

**TB-157 · Reading a promised row.** [R17a-label](research/R17a-label.md)
uses `O(B)` fixed-precision predictions to recover both frequency
digits. A modified positive fraction also gives a reversible center
tag and depth from launch alone. The paper cost uses distant R16d
queries. TB-182 replaces these with more precise early observations.
[Lean contract](scripts/contracts/RowLabel.lean) ·
[Comparison](PRIOR_WORK.md#tb-157--identifying-one-promised-frequency-row).

**TB-146 · Two libraries for the same dates.** [R17a](research/R17a.md)
uses arithmetic tensor geometry to bound the combined widths of two
different pairings on changing-shape rational launches. The omitted
pairing compresses the chosen Fourier line. R17b allows different
labels per term. [Finite Lean estimates](ThreeBody/PairedCurves.lean) ·
[Paper inputs](research/R17a.md#5-scope-and-next-test) ·
[Comparison](PRIOR_WORK.md#tb-146--two-competing-endpoint-libraries).

**TB-155, TB-154 · Exact formulas on fast rows.**
[R28-grid](research/R28-grid.md) gives a conditional `Ω(√(B/log B))`
size bound for exact formats regular at zero on almost all selected
rows. It requires the compiler, contact, properness and projection arguments and
same-mass `(G)` from [R28-planetary](research/R28-planetary.md),
whose physical return and Galois transfer are on paper.
[Return](scripts/contracts/PlanetaryReturn.lean) ·
[Grid](scripts/contracts/FormatRows.lean) ·
[Comparison](PRIOR_WORK.md#tb-155--mixed-gates-at-planetary-mass-ratios).

**TB-145 · One evolving variable.** Subject to the R27 return and
paper transport arguments, [R28](research/R28.md) rules out
finite mixtures of first-order scalar rational equations and arbitrary
linear systems for one component at generic spatial launches, on paper.
This holds for the R27 masses and for two independent mass ratios.
Can the same test handle a specified algebraic unequal triple?
[Lean algebra](ThreeBody/ScalarGate.lean) ·
[Paper inputs](research/R28.md#8-scope-and-checks) ·
[Comparison](PRIOR_WORK.md#tb-145--scalar-nonlinear-gates-and-generic-mass-ratios).

**TB-144 · Burrau after escape.** [R7-burrau](research/R7-burrau.md)
uses one state at 72 for a [distance prediction](research/r7_burrau.py)
at 1,000 with no intervening steps. The width test fails at 10,000.
[Lean](ThreeBody/BinaryMoment.lean) checks a radius bound through unit
eccentricity and two cancellations. The physical estimates and arithmetic
are outside Lean. The rate allowance exceeds the computed correction.
Can the frequency error shrink with the requested date
without moving the handoff by direct integration?
[Comparison](PRIOR_WORK.md#tb-144--burrau-from-a-finite-escape-state).

**TB-143 · Equations chosen at launch.** [R27](research/R27.md)
conditionally excludes launch-dependent coefficients for masses
`(20/7,2/7,20/7)` and generic spatial data. The nonlinear return
and its transfer to generic launches are paper inputs.
See R28 for generic unequal masses and scalar nonlinear gates.
[Lean algebra](ThreeBody/ReturnIdentity.lean) ·
[Paper inputs](research/R27.md#10-scope-and-checks) ·
[Comparison](PRIOR_WORK.md#tb-143--launch-dependent-equations-and-nonlinear-returns).

**TB-142 · Implicit equations with the halfway state.** [R26](research/R26.md)
conditionally excludes regular implicit systems of fixed rational linear
ODE functions at an algebraically generic spatial launch. On paper,
launch derivatives of position and velocity give unbounded transcendence
degree even over all jets at finitely many shorter rational rates.
See R27 for equations chosen at launch.
[Lean algebra](ThreeBody/ImplicitGate.lean) ·
[Paper inputs](research/R26.md#9-checks-and-scope) ·
[Comparison](PRIOR_WORK.md#tb-142--fixed-linear-equations-at-implicit-arguments).

**TB-141 · One component through order eight.** [R25](research/R25.md)
uses physical time derivatives at one endpoint, with energy and spin.
On paper, seven gives generic finite inversion but can leave different
positive answers on an open set. Eight recovers a generic state up to
exchange of equal hidden masses. Can we construct a small, conditioned
inverse? [Lean witness](ThreeBody/ScalarJet.lean) ·
[Paper inputs](research/R25.md#9-scope-and-checks) ·
[Comparison](PRIOR_WORK.md#tb-141--one-cartesian-time-jet-and-its-branches).

**TB-140 · No algebraic doubling at generic launch.** [R24](research/R24.md)
gives eight new transcendence degrees per distinct nonzero rational
multiple of time, for every positive mass triple and algebraically
generic spatial launch. Even with the date, there are no extra mixed
equations. Can one certify this for a specified rational launch?
[Lean separation](ThreeBody/Synchronized.lean) ·
[Paper inputs](research/R24.md#8-checks-and-open-problem) ·
[Comparison](PRIOR_WORK.md#tb-140--algebraic-relations-at-synchronized-dates).

**TB-139 · No Lambert change of shape.** [R23](research/R23.md)
finds nine independent endpoint action rows on an open dense set
for every positive mass triple. Only simultaneous rotations survive
as continuous fields after centering. Can a representation using
the requested duration or the launch momentum do better?
[Lean reductions](ThreeBody/Lambert.lean) · [Exact minor](ThreeBody/LambertJet.lean) ·
[Paper dependencies](research/R23.md#6-checks-and-scope).

**TB-137 · One kick beyond the first clock.** [R20a-drift](research/R20a-drift.md)
finds a positive `251ε⁴/144256` correction to clockwise drift.
On paper, two invariant curves confine the actions for all time
at each fixed order. The resulting forecast reaches `ε⁻⁴` with
`O(ε²)` state error for sufficiently small kicks. Polynomial maps
covering even a short arc of nearby starts need degree growing
linearly with time. Can shrinking domains through the one prescribed
point avoid this cost? [Lean estimates](ThreeBody/KickDrift.lean) ·
[Comparison](PRIOR_WORK.md#tb-137--a-fixed-kick-beyond-the-first-phase-correction).

**TB-132 · Below the leading phase error.** [R20a-window](research/R20a-window.md)
gives all 18 coordinates to any requested precision through
`|T|ε²≤14` for a rational vertical kick of the Euler circle.
Opposite oscillations bound a complex neighborhood of every
allowed start. One rational matrix then supplies the flow's
Taylor polynomials by rounded squaring. [Lean](ThreeBody/KickWindow.lean)
checks the mode, jet and join estimates; the physical construction
and polynomial bit bound are on paper. Can a reference obtained
from launch give the same control at unbounded dates for one kick?

**TB-127 · Read one date without bounding every tangent.** [R16w](research/R16w.md)
drops (T) from R16g for endpoint cost on paper. Keep the analytic
closure, real growth and high-order dyadic test (J), with a shape-only
option at nonzero spin. [Lean](ThreeBody/ReturnAddress.lean) checks
the signed answer inside a longer table. Near spatial five-tori the
variation left after subtracting the action-dependent phase shear is
`O(H⁻¹⁷)` relative to identity in normal coordinates. Can real growth
control the high-order test? [Comparison](PRIOR_WORK.md#tb-127--shape-variations-on-a-fixed-doubling-mesh).

**TB-138 · Time extends the grid horizon.** [R22c](research/R22c.md)
uses a physical time shift of at most `N^(−184/125)` on the real
witnesses. At `N=2^B` the paper proximity exponent improves from
`1.5` to `1.504`, giving `exp(c N^(188/(125m)))` with the same
predictor. Can a fixed time interval reach `12/7`?
[Lean reductions](ThreeBody/TimeShiftGrid.lean) ·
[Comparison](PRIOR_WORK.md#tb-138--a-shrinking-time-interval-on-the-similarity-grid).

**TB-134 · Five directions of frequency curvature.** [R22b](research/R22b.md)
compares predictions on overlapping launch balls. The time derivative
of the frequency gradient supplies a fifth direction beyond rotations
and scale. On paper, even one relative component needs `Ω(min(H,2^(5B/3)))`
shared time curves on the fast R22a grids. R22c uses the fifth
direction in physical space to improve proximity.
[Lean pair inequality](ThreeBody/FrequencyPairs.lean) ·
[Comparison](PRIOR_WORK.md#tb-134--curvature-of-a-physical-frequency-on-the-similarity-grid).

**TB-130 · Two short matches pin a similarity.** [R22a](research/R22a.md)
reaches proximity `2^(−3B/2)` on the prescribed grid. The paper
prediction horizon becomes `exp(c 2^(3B/(2m)))` on an arbitrarily
high fraction in a chosen changing-shape cube, including R16w's
fixed-mesh reader. R22b improves the rank bound separately.
[Lean](ThreeBody/SimilarityGrid.lean) ·
[Comparison](PRIOR_WORK.md#tb-130--two-near-coincidences-for-a-scaled-rotation).

**TB-128 · Rotations beat mesh rounding.** [R22](research/R22.md)
connects cubic coincidence lattices to the [R16d](research/R16d.md)
prediction radius. On paper the same exact grid gets within
`2^(−4B/3)` of rotated witnesses, extending the horizon to
`exp(c 2^(4B/(3m)))` and the [R17](research/R17.md) linear rank
range through `2^(4B/3)`. [Lean transfer](scripts/contracts/RotationGrid.lean) ·
[Comparison](PRIOR_WORK.md#tb-128--submesh-proximity-by-physical-rotations).

**TB-131 · A changing triangle at comparable distances.** [R20a-kick](research/R20a-kick.md)
uses energy to fix the leading vertical action after a compensated
kick `e`. Three rotations give joint error `O(e²)` through `14/e²`
on paper, with six real features per state. [Lean](ThreeBody/KickClock.lean)
checks the clocks from local bounds and arbitrary rounded joins.
[Replay](cmd/kickclock/) · [Comparison](PRIOR_WORK.md#tb-131--shape-change-on-the-inverse-square-kick-time).

**TB-135 · Two actions at equal energy.** [R20a-split](research/R20a-split.md)
answers the comparable-amplitude question for arbitrary initial phases.
Energy still determines the mean longitude rate through cubic order,
but the two small modes need separate actions. [Lean](ThreeBody/SplitClock.lean)
checks the action and phase estimates and the cost of changing
frequencies at a join. [Direct replay](cmd/kickclock/README.md#two-independent-actions)
costs cubic bit work on paper. Can a similar join rule handle a
leading-order exchange of action?

**TB-136 · Fixed conjunction lengths, all signed dates.** [R7-lock](research/R7-lock.md)
solves for the shape and two frequencies together on a relative-periodic
branch. The [tag](cmd/tidalclock/README.md) determines the launch speeds
by a convergent series; they need not be rational. At fixed `k=2^128`
the same interacting launch is tested at `±2^771, ±2^2048`. The paper
bound covers all dates and precisions. [Lean](ThreeBody/LockedClock.lean)
checks the paired inverse and the contraction disk.
[Comparison](PRIOR_WORK.md#tb-136--fixed-launch-two-unknown-frequencies).
Can we free the initial velocities by solving the resonant first
harmonic instead of excluding it?

**TB-133 · Eccentric, inclined returns.** [R7-spatial](research/R7-spatial.md)
restores two fast clocks from one slow series. On nonpolar hierarchical
launches the paper bound tends to zero even through `log log R` slow
units as the outer semimajor axis `R` grows. [Lean](ThreeBody/SecularClock.lean)
checks action shear, recoil and nonradial confinement from explicit
hypotheses. [Finite estimate](cmd/tidalclock/) ·
[Comparison](PRIOR_WORK.md#tb-133--spatial-clocks-through-secular-change).
At fixed launch, how can we control the accumulated frequency error
without following the returns?

**TB-129 · Bound outer returns.** [R7-return](research/R7-return.md)
recovers spin from energy and angular momentum. Two rotations skip
order `R^(3/2)` outer turns with joint error `O(1/R)` through `R³`
on initially circular coplanar Jacobi orbits. [Lean](ThreeBody/ReturningClock.lean)
checks the mode, spin and phase estimates from explicit hypotheses;
the Newtonian inputs and [replay](cmd/tidalclock/) error are on paper.

**TB-126 · Resolve the third body's effect.** [R7-tide](research/R7-tide.md)
derives a physical clock and an outer impulse directly from a spatial
departure at separation `R`. The [evaluator](cmd/tidalclock/) gives
all 18 entries through `R³`; at `R=2²⁰` the oblique example resolves
a `1.44` radian shift with joint state radius `1/256`. The
[Lean contract](scripts/contracts/TidalClock.lean) checks the phase
estimate from scalar inequalities. The Newtonian and arithmetic
bounds are on paper. The absolute decay estimates here use escape.

**TB-116 · Mixed derivatives at every ordinary date.** [R19h](research/R19h.md)
combines one rational safety check and four value searches. The
[program](ThreeBody/EndpointStencil.lean) works for any two rational
launch directions at a fixed signed rational date, for every precision.
Its radius loses a factor per short cell. Can this be reduced to a
factor per doubling at controlled bit cost?
[Contract](scripts/contracts/ProbeArea.lean) ·
[Comparison](PRIOR_WORK.md#tb-116--arbitrary-affine-probes-after-fixing-the-date).

**TB-113 · Physical mixed derivatives in Lean.** [R19g](research/R19g.md)
proves signed existence, uniqueness, differentiability and accuracy
from finite endpoint tests. A passing family works at every depth and
precision on a two-sided interval that may shrink with precision.
[Cartesian contract](scripts/contracts/ProbeArea.lean) ·
[Proof](ThreeBody/EndpointTicket.lean).

**TB-110 · Second derivatives in a shrinking tube.** [R19f](research/R19f.md)
uses unequal probe lengths when one direction is tangent to the
carrier. A polynomial tangent bound at every mesh duration gives
the full Hessian; uniform state width across rational dates implies
this bound. Can a single doubling ladder handle two transverse
directions without that extra hypothesis?
[Lean reductions](ThreeBody/EndpointArea.lean) ·
[Comparison](PRIOR_WORK.md#tb-110--second-derivatives-from-a-thin-endpoint-fit).

**TB-119 · One binary machine.** [R20i](research/R20i.md) proves
termination exactly on the ordinary domain, polynomial time in precision
at each fixed rational launch and date, and the R16c grid bound on the
same machine. A run faster than `|T|` steps must have an early block
certificate. Can such certificates be found at slowly recurrent launches,
or can a different endpoint branch bypass that cost?
[Lean](ThreeBody/EndpointMachine.lean) · [Contract](scripts/contracts/Direct.lean).

**TB-117 · Polynomial table bits in precision.** [R20h](research/R20h.md)
replaces the two expanded maps by exact rational interpolation on a
grid independent of the launch. At each fixed ordinary query, all
tables through the first success eventually take fewer bits than one
original reciprocal leaf has entries. The degree of the bound depends
on the date. Can construction and evaluation be made efficient as
the date grows? [Lean](ThreeBody/EndpointTableSize.lean) ·
[Comparison](PRIOR_WORK.md#tb-117--exact-endpoint-tables-at-fixed-dates).

**TB-114 · Full ordinary domain in Lean.** [R20f](research/R20f.md)
squares a polynomial map and its safety observables before evaluation.
The [executable search](ThreeBody/EndpointSearch.lean) succeeds exactly
on ordinary signed rational dates and converges to all 18 coordinates.
See R20h for compression at fixed dates.
[Independent checks](scripts/contracts/Endpoints.lean) ·
[Comparison](PRIOR_WORK.md#tb-114--signed-polynomial-search-without-a-covering-rate).

**TB-112 · Find the static neighbourhoods.** [R20e](research/R20e.md)
refines a coarse graph using the launch and short steps. Rapid
coverage with controlled normal growth turns these local tests into
global accuracy. Only the proof uses the visits. Can an efficient
prediction avoid recovering the whole carrier when coverage is slow?
[Lean refinement](ThreeBody/EndpointAtlas.lean) ·
[Comparison](PRIOR_WORK.md#tb-112--recovering-a-carrier-from-a-pinned-graph).

**TB-124 · Select equations before the date.** [R20a-jet](research/R20a-jet.md)
gives a paper algorithm polynomial in launch length and degree for
all rational orbit equations through that degree. Test the low-degree
equations and prove propagation on a smaller set using derivative
lists. [§6](research/R20a-jet.md#6-checked-derivative-lists-and-seed-only-prediction)
checks that transfer and the all-orders criterion given finite span
coverage. Can we verify the kernel construction and derive separation
on the resulting set?

**TB-123 · Limits of the circle model.** [R21](research/R21.md) shows
on paper that even a launch-specific finite linear flow with polynomial
readout of all three squared gaps requires rigid motion. This leaves
room for nonlinear phase maps and ranks growing with precision.

**TB-125 · Four features at growing dates.** [R20a-ellipse](research/R20a-ellipse.md)
uses two real mean-phase polynomials per end. [Lean](ThreeBody/EndpointEllipse.lean)
checks the nonrigid Newtonian ellipse and joint readout from local
arithmetic errors and a scalar residual. [Direct replay](cmd/ellipse)
gives all 18 coordinates. Can compact phases distinguish states when the
triangle changes shape?

**TB-122 · Keep exact constraints at every join.** [R20a-circle](research/R20a-circle.md)
compares the same rational Euler launch at integer `N≥1`. At precision
88 every unrestricted domain record exceeds `3N` bits, while a
constrained rotation table takes `O((bits(N)+p+1)²)` bits for all `p`.
For TB-98, tangent variation bounds alone cannot guarantee short
unrestricted records. [Independent contracts](scripts/contracts/EulerOrder.lean) ·
[Comparison](PRIOR_WORK.md#tb-122--the-same-launch-with-an-exact-circle-constraint).

**TB-108 · Shared endpoint proofs (extensions paused).** The literal
[feature grid](ThreeBody/EndpointHullGrid.lean) already has `42+2^42`
columns at index one. Require compact features at growing dates with
a resolved physical effect before extending the general search.
[R20a §6](research/R20a.md#6-scope)
tracks the proof used by R20b/c and R19c/e. The rational learner and
exchange construction now reach acceptance from the geometric margins.
[Finite completeness](ThreeBody/EndpointComplete.lean) covers every
ordinary signed rational query with classical real tests. One
[polynomial](ThreeBody/EndpointRecordPoly.lean) bounds serialized
records under the promise. [Adaptive requests](ThreeBody/EndpointRequestSearch.lean)
have polynomial interaction bounds given polynomial solver and checker
prices. Both reduce to [one integer-sign oracle](ThreeBody/EndpointSignSearch.lean)
with [polynomial message lengths](ThreeBody/EndpointSignCost.lean).
The [literal mesh counter](ThreeBody/EndpointMeshTime.lean) can cost
exponential time at a fixed date. [R20a §7](research/R20a.md#7-what-the-first-acceptance-costs)
compares the verified block bound at one admissible scale. The
multistage R20a construction still lacks a time and space bound in `L`.
[R20a-s](research/R20a.md#8-r20a-s--shortest-passing-record) separates
this counter from the shortest passing wire even at fixed masses.
[One-stage recovery](research/R20a.md#9-direct-recovery-for-one-stage)
computes a linear-size record whenever any one-stage record passes,
including the exact safety boundary. [One binary machine](research/R20a.md#10-one-stage-time-and-space)
writes that record or rejects in polynomial time and space. It covers
the first cell of every passing ladder at any precision.
At arbitrary depth, [R20a §11](research/R20a.md#11-what-a-short-record-must-tolerate)
compares shortest jet and exact-flow robust records to one bit. Every
`s`-bit record must cover valid balls of radius `2⁻ˢ` at every midpoint.
[R20a-v](research/R20a.md#12-r20a-v--recovering-a-proof-from-its-vocabulary)
finds a passing record from a list covering a witness's signs.
[§13](research/R20a.md#13-a-polynomial-bound-through-first-acceptance)
proves the polynomial sign count and bounds decision interaction
through first acceptance from list index, wire length and numerical
fields alone. [R20a-h](research/R20a.md#14-r20a-h--discovering-inequalities-from-rule-failures)
generates the inequalities from missed rule conclusions, with polynomial
decision interaction under pointwise polynomial separation. Does a
short passing record force this separation at affordable degree and height?
[§15](research/R20a.md#15-a-direct-rotation-with-no-short-domain-record)
proves that even a direct rotation forces `s>3N` at integer time `N`
for the unrestricted base test. [§16](research/R20a.md#16-one-equation-space-for-all-nonzero-dates)
selects one space of rational launch equations for all nonzero signed
dates under generator and cofactor degree caps.
[§17](research/R20a.md#17-learning-inequalities-on-a-hidden-invariant-set)
learns the remaining inequalities under relative separation. Short
equations suffice for polynomial decision interaction. Can we compute
the required rows at bounded bit cost and derive separation from motion?
[Independent checks](scripts/contracts/Discovery.lean).
Standalone demonstration proofs are in [Examples](ThreeBody/Examples/);
they still build and run through the audit.

**TB-115 · Expanded endpoint lists blow up.** [R20g](research/R20g.md)
shows the literal flat-list `EndpointSquare.build` already has at least
`2^(2^(2^j))` terms after `j+1` squarings on the scalar quadratic map
`x ↦ x + x²`. A polynomial endpoint-search cost needs a different
representation or additional structure.
[Lean](ThreeBody/EndpointCompression.lean) ·
[Comparison](PRIOR_WORK.md#tb-115--expanded-endpoint-lists-cannot-have-a-polynomial-term-bound).

**TB-107 · Bound distance without fitting a rotation.** [R20d](research/R20d.md)
shows that a unit response can require exponential real sign complexity
in analytic Hamiltonian dynamics. For Newtonian motion a scalar guard
can replace direction fits under a normal metric hypothesis. Can
real growth give such guards?
[Lean composition](ThreeBody/EndpointGuard.lean) ·
[Comparison](PRIOR_WORK.md#tb-107--bounding-distance-instead-of-fitting-the-response).

**TB-105 · Room for local probes.** [R19e](research/R19e.md)
thickens the coarse endpoint domains before restriction to the leaf.
Both halves start inside the next buffer. R20b tubes give two
derivatives; the drifting spatial grid also gives local full phases.
Under R20c §1 the buffer gives a first derivative.
[Lean induction](ThreeBody/EndpointBuffer.lean) ·
[Comparison](PRIOR_WORK.md#tb-105--local-probe-domains-from-a-coarse-endpoint-proof).

**TB-103 · Only the doubling dates.** [R20c](research/R20c.md)
removes R20b's other witness dates on invariant analytic manifolds
and on the drifting R16d grid. On the manifold, state fits suffice
when the constraint kernel is exactly the tangent space. For extra
directions in the kernel, can a size bound replace response fits?
[Lean reductions](ThreeBody/EndpointLadder.lean) ·
[Comparison](PRIOR_WORK.md#tb-103--only-the-doubling-dates).

**TB-102 · Motion on an unstable constraint.** [R19d](research/R19d.md)
uses only probes on the constraint to recover tangent derivatives
and a generating phase for every physical output. For R20's isolated
physical translations the cost is polynomial even with exponential
transverse growth. [R19e](research/R19e.md) gives a local version
without isolating the whole recurrent set.
[Lean reductions](ThreeBody/EndpointConstraint.lean) ·
[Comparison](PRIOR_WORK.md#tb-102--admissible-probes-and-a-physical-phase-on-a-constraint).

**TB-101 · One future departure.** [R20b](research/R20b.md)
uses a single violated polynomial test to exclude a start from a
doubling domain. The paper proof gives endpoint-only construction
through `exp(c 2^(B/m))` on the R16d grid and under the fixed-launch
hypotheses of R16f, including real algebraic constraints (TB-104).
For general drifting graphs the need for
non-dyadic witnesses remains open.
[Lean separation](ThreeBody/EndpointPeak.lean) ·
[Algebraic leaf](ThreeBody/EndpointAlgebraic.lean) ·
[Comparison](PRIOR_WORK.md#tb-101--separation-after-frequency-drift).

**TB-100 · Derivatives from real endpoint pairs.** [R19c](research/R19c.md)
replaces R19b's time arrays with R20a relations. The launch and
18 small shifts suffice for one certified Jacobian when the two-copy
tests pass. [R19d](research/R19d.md) replaces the full frame
on regular invariant constraints with suitable endpoint tests.
[Lean reductions](ThreeBody/EndpointProbe.lean) ·
[Comparison](PRIOR_WORK.md#tb-100--endpoint-derivatives-from-real-pairs).

**TB-98 · Comparing nearby returns.** [R16v](research/R16v.md)
derives one complex disk for all decoded iterates without assuming
paths. With minimality and adapted secants, the cut and three
variation tests characterize analytic history. Can constrained
growth give these cancellations or suffice at shrinking widths?
[Lean contract](scripts/contracts/FixedLaunch.lean) ·
[Comparison](PRIOR_WORK.md#tb-98--fixed-width-from-a-return-frame).

**TB-97 · Learning where to double.** [R20a](research/R20a.md)
constructs local start domains and endpoint relations from launch.
The paper proof gives polynomial work through `|T|≤2^⌊B/5⌋` on a
positive fraction of the R16c grid without time arrays. Powers of
slowly drifting normal coordinates control the extra points. R20b
replaces them with tests on a whole analytic tube.
[Lean soundness](ThreeBody/EndpointDomain.lean) ·
[Comparison](PRIOR_WORK.md#tb-97--discovering-the-domains-of-a-doubling-proof).

**TB-91 · Certifying one endpoint.** [R20](research/R20.md)
doubles relations on exact launch constraints. Only the final
fibre at launch must be narrow. Isolated analytic translations
admit short proofs even with exponential transverse growth. Can
we avoid fitting every phase when their rates vary?
[Lean soundness](ThreeBody/EndpointRelation.lean) ·
[Comparison](PRIOR_WORK.md#tb-91--endpoint-relations-on-the-launch-constraints).

**TB-99 · One phase for a whole launch cell.** [R19b](research/R19b.md)
projects both ends together. On a positive fraction of R16e cells
the paper proof obtains a uniform Hessian bound and polynomial work
through `|T|≤2^⌊B/5⌋`. [R19c](research/R19c.md) supplies the
local data without first learning a compressed history.
[Lean reductions](ThreeBody/EndpointCell.lean) ·
[Comparison](PRIOR_WORK.md#tb-99--a-common-endpoint-phase-on-a-launch-cell).

**TB-96 · One endpoint branch.** [R19a](research/R19a.md) selects
a regular germ from the launch, a guard scale and one of ten shears.
The paper construction works on the ordinary domain, but the number
of spatial modes can grow exponentially in duration. Can we compute
the guard and local derivatives without resolving a whole phase box?
[Lean reductions](ThreeBody/EndpointChart.lean) ·
[Comparison](PRIOR_WORK.md#tb-96--select-a-single-endpoint-chart).

**TB-93 · Endpoint generating functions.** [R19](research/R19.md)
rules out a finite atlas of connected regular sheets on the whole
ordinary domain even at `T=32`. On `N` rational launches one type II
sheet needs at least `N−10` auxiliary variables. This counts an
expanded atlas; the R19a selector uses the launch as part of its label.
[Lean reduction](ThreeBody/EndpointIndex.lean) ·
[Comparison](PRIOR_WORK.md#tb-93--stationary-elimination-at-the-two-ends).

**TB-95 · The missing radial sign.** [R18-sign](research/R18-sign.md)
pairs rational launches that agree on positions, outer motion, energy
and spin. Reversing the binary radial speed changes the last visit by
more than a factor of two. One exact sign distinguishes them, even
when absolute phase readings need `Θ(n log H)` bits for `n` returns
of height `Θ(H)`. [Lean reductions](ThreeBody/ReturnSign.lean) ·
[Comparison](PRIOR_WORK.md#tb-95--the-missing-radial-sign).

**TB-87 · Replayable diameter return.** [R18-window](research/R18-window.md)
uses one launch expansion at eight rational dates. The
[joint checker](foundation/WindowReturn.lean) uses three of them
to certify a temporary excursion at `1/8`, return at `7/8` and
permanent escape from `1`. This is a short diameter return due
to the rotating pair. The long excursion of TB-78 remains a
separate implementation question.

**TB-89 · Capture from positive-speed arrivals.** [R18 v7](research/R18-capture.md)
identifies R18-T with uniform tightness of core residence near the
incoming graph. Can the averaged flux moments stay close to their
boundary values over widths with divergent sum (R18-W)?
[Lean reductions](ThreeBody/CaptureTrace.lean).

**TB-84 · Incoming parabolic exceptions.** [R18 v6](research/R18-section.md)
reduces R18-P on paper to two questions: is bounded or oscillatory
capture null on the graph (R18-T), and are bases with at least one
escaping binary phase dense (R18-D)? A positive mass of parabolic
connections would force whole phase circles with matching periods.
[Lean reductions](ThreeBody/ParabolicSection.lean).

**TB-83 · Growing minimum return count.** [R18 v5](research/R18-counts.md)
gives a paper lower bound `c exp(−Ck)` on the conditional discovery
fraction and finite mean return count under the same law. A uniform
fraction remains open. [R18-P](research/R18-counts.md#4-r18-p--a-null-set-on-an-incoming-section):
do almost all incoming parabolic states reach a strict escape guard?
This would suffice for a fraction tending to one at some growing
minimum. [Lean reductions](ThreeBody/ReturnTrace.lean).

**TB-81 · Fixed-law survivors.** [R18 v4](research/R18-survivors.md)
gives a paper `Θ(T^(-2/3))` bound for both late visits and fast
certification under one fixed spatial scattering law. No itinerary
is imposed. [Lean](ThreeBody/Survivor.lean) checks the packing,
clock and rate reductions. Can the raw rational point grid be priced?

**TB-80 · Growing chains.** [R18 v3](research/R18-chain.md) gives a
paper bound of ≥1/64 on every grid conditioned on a word of prior
returns. It prices the prefix distortion and computes its total
initial-speed length. [Lean](ThreeBody/ReturnChain.lean) checks
the product and phase-count reductions.

**TB-78 · One long return.** [R18 v2](research/R18-strip.md) gives
a paper argument for finding a factor-two last-exit window on at
least 1% of a specified spatial launch grid. The delay grows without
bound between two close encounters. [Lean](ThreeBody/ReturnStrip.lean)
checks the block error and grid reductions.

**TB-56 · Current result.** [R14d](research/R14d.md) fits the
time interval with coarse frequencies and corrects each short
extension against the original launch. For three independent spatial
distance frequencies, a preserved analytic metric on the remaining
pair suffices without a real invariant line. Real polynomial growth
alone gives eventual recovery. What certifies the requested date
when there is neither a line nor a metric?
[Ten-page draft](paper/interval-reset.pdf) ·
[Lean](ThreeBody/IntervalReset.lean) ·
[Comparison](PRIOR_WORK.md#tb-56--correcting-short-extensions-on-the-time-interval).

**TB-56 · Rotation slice.** [R14c](research/R14c.md) uses
[R16a](research/R16a.md) on a rotation slice. At maximal distance
rank (three planar or four spatial frequencies) the fixed-launch
state result now requires no quantitative frequency separation.
For three spatial distance frequencies an analytic invariant real
line plus uniform real polynomial growth of the remaining pair
suffices.
[Seven-page draft](paper/slice-blocks.pdf) ·
[Lean](ThreeBody/SliceBlocks.lean) ·
[Comparison](PRIOR_WORK.md#tb-56--a-distance-torus-without-frequency-separation).

**TB-64 · Distance derivatives.** [R16b](research/R16b.md) recovers
the Gram matrix at every phase using squared-distance derivatives
through order four in the plane or five in space. These derivatives
are proof witnesses. At maximal distance rank the algorithm learns
the aligned motion from launch and integrates its rotation for one
requested date. [Lean](ThreeBody/ShapeBlocks.lean) ·
[Comparison](PRIOR_WORK.md#tb-64--learn-the-section-and-integrate-the-rotation).

**TB-56 · Distance frequencies.** [R14b](research/R14b.md) fits the
overall rotation separately. Under the stated hypotheses this
covers two distance frequencies plus an independent rotation, three
planar distance frequencies and four spatial ones. At three spatial
distance frequencies only one pair remains after the spin rows.
Does polynomial growth of its forward products suffice for a short
check? [Shape and drift §§9–11](paper/shape-drift.pdf) give a
sufficient derivative test in one section direction for both signs.
[Lean](ThreeBody/ShapeDrift.lean) ·
[Comparison](PRIOR_WORK.md#tb-56--count-the-distance-frequencies-first).

**TB-58 · Repeated returns.** [R14e](research/R14e.md) records the
Lean proofs of the two-copy cover, finite mesh and signed physical
certificate. The number of starts is bounded independently of the
digit. [Guarded squaring](ThreeBody/ReturnPower.lean) covers a
sufficiently small drift. [A shear](ThreeBody/ReturnShear.lean) shows
why vanishing drift alone fails. General string checks and the
launch-only constructor remain open. [Bit target](ThreeBody/ReturnTarget.lean) ·
[Contracts](scripts/contracts/Returns.lean).

**TB-56 · Local returns.** [R14a](research/R14a.md) checks each
kind of return on a shrinking phase box. On analytic two-frequency
tori with the stated lattice bound, real polynomial growth after
launch constraints suffices on paper for polynomial fixed-launch
state cost. [Return boxes](paper/return-boxes.pdf) also gives an
abstract obstruction to a common short metric. For higher ranks
the proposed common strip of width `N^(−1/(d−1))` up to logarithms
fails for abstract Hamiltonian systems by R14b §8.
[Lean](ThreeBody/ReturnBoxes.lean) ·
[Comparison](PRIOR_WORK.md#tb-56--two-returns-and-a-local-certificate).

**TB-56 · Common metric.** [R14](research/R14.md) measures
the error by a quadratic form chosen for the requested date.
[Date metric](paper/date-metric.pdf) gives a conditional polynomial
fixed-launch cost on analytic tori, including oscillatory residual
directions without known normal frequencies. Real polynomial growth
suffices for candidate recovery. Finite complex strip control or a
coefficient-row bound also gives finite certification. At nonzero
spin this extends R6. [Lean](ThreeBody/DateMetric.lean) ·
[Checked PaperLib imports and uniform lower bound](research/proof-reuse.md) ·
[Comparison](PRIOR_WORK.md#tb-56--a-date-dependent-quadratic-form).

**TB-56 · Hyperbolic residual.** [R13](research/R13.md) separates
finding a Fourier candidate from verifying the exact launch.
[Restartable tubes](paper/restart-tube.pdf) §§2–8 give eventual
correctness under a uniformly hyperbolic residual, but a power-of-time
lower bound for the specified restartable polynomial/harmonic tubes.
No rational example with this residual after all identities is known
here. Section 9 treats thick tubes on the R11 ellipse. Sections 10–11
give a certified state result when unknown neutral columns complete
the R12 frame. [Lean](ThreeBody/RestartTube.lean) ·
[Comparison](PRIOR_WORK.md#tb-56--a-surviving-hyperbolic-pair).
The [Euler check](paper/euler-check.pdf) gives an explicit rational
instance for §9 and a capped simulation of the separation mechanism.

**TB-56 · Launch constraints.** [R12](research/R12.md) uses exact
polynomial identities of the lifted orbit. On an ordinary analytic
`d`-torus with subexponential divisor loss, Poisson rank `12−2d` at
launch suffices on paper for the state and, at nonzero spin, R6.
[Launch relations](paper/launch-rows.pdf) certifies a finite date
without transverse stability or supplied spectral bounds. A compact
family of rational alternatives to one unstable ellipse forces the R11
window scale to grow linearly at accuracy `1/T`. The alternatives
vary; no fixed-launch lower bound follows. [Lean](ThreeBody/LaunchRows.lean)
· [Comparison](PRIOR_WORK.md#tb-56--exact-launch-relations-versus-rounded-windows).

**TB-56 · Spectral windows.** [R10](research/R10.md) cancels the
brackets before expanding the launch series. [R11](research/R11.md)
evaluates the result under quantitative compactness and spectral
bounds. [Cluster window](paper/cluster-window.pdf) handles arbitrarily
close frequencies in clusters of bounded size. A promised return up
to rotation with an upper period bound suffices, as do analytic
Diophantine tori with quantitative bounds. Neither needs transverse
stability. The coefficients encode a window. A finite fit alone cannot
certify the promise. [Lean](ThreeBody/ClusterWindow.lean) ·
[Comparison](PRIOR_WORK.md#tb-56--contractions-before-spectral-extrapolation).

**TB-56 · Bounded motion.** [R9](research/R9.md) solves for a torus
and its frequencies together through launch, with no trajectory samples.
[§§1–8](paper/pinned-torus.pdf) price the state, variations and R6
on analytic tori with subexponential divisor loss and polynomial-in-time
variations with analytic periodic coefficients. The last condition
follows at rank five with nonzero spin. No rational five-frequency
example is established. [Lean](ThreeBody/PinnedTorus.lean) checks
components including the finite-date residual implication.

**TB-56 · Limit of R1.** [R10](research/R10.md) shows that even
on one rational unit rotation an explicit first partial can require
exponentially many fixed-point bits in date length. Keep the bracket
values and the symmetric mass tag, not the raw jet. [Comparison](PRIOR_WORK.md#tb-56--recovering-the-frequencies-through-a-prescribed-point).

**TB-56 · Conditioned construction.** [R7](research/R7.md) gives
the scalar jet on every signed ordinary arc. A clock capped just beyond
the requested date gives an explicit series argument. Index cells
and a residual check avoid intermediate state samples while encoding
the arc. [§§1–6](paper/capped-date.pdf) price the work including the
decoder; [Lean](ThreeBody/CappedDate.lean) checks the clock, residual
split and first-exit estimate. The cost is polynomial in input length,
precision and the **value** of the largest scaled state and mass.
That last quantity stays bounded on each fixed complete escape.

**TB-56 · Surviving binary.** [R7 v2](research/R7.md#separating-a-fast-binary)
uses a single coefficient solve over turn indices. The full regularized
turn is `Id+O(1/n)` on a complex neighborhood. [§§1–9](paper/turn-index.pdf)
give a compressed history and residual test, including launch jets and
the R6 lift. [§§10–11](paper/turn-index.pdf) bound the endpoint gap
loss even in the radial limit. Together the drafts give polynomial
work in date length and precision for each fixed rational launch in
the five expanding classes with ordinary future. [Lean](ThreeBody/TurnIndex.lean)
checks six components; [comparison](PRIOR_WORK.md#tb-56--one-solve-over-the-turn-indices).

**Next questions.** Does real polynomial growth on the R12 quotient
force the R14 row bound? In the hyperbolic case, can a finite launch
argument prove that one
Fourier seed passes every refinement, or certify its endpoint without
permitting arbitrary restarts? Can one obtain the [R6](research/R6.md) prefix bits
for a fixed rational launch despite repeated returns? Even given fast
positions, [R8](research/R8.md) asks whether the explicit velocity
output always fits a polynomial bit budget at rational dates.
Keep fixed-date state cost separate from the size of launch derivatives.

**TB-56 constructive result.** [R4](research/R4.md) now gives a
[paper proof](paper/coefficient-blocks.pdf) of polynomial bit work in
the dyadic block level `j`, precision and input length. Each solve
compresses an interval of coefficient indices, not a time step.
[Lean](ThreeBody/ParityBlock.lean) checks the Newton tail under a
difference bound and the exact affine coefficient law. Physical-time
inversion still pays for disk depth `b` and endpoint conditioning `g`.

**TB-56 cost barrier.** [R5](research/R5.md) reduces all deep moments
to one unweighted sum. The [paper proof](paper/prefix-state.pdf)
identifies this sum with a distant normalized state up to an invertible
transform and a controlled error. With binary level and varying rational
launch, the sum is PSPACE-hard by reduction from Doron-Arad–Mossel.
[Lean](ThreeBody/PrefixInverse.lean) checks inverse estimates and
[the bridge](foundation/PrefixClock.lean) checks the direct clock search.

**Fixed-launch alternative.** [R6](research/R6.md) now needs only ten
entries of one sum with leading precision multiplier `2/5` for fixed
accuracy positions at integer dates. [§§7–10](paper/capped-date.pdf)
remove the growth assumption. [Turn index §7](paper/turn-index.pdf)
extends arbitrary-precision access to the two surviving-binary classes.

**TB-57 · Time as the only input.** [R15](research/R15.md) gives a
reversible enumerator with answer-independent dates. Its full run
closure cannot embed by positive returns into the proposed signed
shifts. At the exact AW1 triangle and energy, even the squared kinetic
energy is irrational. A fixed rational hard distance test remains open.
[Lean](ThreeBody/FixedTape.lean) · [Comparison](PRIOR_WORK.md#tb-57--a-computer-or-a-prescribed-tape).

**TB-61 · Time bits as an address.** [R16](research/R16.md) constructs
state and two-time error products by reusing blocks with bounded
interpolation weights. One polynomial per duration must approximate
the flow near all relevant starts. Does polynomial constrained growth
give this for Newtonian launches? A rational polynomial oscillator
outside gravity needs exponential width despite linear growth.
[Lean](ThreeBody/BitBlocks.lean) · [Comparison](PRIOR_WORK.md#tb-61--learning-blocks-from-their-starts).

**TB-68 · From charts to common polynomials.** [R16-P](research/R16-P.md)
proves the exact [constructor promise](ThreeBody/BlockPromise.lean)
in Lean from uniform phase retractions, a bounded complex flow tube
and tracking. One quadratic budget covers degree and log height.
Use `Chart.mesh_promise` for R16c or `Chart.physical` for R16d.
[Lean](ThreeBody/ChartPromise.lean) ·
[Comparison](PRIOR_WORK.md#tb-68--from-two-analytic-radii-to-a-common-block-polynomial).

**TB-74 · Local Taylor data and launch derivatives.** [R16-cell](research/R16-cell.md)
derives both learner analytic premises from the same tubes, real flow
identities and bounded solutions on single cells. `Cell.learner`
uses one fixed step depth for either sign and every order.
[Lean](ThreeBody/CellVariation.lean) ·
[Comparison](PRIOR_WORK.md#tb-74--local-polynomial-data-for-the-undamped-lift).

**TB-75 · Coefficient bounds for the source inverse.** [R16-jet](research/R16-jet.md)
proves [Form.Local](ThreeBody/BlockReference.lean) for those same Taylor
data and launch derivatives. `Cell.local_jets` gives a single exponent
for both signs, every address and every order. The physical tube
construction and the bit cost of executing a trial remain open.
[Lean](ThreeBody/JetUniform.lean) ·
[Comparison](PRIOR_WORK.md#tb-75--reference-residuals-in-coefficient-norm).

**TB-63 · No frequency gap at full rank.** [R16a](research/R16a.md)
proves the shared approximation on paper at R12 rank equality,
including five frequencies with nonzero spin. Rational independence
suffices. For each fixed qualifying rational launch the state cost
is polynomial in signed rational date length and precision, with
one product per sign for all integer addresses. The finite strip
condition of date metric §4 also suffices without rank equality.
[Lean](ThreeBody/TorusBlocks.lean) · [Comparison](PRIOR_WORK.md#tb-63--full-rank-without-frequency-separation).

**TB-65 · Exact rational planetary launches.** [R16c](research/R16c.md)
uses real five-tori to bound the flow near them. For some fixed
rational masses and spatial box, a positive fraction of each fine
`2⁻ᴮ` grid admits one polynomial prediction cost through `2^(B/5)`
in both directions, at every precision. The algorithm checks the
actual launch. The proof needs no rational point on a torus.
[Lean](ThreeBody/PlanetaryBlocks.lean) ·
[Comparison](PRIOR_WORK.md#tb-65--exact-mesh-launches-near-planetary-tori).

**TB-71, TB-79 · Five-torus input.** [R16-kam](research/R16-kam.md) applies
the checked cylinder theorem to two fast and three secular pairs.
Lean checks the spatial RPS chart through zero inclination, including
the canonical differential and moving-Sun field. The first canonical
change diagonalizes the full spatial quadratic term. Lean checks the
finite divisors and isolates the quartic inclination correction.
[InclinationJet.five_tori](kam/SpatialKAM/InclinationJet.lean) now
constructs the canonical change using seven harmonics. TB-73 proves the
[Gram expansion](kam/SpatialKAM/ProjectedGram.lean), the three scaled
limits, and [physical five-tori](kam/SpatialKAM/SpatialTorsion.lean)
for arbitrarily small positive rational planetary mass scales.
[Optional Lean build](research/R16-kam.md#reproduce) ·
[Comparison](PRIOR_WORK.md#tb-79--realizing-the-spatial-quartic-generator).

**TB-70 · Learning from launch.** [Binary.launch_only](ThreeBody/BlockComplete.lean)
proves polynomial bit time on a finite binary machine under the
[uniform finite-horizon hypotheses](research/R16-learn.md#8-polynomially-many-trials):
(P), flow, variation and local analytic bounds. From the query alone
it learns the undamped kernel using 22 starts, checks candidates and
returns the first passing certificate. [Execution](research/R16-learn.md#14-the-launch-only-machine)
includes all rejected trials and signed-date readout. The hypotheses
still have to be established for each family of motions.

**TB-69 · Soundness of the compressed check.** [R16-check](research/R16-check.md)
proves in Lean that acceptance implies ordinary existence, uniqueness
and Euclidean error at most `2⁻ᵖ` at a signed date. One certificate
works locally at every ordinary rational launch for each precision.
TB-70 can use [the coefficient bounds](ThreeBody/BlockSlack.lean)
to prove long-time acceptance. [Verifier](ThreeBody/BlockCheck.lean) ·
[Comparison](PRIOR_WORK.md#tb-69--from-a-compressed-residual-to-an-ordinary-arc).

**TB-73 · Integration.** [R16-integration](research/R16-integration.md)
proves the [closed Lean target](ThreeBody/PredictionTarget.lean).
[`PredictionTarget.r16c`](kam/Prediction.lean) gives one polynomial
and one binary machine for a positive fraction of every sufficiently
fine dyadic grid in a fixed cube, through `2^⌊B/5⌋` in both directions
at all precisions. [Reproduce](research/R16-integration.md#reproduction).
[Comparison](PRIOR_WORK.md#tb-73--from-local-checks-to-one-spatial-prediction-theorem).

**TB-67 · One continuous launch cell.** [R16e](research/R16e.md)
gives a paper proof for a positive fraction of closed cells through
`2^⌊B/5⌋` at every precision. Lean checks the [common training](ThreeBody/PredictionNodes.lean),
[complex disk](ThreeBody/BoxDomain.lean), [tensor assembly](ThreeBody/BoxTransform.lean)
and [all-real verifier](ThreeBody/BoxCheck.lean). The [fixed real launch
corollary](research/R16e.md#7-fixed-real-launches-with-dyadic-oracles)
uses `B+p+4` oracle bits with `B≥p`. [Formal scope](research/R16e.md#8-scope-and-reproduction) ·
[Comparison](PRIOR_WORK.md#tb-67--one-certificate-on-a-closed-launch-cell).

**TB-86 · One spatial prediction.** [R16-block](research/R16-block.md)
gives a launch-only proposal for about 43° of inner orbital motion
at `p=32`. The [integer check](research/r16_block.py) passes on one
unit block. [TB-88's Go predictor](cmd/predict/README.md) produced
this forecast and a second spatial one at `T=-13/16`. Both passed
[TB-85's independent Lean replay](research/R16-replay.md). A third
configuration with different masses and a tilted velocity passed at
`T=-1`. [reuse_checked](ThreeBody/BlockReplay.lean) lets nearby launches
and other same-direction dates share a single residual check.

**TB-66 · After frequency drift.** [R16d](research/R16d.md) extends
the date scale to `exp(c 2^(B/m))` on paper. A finite Birkhoff
normal form at the actual transformed action supplies the reference
graph. [Version 2](research/R16d.md#the-local-result-for-a-physical-five-torus)
uses the spin direction to obtain the local bound without planetary
coordinates. The search checks the original motion. Can the longer real
stability on a large open set be transferred to a prescribed lattice?
[Draft](paper/recenter.pdf) · [Lean](ThreeBody/Recenter.lean) ·
[Comparison](PRIOR_WORK.md#tb-66--recenter-after-frequency-drift).

**TB-72 · Many shared time curves.** [R17](research/R17.md) gives
fast individual queries and a linear lower bound on shared time
rank on the same successful planetary grid through `H = 2^B`.
It tests one relative position component at rational dates. The
bound leaves launch-dependent products and nonlinear decoders open.
[Draft](paper/shared-curves.pdf) · [Lean](ThreeBody/SharedCurves.lean) ·
[Comparison](PRIOR_WORK.md#tb-72--shared-time-curves-on-the-successful-grid).

An exact general representation already exists. In the pinned
[SpatialFormula](foundation/three-body-lean/ThreeBody/SpatialFormula.lean),
launch data determine a convergent series, a unique clock inverse and
the ordinary state. [TB-38](PRIOR_WORK.md#tb-38--what-is-general-about-the-state-query)
also gives an exact limit directly in physical time. The dependence
on physical date length remains open for efficient general evaluation.

Start with the [primary-source comparison](PRIOR_WORK.md#research-priorities).
What exact property of the Newtonian flow, beyond existence, uniqueness
and analyticity in a strip, could allow evaluation at a distant date?
For each candidate, identify how it determines the state from launch
alone. Account for any unknown phase, time inverse, coefficient sequence
or continuation data. Renaming the flow or assuming future data leaves
the question open.

## Working order

1. Read primary sources and the relevant formal statements. Compare
   domains, inputs, exact conclusions and hidden evaluation costs.
2. Write a theorem with explicit quantifiers and a derivation, isolating
   the first unproved step. Distinguish exactness from a cost guarantee.
3. Formalize the argument in Lean. Run a small experiment only if it
   checks a named step with a predetermined stopping condition.

The [cost contract](COST.md#contract-tb-10) and [restricted forecasts](PRIOR_WORK.md#parallel-constructive-leads-tb-5254)
are references, not the research queue. Open [archived routes](archive/README.md)
only when a specific argument depends on them.
