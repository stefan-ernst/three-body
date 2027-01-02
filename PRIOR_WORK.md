# Three-body results: prior work and open questions

**No mathematical priority claim.** The ten-scalar reduction and equilateral
solutions are classical, and both have close Lean precedents. The most
specific results worth comparing further are the force commutator test,
the single-coordinate Koopman obstruction and the uniform absolute-error
obstruction on a single parabolic orbit. The contribution we can verify is
an explicit chain of Lean proofs from the same Newtonian equations.

The initial comparison covered [the proofs at `75063ae`](https://github.com/stefan-ernst/three-body/tree/75063ae/ThreeBody).
It now includes the TB-21 review and experiments. Section and equation numbers refer to the linked
preprints. The initial comparison used the external Lean statements. For
subsequent checks [TB-17](https://live.windshift.dev/workspace/TB/item/17)
pins [flyryan's source at `dcfa48c`](https://github.com/flyryan/three-body-lean/tree/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec).
The [Lean bridge](https://github.com/stefan-ernst/three-body/blob/main/foundation/Bridge.lean)
compares the ordinary equations, including the mass normalization and
collision-free domain. This is a targeted check, not a full external audit.
The [guide to results and worked examples](GUIDE.md)
gives our formulas and reproduction commands.

## TB-254 · Must the candidate itself have large rank?

**Before implementation, 2 January 2027.** Test the necessary
small-proposal premise of [R33-D](research/R33-D.md), even with
arbitrary backward witnesses. Stop at a uniform obstruction for
this representation or an explicit missing estimate. Use the
[R20a circle](research/R20a-circle.md) only as ordinary queries
testing that premise; the [Lean circle proof](foundation/EulerCircle.lean)
already gives cheap direct answers there.

* [Krattenthaler Lemma 3](https://arxiv.org/pdf/math/9902004)
  covers the polynomial determinant after clearing row factors.
  Apply it to forward differences of the odd `artanh` coefficients
  at zero clock parameter. [R4](paper/coefficient-blocks.typ)
  gives strictly more than fixed precision on early coefficient
  cells; check that this survives the coordinate conversion and
  perturbation of an entire minor.
* [Berrut–Trefethen (2.1)](https://people.maths.ox.ac.uk/trefethen/barycentric.pdf)
  gives Lagrange interpolation; [SciPy](https://github.com/scipy/scipy/blob/main/scipy/interpolate/_polyint.py)
  implements numerical barycentric evaluation. Mathlib
  `Lagrange.eq_interpolate` and the [pin's exact interpolation
  rows](foundation/three-body-lean/ThreeBody/SpaceWeightRow.lean)
  concern explicit nodes. Instead of algebraic separation or
  numerical interpolation, use an exact extrapolation inequality
  on integer-date nodes of the squared inverse duration. Check
  separation using R20m's actual scaling, not an assumed linear
  dependence on the date. No such node search is charged to a
  predictor: the argument is for a lower bound.

**Result.** [R33-E](research/R33-E.md) rules out polynomial width
for **every** admissible common-denominator proposal at sufficiently
many ordinary integer dates. The same argument applies separately
to the packed odd clock and a transverse position: their normalized
coefficient polynomials agree at zero parameter. No lower bound on
general prediction follows. [Lean](scripts/contracts/ClockMinor.lean)
checks the cleared minor and interpolation implications. The physical
specialization, quantitative estimates and extraction are on paper.

## TB-253 · Contract before checking the binomial recurrence

**Before implementation, 2 January 2027.** Can one certify the
single [R33-C §4](research/R33-C.md#4-one-error-budget-for-the-general-coefficient-solves)
budget without supplying binomial rows? Stop at a costed verifier
or obstruction for the general solves. Test whether a contraction
alone guarantees small data, using perturbations inside that budget.

* [Gosper](https://sites.math.rutgers.edu/~zeilberg/akherim/gosper1978.pdf)
  and [SymPy `gosper_term`](https://github.com/sympy/sympy/blob/master/sympy/concrete/gosper.py)
  seek hypergeometric antidifferences. [Wang (2.1)](https://arxiv.org/pdf/2401.15887)
  gives the recurrence-adjoint telescoping identity. Here the
  coefficients of the sum come from the proposed solution and
  need not be hypergeometric. Use a finite transpose with explicit
  boundary equations. [Harrison's HOL Light formalization](https://www.cl.cam.ac.uk/~jrh13/papers/wz.pdf)
  highlights the difficulty with quotients at zeros; use Pascal
  and the cleared `Nat.choose_succ_right_eq` instead.
* [Becker–Rannacher](https://doi.org/10.1017/S0962492901000010)
  use adjoint weights to control a goal functional. Mathlib
  `Matrix.dotProduct_mulVec`, `Finset.sum_mul_sq_le_sq_mul_sq`
  and the [pin's `observe_dual`](foundation/three-body-lean/ThreeBody/SpaceNewtonTransportImage.lean)
  support the finite pairing identity. None of these comparisons
  supplies a bit bound on compressed witnesses. Expand the squared
  budget first, combine all short offsets at a shared top argument,
  and certify a transpose residual by one square contraction.
  Check exact and approximate options, including operand height.
* Reuse [Krattenthaler's polynomial determinant method](https://arxiv.org/pdf/math/9902004)
  to test the actual translated vector and a scalar backward solve
  on admissible data. A sufficient witness for the whole functional
  need not contain witnesses for the individual entries.

**Coupling endpoint indices.** [DLMF §26.8](https://dlmf.nist.gov/26.8)
gives the falling-product coefficients and recurrence. Compare
Mathlib `descPochhammer_succ_right`, `Nat.stirlingFirst` and
[SymPy `_stirling1`](https://github.com/sympy/sympy/blob/master/sympy/functions/combinatorial/numbers.py).
Use multivariate coefficient comparison to add scaling relations
between adjacent dyadic exponents. Their purpose is to permit
transfer between different cell geometries; even these coefficient
tables must stay on the proof side of the pairing.

**Result.** [R33-D](research/R33-D.md) transfers the scalar budget
to one rectangular transpose system. Two sign tests check even
an approximate witness in polynomial time in its supplied format.
The whole translated vector and an isolated exact backward sum
can still require exponential width on admissible proposals.
Neither forces the size of a joint witness. [Lean](scripts/contracts/MomentDual.lean)
checks row transfers and the transpose inequality. Cost, assembly
and rank obstructions are on paper.

## TB-252 · Signs before normalization

**Before implementation, 1 January 2027.** Given short rational
matrix products for signed integer columns, can we compare one
value, or locate the first failed comparison in a family, without
the product bits? Stop at a costed implication for the general
[R4](paper/coefficient-blocks.typ) solves or a precise batch obstruction.

* [Allender et al.](https://people.cs.rutgers.edu/~allender/papers/slp.pdf)
  place general PosSLP in the counting hierarchy. [König–Lohrey](https://arxiv.org/pdf/1502.04545)
  test polynomial identities for powerful skew circuits with
  randomization. Here the variables are specialized to powers of two;
  formal nonzero does not imply nonzero there. Exploit the **given
  digit-index factors**, absent in the general straight-line problem.
  [FLINT Horner](https://github.com/flintlib/flint/blob/main/src/fmpz_poly/evaluate_horner_fmpz.c)
  and pinned [`SpaceSharedHorner`](foundation/three-body-lean/ThreeBody/SpaceSharedHorner.lean)
  read explicit coefficients. Use the [R33-B](research/R33-B.md)
  prefix learner and geometric rank bound instead. Prove that even
  a guess skipping the irreversible sign threshold never makes the
  learner retain a large integer.
* [Kliesch–Gross–Eisert Thm 4](https://arxiv.org/pdf/1404.4466)
  establishes NP-hardness for bounded matrix-product positivity;
  [de la Higuera–Oncina](https://aclanthology.org/W11-2904.pdf)
  discuss related most-probable-string hardness. Check the precise
  signed-column and rounding interfaces by counting false clauses.
  Separate identity batches by sum of squares, using
  [QTT convolution §4.3](https://files-www.mis.mpg.de/mpi-typo3/preprints/2011/preprint2011_36.pdf)
  and Mathlib `Finset.sum_eq_zero_iff_of_nonneg`.
* [Smetana–Zahm–Patera §1](https://arxiv.org/pdf/1807.10489)
  recall the dual residual / stability estimate and develop randomized
  estimators. Here use R4's explicit stability and finite differences
  for a deterministic sufficient squared residual test on **all**
  binomial equations. Check the extra precision and denominator
  requirements; verification alone does not discover the coefficients.

**Size check before publication.** [Krattenthaler Lemma 3](https://arxiv.org/pdf/math/9902004)
gives a product determinant after clearing factorials; Mathlib
`Matrix.det_vandermonde` supplies the polynomial evaluation model.
The pin's [`SpaceJet.discCoeff_mul`](foundation/three-body-lean/ThreeBody/SpaceJet.lean)
uses the factorial identity, and [FLINT `bin_uiui`](https://github.com/flintlib/flint/blob/main/src/fmpz/bin_uiui.c)
returns an explicit integer. Check the actual fixed-top R4 binomial
tables for a rank obstruction by contracting the raw column track.

**Result, 2 January.** [R33-C](research/R33-C.md) gives a deterministic
polynomial sign test in the supplied binary-index representation,
including exact cancellations. It finds the first failed equality
in a batch. Detecting failed inequalities is NP-complete even for
synchronized projective truncation. A squared residual suffices
for all R4 cells, but exposing exact binomial tables in this
verifier costs exponential width on R33-A inputs, even before
normalization. [Lean](scripts/contracts/ColumnSign.lean) checks
the skipped-exit argument, rank specialization, squared contraction
and residual inequality. The bit algorithm, hardness, application
and size obstruction are paper results.

## TB-251 · Checking word arithmetic without a positional launch

**Before implementation, 1 January 2027.** Can one find and check
the first wrong operation in the unsupplied R20m coefficient solves,
including rounding, without expanding the launch fractions and
radicals or charging a separate rank for long multiplication carries?
Stop at a general discovery implication and identify its size premise.

* [Myasnikov–Ushakov–Won §9.1](https://arxiv.org/pdf/1006.2570)
  already exhibit short power circuits whose quotient by three
  needs many terms. [Shewchuk](https://people.eecs.berkeley.edu/~jrs/papers/robustr.pdf)
  uses radix-two expansions for exact sums and products. Neither
  justifies sparsity after division. In light of [R33-A](research/R33-A.md),
  keep ratios as pairs in a fixed radical algebra, including
  coefficient zero. [FLINT qqbar](https://flintlib.org/doc/qqbar/index.html)
  instead uses minimal polynomials and isolating balls.
  [Berkowitz](https://cs.uwaterloo.ca/~r5olivei/courses/2021-winter-cs487/berkowitz-paper.pdf)
  gives division-free determinants over commutative rings;
  [Basu Thm 2.27](https://arxiv.org/pdf/1409.1534) gives fixed-format
  sign elimination. Use these to keep the actual positive embedding
  and test a truncated pair before accepting it. Mathlib's
  `Real.exists_rat_eq_convergent` (Legendre) also lets a short exact
  rational survive even a long unreduced determinant quotient.
* [Kazeev–Khoromskij–Tyrtyshnikov §§4.3–5](https://files-www.mis.mpg.de/mpi-typo3/preprints/2011/preprint2011_36.pdf)
  contract supplied QTT factors for convolution, before integer
  normalization. [Brent–Zimmermann ch. 1](https://arxiv.org/pdf/1004.4710)
  give ordinary word algorithms. [Buna-Marginean et al. Thms 4.2–4.3](https://arxiv.org/pdf/2310.14725)
  decide integrality of rational weighted automata and learn with
  queries; compare [Aristote et al.](https://arxiv.org/pdf/2504.16596).
  We can restrict a rational product to a prefix before testing
  integrality. We need the *least* failure and correct values from
  the calculation, with bit bounds in actual table ranks.
* The [pin dcfa48c](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  supplies the series/readout theorem; [ParityBlock](ThreeBody/ParityBlock.lean)
  checks parts of [R4](paper/coefficient-blocks.typ).
  [DigitalTrace](ThreeBody/DigitalTrace.lean) counts mistakes over
  fields. None checks an unexpanded arithmetic compiler.
* **Decision.** Interleave a tilted column coordinate with R33's
  tape cone. Verify a product column by one exact convolution,
  a bit and an integral carry. Bound auxiliary carry rank by a
  two-term split of the geometric prefix kernel, used only for
  existence. Formalize the discrete carry and cut steps. Charge
  the actual word and control ranks including all failed trials.
  No special family or orbit experiment.

**Limit of the implication.** [Harvey §3](https://arxiv.org/pdf/0712.4046)
and the [pinned `mulZ_eq`](foundation/three-body-lean/ThreeBody/SpaceNewtonMultiply.lean)
separate convolution coefficients by a sufficiently large stride.
Read one low bit per coefficient to expose the Walsh inner-product
matrix ([Alman–Williams](https://arxiv.org/pdf/1611.05558)). This
tests whether a bound from operand ranks alone could finish the
word argument; it is not a claim that a Newtonian solve has those
operands.

**Result.** [R33-B](research/R33-B.md) gives `poly(Q+R)` discovery
on paper for the projective word program, with `R` the actual
rational cut ranks of stored integer bits and control, including
rounding and failed trials. The prefix-restricted integrality and
convolution tests find first errors. Carry rank is bounded from
raw **and output** ranks, while packing disproves generic closure
from the factors alone. [Lean](scripts/contracts/WordCarry.lean)
checks the integer-span criterion, forced columns, multiplication
and the two-term cut estimate. Bounds for the stored words remain
open.

## TB-250 · Can a long ordinary dyadic seed have small binary ranks?

**Before implementation, 1 January 2027.** Test the general R33-A
step that a direct bit layout of the R20m launch vector at working
precision permits polynomial binary cut ranks. Stop on a proof or
counterexample for that representation. Use an ordinary rotating
query only to test this step, not as a new prediction project.

* [López–Stoll §3](https://math.colgate.edu/~integers/m28/m28.pdf)
  give the binary period of `1/3^k` and study finite word counts.
  Distinct rows alone would only give a logarithmic rank bound.
  [Vysotsky–Rakhuba](https://arxiv.org/pdf/2205.04335) bound QTT
  ranks of inverses of banded complex circulants. Here the matrix
  is a cut through a single **digit string** over the binary field.
  [R33](research/R33.md) gives both the rank measure and the
  polynomial cost of extracting a bit slice by a small read graph.
* [Ferrario §2](https://arxiv.org/pdf/2006.13049) gives the collinear
  inverse central-configuration equations. Solve the three-body
  differences with a prescribed perimeter fraction of odd denominator
  `3^k`. Check positivity, integer costs, gap, spin and the *required*
  depth of [R20m §5](research/R20m.md#5-access-from-the-original-query).
* [GMP integer export](https://gmplib.org/manual/Integer-Import-and-Export.html)
  supports ordinary positional words. The [pin at dcfa48c](foundation/three-body-lean/ThreeBody/SpatialDyadic.lean)
  specifies integer midpoints and radii at common precision, not
  their physical layout or a rank estimate. Neither requires this
  particular seed. Mathlib's `Function.minimalPeriod` and
  `Nat.multiplicity_pow_sub_pow` supply period and valuation lemmas.
* **Decision.** Use power-of-two blocks large enough to contain a
  period. Rotation by one block has odd prime-power order on the
  rows. Count full orbits outside the shorter-period subspace, then
  use the valuation of `4^d−1` to lower-bound rank. Check this step
  in Lean. Bound the cost of projecting the digits both on a tape
  and in a direct layout. No conclusion about unexpanded fractions,
  alternate digit systems or all exact-input algorithms.

**Result.** [R33-A](research/R33-A.md) rules out polynomial ranks
for a working-precision positional seed readable by the R33 paired
graphs. The cut through the digits of `a/(2a+1)` with `2a+1=3^(n+2)`
has rank at least `3^n` ([Lean](scripts/contracts/DigitPeriod.lean)).
On paper integer rotating queries force that many digits of a
perimeter fraction with `Q=Θ(n+1)`, even at fixed output precision.
The shift acts on the entire row space; word counts alone would not
give this bound. The pinned enclosure specification does not require
this read interface. Move to verification with unexpanded operands.

## TB-249 · Learning a computation at the exact rational input

**Before implementation, 1 January 2027.** Can a single digital
computation be recovered from the launch alone at cost polynomial in
its address length and exact binary cut ranks? A common answer on a
ball is no longer a premise. Stop at a general discovery theorem for
a specified causal representation and identify the missing size bound.
No short-trace assumption disguised as an input, orbit experiment or
special-family test.

* [Bergadano–Varricchio, EuroCOLT 1995](https://doi.org/10.1007/3-540-59119-2_193)
  already state polynomial learning of rational weighted automata
  given alphabetically minimal counterexamples (publisher abstract).
  [Birkendorf–Böker–Simon](https://www.ruhr-uni-bochum.de/lmi/birkendorf/mincex_long.ps.gz)
  consider smallest counterexamples for deterministic automata.
  [Kiefer, Props 2.1–2.2](https://arxiv.org/pdf/2009.01217) compute
  forward bases and test a *given* weighted automaton for zero.
  [Oseledets Thm 2.1](https://users.math.msu.edu/users/iwenmark/Teaching/CMSE890/TENSOR_oseledets2011.pdf)
  gives representations from unfolding ranks. We need a binary-field
  bit bound and the teacher **from the calculation itself**.
* [Gosper](https://gwern.net/doc/cs/cellular-automaton/1984-gosper.pdf)
  and [Golly HashLife](https://golly.sourceforge.io/Help/Algorithms/HashLife.html)
  reuse repeated cellular patterns. Here distinct blocks can be linear
  combinations. [R30-I](research/R30-I.md) learns approximate real
  histories with a growth budget. [R20i](research/R20i.md) has a
  checked binary evaluator; the pin `dcfa48c` [SpatialFormula](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  gives a single series and clock, not a rank bound for bit operations.
  Use [R20m §5](research/R20m.md#5-access-from-the-original-query)
  for a coefficient-based paper program with logarithmic runtime
  bounded by `O(Q)`. Neither this nor the pinned formula limits
  the descriptive size of its scratch arithmetic.
* **Decision.** Put a one-tape computation in interleaved causal
  coordinates. Evaluate Boolean local defects on a proposed binary
  matrix product and find the first nonzero address by span tests.
  Fit each child row on just its revealed initial segment from
  earlier complete rows. Charge a mistake to a child of a permanently
  independent parent: at that child the successive residual rows
  have distinct leading positions. Check these rank and causality
  implications in Lean. Include every trial, precision bit, clock
  comparison and the cost of locating the halt.

**Result.** [R33](research/R33.md) gives a paper bound `poly_M(Q+R)`
for a fixed implementation of the single-launch coefficient program,
with `R` the maximum binary cut rank of its computation through halt
in interleaved causal coordinates. Forward-space tests produce the
teacher; the layered learner needs at most `2b(R+1)²` corrections
for `b` address bits. [Lean](scripts/contracts/DigitalTrace.lean)
checks first defects, row inheritance, promotion and the correction
count. Neither the automata results nor the real coefficient estimates
bound the ranks of scratch bits. Establishing such a bound or giving
cheaper causal arithmetic is the remaining step.

## TB-248 · Can one large derivative force a different physical answer?

**Before implementation, 31 December 2026.** [R31-C §5](research/R31-C.md#5-the-rational-test-that-remains)
needs finite separation at short rational dates on a restricted launch
set. Does large tangent growth suffice if we can choose an earlier
readout? Stop at that implication, including the cost of changing dates
and the ordinary-competitor condition. No orbit or family experiment.

* [Climenhaga–Pesin, Theorems A–B](https://arxiv.org/pdf/1303.2375)
  give local manifolds under effective hyperbolicity with a splitting,
  angles and regularity estimates. The scalar [Lyapunov exponents and
  sensitive dependence](https://doi.org/10.1007/s10884-010-9169-y)
  also distinguishes ordinary and strong exponents. Here we have
  analytic maps, just one final norm, and a choice of prefix. The
  quadratic argument in [R18-capture §5](research/R18-capture.md)
  pays for all subinterval propagators.
* [R16g §2](research/R16g.md#2-three-estimates-used-in-both-directions)
  and [ReturnSampling.inside](ThreeBody/ReturnSampling.lean) use one
  three-lines estimate. Mathlib `Analysis.Complex.Hadamard` supplies
  vector-valued interpolation, `Schwarz` the central derivative bound.
  **Decision:** restore the same complex norm at every step by keeping
  a fraction `h/(1+h)` of the preceding strip if the real norm is
  smaller by `exp(−h)` and one complex step costs at most `e`.
* [Fleischer–Knauf Thm 2.5](https://arxiv.org/pdf/1802.08564) is a
  collision-null statement on energy surfaces, insufficient on a
  lower-dimensional analytic arc. [Zhao §3](https://arxiv.org/pdf/1308.2484)
  regularizes at fixed negative energy. Compare the pin `dcfa48c`
  [binary data](foundation/three-body-lean/docs/drafts/collision_trace_inverse.md)
  and [R20m §§3–5](research/R20m.md#3-the-time-spent-on-a-turn).
  Use quadratic binary minima and analytic continuation on a connected
  arc with ordinary end sections instead. Transfer launch identities
  across dates by taking minors on the patch, and estimate clock drift
  by adding local errors after each physical readout. Verify the price
  without a minimum interior pair gap, including any total compression
  loss. The existence of rapid growth at short rational pins is a
  separate question in TB-247.

**Grid extension before implementation.** Can one test the *full*
physical derivative rather than find the right tangent vector?
[R16m](research/R16m.md) uses symplecticity to preserve rank and
[R20d-torus](research/R20d-torus.md) integrates a shear in a transported
frame. Neither provides such a frame on arbitrary rational queries.
Compare the pin's [regular value argument](foundation/three-body-lean/docs/drafts/generic_inertia.md)
for a different observation map. Use Sard and [Basu Thm 2.27](https://arxiv.org/pdf/1409.1534)
(including the integer coefficient-size estimate) to remove critical
integral values on the grid. On moderate ordinary sections use volume
preservation for the eight-dimensional restricted determinant and sum
the normal-to-tangent errors after pulling back. Stop at the resulting
derivative criterion, not an estimate of growth on the grid.

**Result.** [R31-D](research/R31-D.md) proves the finite implication
on paper. Log derivative on the common patch costs at most
`poly(B+D)+O(m+(1+S)/h)` if all chosen readings succeed; off the
grid exception the **full** physical derivative costs
`O(B+m+(1+S)/h)` in log. This uses neither a hyperbolic splitting
nor a long second variation. Local analytic contact equations imply
density on the actual arc. The `Z` charge remains at zero spin.
[Lean](scripts/contracts/PrefixStrip.lean) checks strip propagation,
density under the local equations, drift and the shear sum. The
existence of sufficiently fast growth on short pins remains open.

## TB-247 · What can launch equations exclude on a rational grid?

**Before implementation, 31 December 2026.** The necessary condition
in [R31-B §5](research/R31-B.md#5-what-every-accepted-proof-must-tolerate)
requires a rational pin, but allows a real competitor. Can the
equations exclude nearby starts on the same classical level at most
short rational pins? Stop at a uniform reduction of this quantifier
and identify any physical instability estimate still needed. No
rounding of R31-A, restricted-family project or trajectory experiment.

* [Julliard-Tosel, Generalized Bruns theorem](https://doi.org/10.1023/A:1008346516349)
  concerns algebraic integrals on phase space, not an individual
  rational orbit. [R24 §§4,7](research/R24.md#4-the-generic-newtonian-level)
  passes to the generic centered level and obtains dense finite tests
  using Taylor minors. [R20a-jet](research/R20a-jet.md) computes
  equations in reciprocal coordinates. Neither gives the size of
  the exceptional set for R20m's date-dependent algebraic lift.
  [SpaceData](foundation/three-body-lean/ThreeBody/SpaceData.lean)
  at `dcfa48c` uses a different covering by roots and momenta.
* [Bostan–Dumas Thm 2](https://specfun.inria.fr/bostan/publications/BoDu09.pdf)
  treats formal series. Compare the differential-field proof
  [abc-lean, iterateWronskian_ne_zero](https://github.com/lsernau/abc-lean/blob/main/src/Lib/Derivation/Wronskian.lean)
  and the local minimal-support argument [Synchronized.independent](ThreeBody/Synchronized.lean).
  [FormatGrid.zeros](ThreeBody/FormatGrid.lean) uses Mathlib's
  Schwartz–Zippel bound for a supplied polynomial. [Basu Thm 2.27](https://arxiv.org/pdf/1409.1534)
  allows polynomial degree loss at fixed dimension; it does not on
  its own identify the correct local branch after projection.
* **Decision.** Use one physical Wronskian in eight free coordinates,
  before choosing the signed date. Eliminate the lift by a fixed
  radical tower on the classical level and cancel the lowest power
  of a nonzero analytic germ before restricting to the orbit. Price
  the norm of the determinant, rational grid exceptions and local
  chart size. This would transfer a sufficiently prevalent instability
  on classical levels to R31-C; it would not establish such instability.

**Extension before implementation, same item.** The grid can miss
an exceptional rational pin. For *every* pin test whether a bounded
increase in degree gives a regular local patch and settles the
one-dimensional case. [R20a-jet §2](research/R20a-jet.md#2-a-stopping-test-using-two-linear-solves)
warns against stopping at successive equal jet ranks; that is not
the proposed test. Use Binyamini Cor. 1 first for polynomial tangent
fields of a selected minor, then along the lifted Newtonian field
for a larger gradient minor. Transport the differential rows by
the variational matrix before comparing ranks. This concerns smooth
germs at the pin, not the univariate witness in the foundation's
[SpaceRarityBezout](foundation/three-body-lean/ThreeBody/SpaceRarityBezout.lean).
Stop at an effective local reduction; neither finite order nor
local regularity prices long transverse motion.

**Result.** [R31-C](research/R31-C.md) gives a polynomial degree
increase to a smooth locally invariant patch at every pin. The
one-dimensional case has the required stability by a time shift.
On grids with `H` choices per axis at most a `C(1+D)¹⁶/H` fraction
can need extra local restrictions through degree `D`, uniformly in
date. Bruns is used on the generic field before specialization;
neither the grid argument nor the multiplicity bound supplies long
physical separation on short rational pins. [Lean](scripts/contracts/GermGrid.lean)
checks the Wronskian, chart cancellation, grid transfer and patch
induction under the stated inputs. The uniform TB-247 question
remains open.

## TB-246 · Mean clocks on mixed endpoint transfers

**Before implementation, 30 December 2026.** For the ordinary rational
query of [TB-245](research/TB-245.md), can we price discovery by the
smallest weak certificate along **one** successful clock inversion,
without supplying the probes, polynomials or intervening orbit?

* [SpatialFormula](foundation/three-body-lean/ThreeBody/SpatialFormula.lean#L50-L70)
  at `dcfa48c` provides the inverse-clock representation. The bounded
  field of [R20m §§4–5](research/R20m.md#4-a-bounded-polynomial-field)
  is a paper input. [TMJets21a](https://github.com/JuliaReach/ReachabilityAnalysis.jl/blob/00760867ac82bbf3aa448e34b9d2e5f4c998aa4c/src/Algorithms/TMJets/TMJets21a/post.jl)
  integrates and stores successive reach sets. Neither that flowpipe
  nor the [auxiliary function approach](https://arxiv.org/pdf/1907.10997)
  (2.5) gives the desired many-turn cost. R20m §7 obstructs one
  polynomial in the absolute label, not a separate relation per scale.
* [R31 §§3–5](research/R31.md#3-cost-of-finding-the-prices) and
  [EndpointPrice](ThreeBody/EndpointPrice.lean) price fixed physical
  links, not discovery of their clock inverse. [Binyamini Cor. 1](https://arxiv.org/pdf/1406.1858)
  bounds finite vanishing order at a nonsingular polynomial germ;
  use the full kernel over the launch number field, with an explicit
  stationary case. [Basu Thm 2.27](https://arxiv.org/pdf/1409.1534)
  prices real elimination with fixed variable counts, **after** fixing
  candidate coefficients. Use [BJ](foundation/three-body-lean/docs/drafts/polynomial_collapse.md#a-search-using-only-polynomial-bit-work)
  for rounded rational ellipsoids. Neither result bounds weak size.
* **Decision.** Average the two means at each join, allow only fixed
  premises, and spend slack by translating each level. Use overlapping
  dyadic brackets so that all surviving paths can be merged by interval.
  Stop after testing whether this really prices one weak path, whether
  [the rational rotation](research/R20a-circle.md) escapes with automatic
  restrictions, and whether [R31-A](research/R31-A.md)'s same-closure
  obstruction survives distinct physical times at the same probe.
  No orbit experiment or extension to another family.

**Result.** [R31-B](research/R31-B.md) prices discovery on a single
unknown weak path in `poly(L+p+1+g+log(1+S)+W)` on paper. At most two
intervals survive per root and scale. R20l bounds the log duration by
`O(1+L)` at nonzero spin. A second use of Binyamini at the competing
start removes all grid assumptions from a necessary stability test:
the last two signs and one state imply accuracy near the pinned lift
relative to a polynomially larger germ kernel at launch. Degree two
suffices to escape on the rational rotation. R31-A survives every
restriction but has real input. No general rational `W` bound or
counterexample is obtained. The [Lean checks](scripts/contracts/MeanTransfer.lean)
cover finite implications, not the physical lift or the cost proof.

## TB-245 · Paying for turns without a binary clearance

**Before formalization, 30 December 2026 (TB-240, TB-223, TB-226).**
For *every* ordinary rational query can one replace the value of `B`
in [R20l](research/R20l.md) by the number of direction changes of
[R30-E §1](research/R30-E.md#1-statements), retaining only logarithmic
total compression and terminal gap losses? Stop at this implication
and its cost for the two verification formats. A bound charging every
turn cannot settle uniform polynomial time: test the rational rotation.

* [Moeckel–Montgomery (95)](https://arxiv.org/pdf/1202.0972)
  regularize binaries and rescale size in the planar problem.
  [Antoñana–Chartier–Murua, Lemma 1](https://arxiv.org/pdf/2001.01221)
  controls complex displacement before a singular denominator;
  [Huayno](https://github.com/amusecode/amuse/blob/main/src/amuse_huayno/src/evolve_kern.cl#L100-L132)
  uses crossing and free-fall times for numerical steps. Neither those
  steps nor [R20k](research/R20k.md)'s bounded polynomial field cross
  contact at finite cost. At dcfa48c [SpaceData](foundation/three-body-lean/ThreeBody/SpaceData.lean)
  and [SpatialFormula](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  give the spatial continuation and inverse, not a turn budget.
  [R20l §3](research/R20l.md#3-a-single-polynomial-system-from-the-spatial-lift)
  controls the spectator momentum but rescales the generator by a
  power of a worst-case bound. [ProjectedClock](ThreeBody/ProjectedClock.lean)
  and R30-E control the rate away from the two ends of each piece;
  integrating their simple pole directly needs a clearance.
* [Fantuzzi–Goluskin (2.5), Thm 2.1](https://arxiv.org/pdf/1907.10997)
  use auxiliary functions on time and state, under confinement and
  neighborhood existence. [EndpointPrice](ThreeBody/EndpointPrice.lean)
  tests all triples without a time label. [R20d §3](research/R20d.md#3-a-scalar-that-survives-a-noisy-physical-step)
  only controls a tube; [R20a-jet](research/R20a-jet.md) gives exact
  restrictions but no such containment. [R30-I](research/R30-I.md)
  prices widths and physical growth separately. Compare also
  [R30-O §1](https://github.com/stefan-ernst/three-body/blob/e6514e2b2fdda078b38c62a5d0b8971b25db4083/research/R30-O.md)
  on the growth forced by its tested forms.
* **Decision.** Use a spatial pair's eccentricity vector and energy
  to cancel the binary pole; glue three charts by polynomial weights.
  Normalize the *pair* speed separately from the spectator. Test the
  small-mass limit, all off-chart derivatives and clock continuation.
  Combine the interior simple pole with a two-thirds power bound,
  then transfer [R4](paper/coefficient-blocks.typ). Check whether a
  scalar potential telescopes at every join, including unrelated
  states, and what adding time costs. Do not transfer lower bounds
  between the clocked, stationary and compressed-history formats.
  No numerical tests or new family.

**Result.** [R20m](research/R20m.md) gives the direct promise cost
`poly(L+p+1+g+Z+N)` on paper. The integrated estimate uses the
second, integrable pole from binary regularization together with
R30-E's simple pole. The new field has bounded coefficients even at
arbitrarily small positive mass ratios. A time-labelled scalar proof
and a global history polynomial share this budget; both can require
degree linear in elapsed time. The exact-circle restrictions help
mixed prices but cannot fix pure scalar transport. The [contract](scripts/contracts/TurnBudget.lean)
checks pair cancellations, integration given both rates and the
continuous-label rotation test; gluing, the physical comparison and
discovery costs are paper results. The [decision](research/TB-245.md)
retains the many-turn, zero-spin compression and Size questions.

## TB-240 · Removing the closest binary passage from the direct cost

**Before formalization, 24 December 2026.** Can the promise version
of [R20k](research/R20k.md) avoid charging for the depth of *any*
intervening binary pass, with an absolute polynomial for all positive
mass ratios and **logarithmic** sensitivity to total compression?

* [Moeckel–Montgomery §7, especially (95)](https://arxiv.org/html/1202.0972v1)
  combine planar regularization with McGehee scaling. They also
  flag finite scaled escape time. The [pinned spatial lift](foundation/three-body-lean/ThreeBody/SpaceData.lean)
  has a different gauge. [Variance](foundation/three-body-lean/ThreeBody/SpatialVariance.lean)
  describes its momenta, [Reserve](foundation/three-body-lean/ThreeBody/SpatialReserve.lean)
  controls spin and [SpaceArithField](foundation/three-body-lean/ThreeBody/SpaceArithField.lean)
  implements the sphere field. Its meter charges powers of the
  inverse perimeter, even using [VirialClock](foundation/VirialClock.lean).
* The pin's drafts [AA](foundation/three-body-lean/docs/drafts/fast_forecast.md),
  [AE](foundation/three-body-lean/docs/drafts/entire_clock.md) and
  [AL](foundation/three-body-lean/docs/drafts/intrinsic_length.md)
  use consecutive regularized charts and can skip tight binary
  revolutions. Their constants assume compact positive mass ranges.
  [R30-E](research/R30-E.md) and [R30-K §7](research/R30-K.md#7-why-fast-flybys-do-not-evade-the-obstruction)
  treat arbitrary ratios, but their clocks still diverge on approach
  to binary contact. [R8-B](research/R8-B.md) prices the integrated
  potential, not the integral weighted by inverse square root of size.
* **Decision.** Normalize the pin's three roots by square root of
  perimeter before compactification. Control scaled momenta from
  endpoint dilation and spin by a two-sided Sundman comparison.
  Integrate the derivative of scaled dilation against log size to
  price the new clock. Transfer [R4](paper/coefficient-blocks.typ)
  without stepping the physical orbit. Test binary continuation
  versus domain certification, escape, zero spin, and all costs of
  inversion. No restricted applications or numerical experiments.

**Result.** [R20l](research/R20l.md) obtains the direct promise
bound `poly(L+p+g+B+Z)`. The [contract](scripts/contracts/PerimeterClock.lean)
derives the two radial derivatives from Cartesian Newton and checks
the maximum principle and weighted potential estimate with explicit
energy, reserve and constant hypotheses. The pin's gauge variance
and the [R8-B](research/R8-B.md) exterior identity bound the scaled
momenta. The physical construction, transfer of R4 and costs are
paper results. This avoids the clearance charge in R20k, at the
expense of losing its ordinary-domain verification. It can still
charge every binary revolution, unlike AL. For [Side](research/R8-A.md)
the result is single exponential in input length at nonzero spin.
At zero spin `Z` remains; the [R8-C](research/R8-C.md) criterion
for terminal height does not price total compression in the interior.

## TB-240 · Paying for relative motion

**Before formalization, 24 December 2026.** Can the whole cost on
every ordinary input be bounded by one polynomial in input length,
precision and the integrated speed of the three relative vectors
divided by their respective lengths? This last quantity is a cost
parameter only. It includes turns and changes of log scale.

* [Antoñana, Chartier and Murua, §§4,6, (39), (64)–(67)](https://arxiv.org/html/2103.12839v3)
  obtain uniform analytic strips using relative speeds and bounds
  on **individual** accelerations. A large common pull divided by a
  short edge can overcharge the tide. [Huayno's timestep kernel](https://github.com/amusecode/amuse/blob/main/src/amuse_huayno/src/evolve_kern.cl#L100-L132)
  already combines the pair crossing and pair free-fall scales, with
  step corrections, for numerical integration. Neither comparison
  supplies a bound on certified endpoint bit work in relative length.
* The [pin](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  has an exact disk formula with regularized binary contacts.
  [R4](paper/coefficient-blocks.typ) gives a paper solver polynomial
  in disk depth and readout losses; [ParityBlock](ThreeBody/ParityBlock.lean)
  checks the parity model and affine dependence. The pin's clock can
  charge the eighth power of elapsed time even at uniform speed.
  [R20i](research/R20i.md) proves termination on the ordinary domain;
  [R20j](research/R20j.md) rules out its uniform polynomial clock.
* **Decision.** Use the pair scales and a date term. Factor the exact
  tidal difference before normalizing, to obtain a bounded polynomial
  field even for unbounded mass ratios. Test cancellation against the
  longest edge, then integrate the normalized acceleration against
  the velocity to charge gravity to actual relative motion. Check
  both clock ends, readout conditioning and the cost of failed probes.
  No orbit samples or experiments. Even a successful estimate must
  address the distinction between length and its binary logarithm.

**Result.** [R20k](research/R20k.md) derives `S=Θ(1+V)` for the
pair clock with a horizon term. The [contract](scripts/contracts/RelativeLength.lean)
checks radial noncancellation and the integrated bound under the
stated projection and rate hypotheses. Unlike the pin, this clock
puts first collision at infinite scaled distance. The physical lift
and transfer of R4 to a `poly(L+p+1+V)` direct bit bound are on paper.
Section 4 bounds the radius loss for arbitrary ordinary queries;
R20j shows sharp linear dependence in `V` bits. [R8-A](research/R8-A.md)
still leaves the integer sign and terminal size questions open:
large `V` can occur even with small output and cheap exact prediction.

## TB-240 · Does early block success cover the ordinary domain?

**Before formalization, 23 December 2026.** [R20i](research/R20i.md)
gives one verified machine. A run faster than elapsed time entails a
passing [block trial](ThreeBody/BlockSchedule.lean) of index at most
the step count. Does such a trial always exist at polynomial cost?

* The [pinned AA draft](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/fast_forecast.md#an-input-precision-obstruction)
  and [EulerPrecision](foundation/EulerPrecision.lean) give a lower
  bound for approximate input oracles. An exact rational input has
  no such uncertainty. [R20a-circle](research/R20a-circle.md) uses
  the same exact launch to obstruct a different verifier by switching
  at the first cell. Its short circle proof rules out interpreting
  that obstruction as inherent endpoint cost.
* [CAPD's rigorous ODE interface](https://capd.ii.uj.edu.pl/html/odes_rigorous.html)
  propagates an initial set, which can be a point.
  [BlockReplay](ThreeBody/BlockReplay.lean) permits reuse given a
  successful second test. Neither says that *every* passing
  [BlockCheck](ThreeBody/BlockCheck.lean) necessarily covers a
  ball whose radius can be priced from the proof word.
* **Decision.** Use strict rational slack in `budget` to enlarge
  the launch error in `Arrays.residual` even when the checker input
  is exact. Bound the reciprocal of the permitted increment by
  `BlockLearn.Bits` arithmetic on the actual header. A real second
  solution is a witness against the certificate, never a second
  algorithm input. Check all three reciprocal coordinates, the
  possibility of arbitrarily little slack, and the schedule's
  pairing cost. Apply [EulerSwitch](foundation/EulerSwitch.lean)
  only to decide the universal early-success claim, then stop.
  No external hardness assumption or numerical experiment is needed.
  [R15-A](research/R15-A.md) instead depends on physical hardness
  estimates; [R31-A](research/R31-A.md) allows computable-real inputs.

**Result.** [R20j](research/R20j.md) refutes universal early block
success. The [signed contract](scripts/contracts/Direct.lean) prices
nearby starts from the actual wire and both branches of the schedule.
Unlike the oracle and first-cell arguments, the [machine contract](scripts/contracts/EulerOrder.lean)
requires termination and `N ≤ 18 floor(√t)+13` for the same R20i
implementation at precision 88 on the fixed exact launch. The
quadratic time bound uses the pairing schedule; the linear proof
length obstruction is independent of discovery. The extension to
arbitrary common answers on rational balls in §4 is on paper. A
general algorithm exploiting the exact point remains open.

## TB-239 · Finding reuse in one short return

**Before implementation, 23 December 2026.** Can a calculation from
launch on one bounded arc imply [R32-A](research/R32-A.md)'s long
widths, without assuming either widths or long-time stability?

* [R20d-cycle](research/R20d-cycle.md) uses an exact relative return
  for a vertical metric. [R17c](research/R17c.md) refines a spectral
  seed by marking the correction order. Here the unknowns should be
  just a duration, rotation, centre and change of scale. The
  [pin](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialCongruenceOrbit.lean)
  classifies exact observation ambiguities. Neither equality of
  instantaneous sides nor one nearly matching state bounds iteration.
* [Biscani–Izzo](https://arxiv.org/pdf/2105.00800) and
  [heyoka](https://github.com/bluescarni/heyoka/blob/b8ad4b3b6057fb1f895ed76245cda3089a3233d3/include/heyoka/taylor.hpp#L579-L649)
  provide Taylor stepping and numerical map evaluation.
  [Wu–Li §2, Thm 2.1](https://arxiv.org/html/2610.35824v1#S2)
  truncate a forced quadratic Carleman lift in a contractive regime;
  their quantum output costs linearly in the iteration count. A
  gravitational map may shear and have neutral multipliers.
  [Basu Thm 2.27](https://arxiv.org/pdf/1409.1534) gives polynomial
  bit bounds for real quantifier elimination in fixed dimension;
  the number of searched variables must stay fixed as accuracy rises.
* [Hu–Long–Sun Cor 1.3, Prop 1.4](https://arxiv.org/pdf/1206.6162)
  separate elliptic and hyperbolic essential planar returns, not
  the cost of nearby spatial queries. Use this to test the general
  criterion, accounting for the Kepler shear and both vertical modes.
* **Decision.** Search on a local polynomial approximation for a
  complex ellipsoid on which the return minus its central value grows
  by at most `1+O(1/N)` and the central shift costs `O(1/N)`.
  Mark that translation and launch offset together; use Schwarz to
  keep the marked iterates inside, then power the finite substitution
  on jets. Derive arbitrary-cut widths by allowing two short durations
  for the residual lag. Check the analytic and composition steps in
  Lean. No experiments. Failure of the test will not imply hardness.

**Scope check.** [Equilateral](ThreeBody/Equilateral.lean) already
collapses the relative force to a scalar depending only on total mass.
Use a rational equilateral triangle in a tilted plane and a rational
tangential speed below circular. With the same total mass, compare
Hu–Long–Sun's two cases on **identical** launches and relative
histories. Check the rational shape identity in Lean. This separates
the response assumption from the information in the central record.

**Result.** [R32-B](research/R32-B.md) derives ordinary existence,
polynomial bit prediction of the full state and aligned widths from
a local test. The first tidal matrix plus an analytic remainder can
suffice. The test searches even the duration and rotation, by
fixed-variable elimination with slack. Unlike [R14e](research/R14e.md)
it powers a nonlinear return via marked substitution, not a string
of variation matrices; neutral and shearing directions are allowed.
The whole relative derivative matters. Hu–Long–Sun's two regimes
give identical all-time distance histories at the same rational
state and total mass, with linear versus exponential sensitivity.
Both central ellipses are easy. [Lean](scripts/contracts/ReturnReuse.lean)
checks the local inequalities, marked analytic iteration and finite
identities; search, cost and the physical comparison are paper results.

## TB-238 · Predicting distances without learning absolute rotation

**Before implementation, 23 December 2026.** Can [R30-I](research/R30-I.md)
work for distances with its intrinsic growth budget but widths only
for the three lengths and their reciprocals?

* [Albouy (5)](https://perso.imcce.fr/alain-albouy/Albouy_Nankai09_2004.pdf)
  closes the ten scalar equations. [Dullin–Montgomery Thm 1 and §6](https://arxiv.org/pdf/2504.01272)
  identify the positive Gram quotient, its rank restriction and Lax
  form. The [pin](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialSideProjection.lean)
  derives the side and skew rates; [Reduced](ThreeBody/Reduced.lean)
  gives the relative Gram equation. These are exact physical results.
  [REBOUND](https://github.com/hannorein/rebound/blob/fbc838abcb9cec8bdea27c828631697b03f90ac0/src/gravity.c#L552-L583)
  steps Cartesian variations. None of these bounds numerical errors
  normal to the physical Gram stratum over binary dates.
* [R16b](research/R16b.md) uses an analytic rotation section over
  quasiperiodic shapes. [R30-D §§2–5](research/R30-D.md) supplies
  Gram reconstruction, conditioning by reflection and the physical
  tangent kernel. Here no torus, Cartesian width, tangent width or
  width of a phase determinant reciprocal should be required.
* Proposed proof: in space and in a zero-spin plane use the spin
  kernel to span the annihilator of the phase columns by adjoint
  solutions. Freeze the normal part of **every** Gram variation,
  including unphysical ones, and lift the remaining forcing to the
  intrinsic Newtonian tangent. In a spinning plane avoid uncontrolled
  normal modes by rotating with a single edge; use the line directly.
  Test the normal splitting and its evolution in Lean. Failure to
  control ambient transport would block the residual argument even
  with perfectly reusable scalar histories. No numerical experiment.

**Budget refinement.** The [pinned moment trace](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/MomentTrace.lean#L29)
at launch and our [ordinary virial identity](ThreeBody/VirialClock.lean#L47)
give the same Lagrange–Jacobi coefficients. Use the latter at all
dates and R30-A's differentiated-width rule to recover the third
reciprocal from squared lengths and the other two. By
[time translation](ThreeBody/LaunchVariation.lean#L122) and energy,
the intrinsic growth budget alone should bound speeds and inverse gaps.

**Result.** [R32-A](research/R32-A.md) needs any five of three
squared lengths and three reciprocals at each aligned cut and
precision, even if the missing one changes. The same moment equation
also works backwards by two primitives. A transported annihilator
freezes all nonphysical normal coordinates in space and the zero-spin
plane. In a spinning plane, areas follow from the Gram matrix and
spin, enabling a rotating Cartesian lift. With the intrinsic growth
budget the R30-I argument gives polynomial bit distance prediction
in all ranks, and Cartesian prediction on a line or spinning plane.
[Lean](scripts/contracts/GramNormal.lean) checks the moment and normal
variation identities. Conditioning and computational guarantees are
paper proofs. The general orientation step remains open.

## TB-237 · Information in common physical delays

**Before implementation, 22 December 2026.** Can the independent
answers in a restart record distinguish fast composition from hard
prediction? Fix one ordinary orbit, one labelled distance and a margin.

* [Kerr–Li §5](https://arxiv.org/pdf/math/0603585) study independence
  sets and sequence entropy of a system. Here the starts are shifts of
  one finite arc, the dates rational, the threshold fixed across probes
  and the margin charged in bits. No fixed-system entropy conclusion.
  [Basu–Pollack–Roy §3.2](https://arxiv.org/pdf/math/0603256) bound
  real sign conditions. Use the existing Lean [weak polynomial bound](ThreeBody/SignRegions.lean)
  with one representative per pattern. Mathlib's
  `Combinatorics/SetFamily/Shatter` supplies the set notion; neither
  constructs restart dates.
* [R29 §2](research/R29.md) retains polynomial dependence on a fixed
  number of row variables before passing to rank. [R30-clock-3 §1](research/R30-clock-3.md)
  does likewise in its **own** clock. [R15-A](research/R15-A.md)
  tunes lookbacks separately; [R30-C](research/R30-C.md) supplies an
  address cut and easy intervals but not an additive physical calendar.
  Assume the same [DAM v1](https://arxiv.org/pdf/2612.22767v1)
  estimates and R29-G/H. Definition 5 and (67e,f) leave a wide gap
  around an affine grid coordinate at every complete bit; the two
  unrounded energies in B.1 and (106)–(108) suggest using whole common
  Kepler periods there. Need to keep rounding drift below the signal.
* [WHFast](https://github.com/hannorein/rebound/blob/fbc838abcb9cec8bdea27c828631697b03f90ac0/src/integrator_whfast.c#L594)
  computes a Kepler drift numerically. The [pinned mean equation](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialKeplerMean.lean#L48)
  gives monotonicity and inversion, not the accumulated interaction
  or bit cost. Plan: match two translated arrays of readings by a
  permutation, test the cost of predicting the correspondence and
  prove the polynomial sign obstruction. No trajectory experiment.

**Correspondence test, 23 December.** [R30-C §4](research/R30-C.md#4-a-classification-on-the-same-orbit)
uses closure of Boolean relations under ternary XOR (among other
operations), with unrestricted wiring and access to the syntax.
Test the simpler affine identity on the graph of the **observed**
map itself. If toggling one early bit has a context-independent later
effect, telescope the effects using cheap origin and singleton
readings. The proposed sparse hard permutation tests whether even
exponentially rare failures can invalidate this worst-case conclusion.

**Result.** [R32](research/R32.md) derives an affine calendar of
complete bit cuts. Integer multiples of the common unrounded Kepler
period keep the background fixed to `o(S)` at those dates, thanks to
the exact energy of the modified ellipse. Under the stated dependencies
one physical translation can realize any polynomial-space word map.
Even a permutation changing one bit on exponentially few rows can
be PSPACE-hard. Both arrays defeat fixed-dimensional polynomial
readout at polynomial degree, whereas the inverse-mesh witnesses
permit only logarithmically many independent delays. [Lean](scripts/contracts/DelayTransport.lean)
checks the sign obstruction, balanced entrance, grid margin, drift,
threshold, reversible change and affine reuse. The timing construction,
physical and bit bounds are paper results. No general hardness test.

## TB-236 · Many exchanges of physical return timing

**Before implementation, 22 December 2026.** [TB-235](research/R30-clock-2.md)
bounds the total displacement of the scaled cycle starts. Can a
nonconstant oscillation in those starts run exponentially many times
without preventing efficient prediction?

* [Robutel–Pousse (1), (7)–(10)](https://arxiv.org/pdf/1304.1048)
  use the indirect kinetic term and average over the common phase
  in the 1:1 resonance. [Prieur–Robutel §2.2 (30)–(33)](https://arxiv.org/pdf/2604.00623)
  obtain the inclined **circular** one-angle approximation. We need
  the sign near **radial** opposition and control of the true cycle,
  with radii tending to zero. Use a mixed phase derivative of the
  interaction integral; obtain the analytic coefficients from the
  regular return rather than assuming a uniform physical-time strip.
* The pinned [SpatialKeplerMean](foundation/three-body-lean/ThreeBody/SpatialKeplerMean.lean)
  and [SpatialKeplerOrbit](foundation/three-body-lean/ThreeBody/SpatialKeplerOrbit.lean)
  use a strictly positive anomaly derivative and give the exact
  elliptic readout. [WHFast](https://github.com/hannorein/rebound/blob/fbc838abcb9cec8bdea27c828631697b03f90ac0/src/integrator_whfast.c#L594)
  advances the split Kepler parts. Neither bounds the composed
  interaction on a shrinking angular momentum scale.
* [R17f §§6–7](research/R17f.md) uses a regular slow period around
  a rotating triangle. [R30-L §4](research/R30-L.md#4-why-the-coefficients-are-narrow)
  uses analytic lag charts. Try a periodic angle of the **leading**
  cycle field with `ε=√μ`, retaining the full `O(ε²)` map error.
  At `n=O(ε^(−3/2))` the actions drift `O(√ε)` and the resulting
  phase shear costs `O(1)`. Require this estimate on complex
  neighborhoods, ordinary positive rational spatial launches and
  actual repeated swings of physical timing. A periodic averaged
  solution alone would not answer the question. No experiment.

**Result.** [R30-clock-3](research/R30-clock-3.md) gives a sufficient
condition for many slow turns on paper. The resonant average is the
first coefficient of the exact regular return, not a replacement for
that map. At perpendicular radial opposition a mixed derivative
of the direct interaction has a strict restoring sign; the indirect
cross term vanishes in this limit. An annulus of the leading
response supplies a phase. The true map retains its second-order
errors. For `μ=N⁻⁴`, `N=2^m`, equal initial Kepler periods and
`Θ(N³)` returns, there are `Ω(N)` fixed-size excursions of the
physical return interval, yet polynomial prediction in the input
length and precision. [Lean](scripts/contracts/ReturnSwing.lean)
checks power transfer including recoil, curvature under the radial
identities, clock and shear steps. The uniform analytic and bit
estimates are on paper. Order-one drift of the slow parameters
over `Θ(1/μ)` returns would need further control.

## TB-235 · One clock for different close pairs

**Before implementation, 22 December 2026.** Does a single positive
clock strictly enlarge [TB-234](research/R30-clock.md)'s physical
and three pair options? A one-edge proof gives no control on the
other high velocities when its own gap is large.

* [Moeckel–Montgomery §6, (60)–(62)](https://arxiv.org/pdf/1202.0972)
  regularize all three binary collisions in the plane using symmetric
  relative variables and a product of distances with a shape
  normalization. [Preto–Tremaine (36)–(37)](https://arxiv.org/pdf/astro-ph/9906322)
  relate energy denominators to steps in eccentric anomaly.
  The [pinned FlyNewton](foundation/three-body-lean/ThreeBody/FlyNewton.lean)
  gives physical Jacobi derivatives under an inverse length rate.
  These results do not pay for learning a spatial history from launch.
* [Robutel–Pousse (1)](https://arxiv.org/pdf/1304.1048) separate
  two Kepler terms and the interaction, including recoil.
  [REBOUND WHFast](https://github.com/hannorein/rebound/blob/fbc838abcb9cec8bdea27c828631697b03f90ac0/src/integrator_whfast.c#L594)
  implements several choices of coordinates for Kepler steps.
  [R30-H §3](research/R30-H.md#3-why-the-central-state-fits-at-every-precision)
  uses a bounded analytic lag map, but there the star gaps stay
  uniformly positive. Here both can shrink exponentially.
* Try the reciprocal of `1/2 + K/C`, with centered kinetic energy
  `K` and sum of mass products `C`. Energy conservation combines
  all three inverse lengths. Fit the common scaled velocities and
  one scalar, giving a **polynomial sum of squares** for fitted time.
  Prove extended conditioning by a constant offset. Test strictness
  on two near-radial, slightly detuned planets via local regular
  Jacobi charts and a near-identity one-cycle map. Require true
  all-precision widths and a lower bound for **each** old option,
  including the clock of the two planets. No numerical experiment.

**Result and comparison recheck.** The clock itself has a close
precedent: [Mikkola–Merritt (1)–(5), (29), (31)](https://arxiv.org/pdf/0709.3367)
give the LogH/AR-CHAIN rates. In their notation `B=−E`, so
`α=1/C, β=0, γ=1/2+E/C` reproduces the two on-orbit denominators
algebraically, without asserting their algorithm chooses this shift.
Their split steps and extrapolation do not imply the bit bound.
[R30-clock-2](research/R30-clock-2.md) uses a polynomial fitted
rate, and proves uniform lag bounds from a scaled regular cycle.
In a rational spatial family with masses `(1,λ/N²,λ/N²)`, timing
drift and a transverse momentum change on the initial angular
momentum scale survive. All earlier one-pair tests can fail together.
This covers slow detuning at separated passages, not a full phase
sweep. The [Lean contract](scripts/contracts/CommonClock.lean)
checks local identities, the triangular sum and rank step; the
analytic and computational implications are on paper.

## TB-234 · Can a pair clock remove drifting peaks?

**Before implementation, 22 December 2026.** [R30-I §7](research/R30-I.md#7-polynomial-time-on-a-fixed-size-promise)
needs narrow histories at physical cuts, including inverse distances.
[R30 §6](research/R30.md#6-what-the-test-separates) already fails on
an easy eccentric ellipse. Seek a strict extension with the same
fixed physical log-size promise, without an extension past the date.

* [Baù–Roa (3), (6)–(7), (54), (63) and Appendix A](https://arxiv.org/pdf/1912.00795)
  describe Sundman time, the radial oscillator and time element in
  perturbed Kepler motion. Compare the Sperling energy and eccentricity
  variables, including `w=r dx/dt`, in the pinned
  [SpaceFlyoutLinkPoint](foundation/three-body-lean/ThreeBody/SpaceFlyoutLinkPoint.lean).
  Use the oscillator to prove a width bound on a test family, not as
  an input or a presumed approximation over many revolutions.
* [Zhao §3.2](https://arxiv.org/pdf/1308.2484) uses the zero level of
  the KS Hamiltonian. [R16-close §§1,3](research/R16-close.md) works
  on regularized tori; [R16x §7](research/R16x.md) searches for a
  clock and fits through a longer time on a carrier. Neither geometric
  premise follows from one ordinary arc. [SUNDIALS IDA](https://github.com/LLNL/sundials/blob/312fc0f3684f27209ca9dc9249d194436eb41a7a/src/ida/ida.c#L1078)
  solves residual equations and stops at events by stepping; it does
  not bound the binary work of discovering a long compressed prefix.
* Try `dt/ds=(|r Δv|²+r²)/(2μ)` for one edge of mass sum `μ`.
  On the unit Kepler reference with `μ=1` it equals `r`; on arbitrary
  fitted rows it is nonnegative. Integrate the **fitted squares** so
  a false continuation cannot hide an earlier crossing. Use polynomial
  residuals after clearing denominators, but invert only near the true
  prefix in the proof. Check the linearized broken-norm estimate,
  rejection costs and event localization before claiming an extension.
  Falsification test: on a fixed-mass distant third-body perturbation,
  require all-precision widths and moderate physical growth as well as
  a physical-time rank lower bound. A finite-order Kepler comparison
  alone would not suffice.

**Result.** [R30-clock](research/R30-clock.md) extends the R30-I
fixed-budget promise theorem on paper. Polynomial residuals with
lengths in place of reciprocals suffice. The nonnegative fitted clock
allows a search stopping inside the known ordinary segment. For
`(1/2,1/2,1)` the perturbed oscillator gives polynomial-width records
at all precisions by expansion in the inverse outer scale, while
physical velocities need exponentially many profiles at one cut.
The binary oscillator is classical; the change in the prediction test
is to pay for locating the date without a supplied retimed horizon,
off-arc guarantees or compressed reciprocal histories.
[Lean](scripts/contracts/PairClock.lean) checks the physical pullback,
oscillator identities and finite comparison steps. The size budget
and narrowness in one clock are still hypotheses.

## TB-92 · Physical return clocks at one fixed kick

**Before implementation, 22 December 2026 (TB-233, TB-232).** In
[R20a-drift](research/R20a-drift.md) fix a small positive rational
kick *before* choosing the date. Can equal runs of upward crossings
have bounded duration difference? Can nearby starts on the same
energy and spin share one correction, even with a radial winding term?

* [Duff's rotating and mean derivatives](https://github.com/flyryan/three-body-lean/blob/8f22ebf4c4/forecasts/Ephem/Angle.lean)
  and [R7-ray](research/R7-ray.md) use a receding perturber.
  The pinned `dcfa48c` [frequency limit](foundation/three-body-lean/ThreeBody/SpatialKeplerFrequency.lean)
  assumes departure, and the [virial derivative](foundation/three-body-lean/ThreeBody/SpatialVirial.lean)
  includes a time change. [CAPD PoincareMap](https://github.com/CAPDGroup/CAPD/blob/99f53fd7a6fb9087c9f83f7e1ce15c2fbcc138bb/capdDynSys/include/capd/poincare/PoincareMap.h)
  validates a first return and derivatives given a section and solver.
  Neither that operation nor [Kick.1](cmd/kickclock/) bounds arbitrarily
  long sums at fixed kick.
* [Bouikhalene–Elqorachi Thm 2.1](https://arxiv.org/pdf/1406.3623)
  covers approximate Jensen equations on amenable semigroups; here on
  the integers use doubling directly. [Gottschalk–Hedlund as stated by
  Aliste-Prieto–Jäger Thm 1.1](https://arxiv.org/pdf/1107.5083)
  requires minimality for the continuous correction. Neither gives
  its cost or bounds the initial discrepancy. Test the physical
  crossing phase against the free radial mode; a bounded oscillation
  could prevent decay without preventing boundedness.
* [Grotta-Ragazzo–Liu–Salomão §§2,5](https://arxiv.org/pdf/2503.03226)
  and [KickDrift](ThreeBody/KickDrift.lean) give quartic data and twist.
  [Dolgopyat Prop 3.3](https://math.umd.edu/~dmitry/BBNotes.pdf) suffices
  for trapping an iterate. For invariant boundaries of the return
  itself use [Figueras–Haro–Luque Thm 2.5](https://arxiv.org/pdf/1601.00084)
  on the scaled iterate, checking the twist and strip uniformly.
  [Franks' rotation test as stated in Theorem 6](https://arxiv.org/pdf/1511.06803)
  gives periodic points, not their physical durations. Instead seek
  three prescribed windings in one iterate by exact symplecticity.
  Compare the *curvature* of mean duration versus rotation on the
  energy curve. Twist alone cannot exclude an affine law.

**Adversarial checks and decision.** Use the finite homological
recursion through degree six over the exact quadratic field to test
whether this curvature vanishes. Check the quartic against (5.6)
and the radial restriction against Kepler; stop at the first mismatch
or zero determinant. This is finite symbolic arithmetic, no orbit
sampling. Pay for the change of section, distinguish physical time
from normal angle and reduced cycles from spatial periodicity.
An annular obstruction need not hold on a single orbit closure.
Neither a proof-only long iterate nor an unknown limiting rate is
an input to a TB-92 predictor.

**Second implication to test, before formalization.** Can *just* a
nonconstant analytic quasiperiodic sequence of successive physical
durations, without a frequency gap, suffice for point prediction?
[Takens as stated by Botvinick-Greenhouse et al., Thm 1](https://arxiv.org/pdf/2409.08768)
is generic and uses at least `2d+1` samples. [Ruth–Kulik–Burby](https://arxiv.org/pdf/2505.08715)
fit a trajectory and [NAFFlib](https://github.com/xsuite/nafflib/blob/9421088e4ab30f31759043556407510514096ea9/nafflib/naff.py#L83-L115)
uses sampled signals. In contrast, try to invert **two** durations
for this particular two-dimensional section, as a proof only.
The pinned [side theorem](foundation/three-body-lean/ThreeBody/SpatialSideFive.lean)
uses derivatives at a date, not durations. Compare the triangular
frame of [Figueras–Haro Prop 2.9](https://arxiv.org/pdf/2304.10205),
[R16a](research/R16a.md), [R16b](research/R16b.md) and
[R30 §§1–5](research/R30.md). Work in vertical phase, where the return
has a fixed period. Carry physical time and azimuth as integrals,
instead of assuming analytic primitives. Check the full polynomial
lift, including independent reciprocal variations and the inverse
determinant used in acceptance. Charge inversion of the physical
clock even on dates arbitrarily close to a crossing. This would be a
conditional transfer, not evidence of the hypothesis at a rational kick.

**Result and scope review.** [R20a-return](research/R20a-return.md)
finds a nondecaying oscillation on *every* sufficiently small kick:
two adjacent unit-stride discrepancies cannot both be small
compared with `e²`. The two-duration map has an analytic inverse
on its image. A scalar analytic quasiperiodic sequence of durations
would therefore suffice for R30 in vertical phase, with a polynomial
inverse frame and monotone physical-date readout. This hypothesis
itself implies a conjugated invariant circle through the launch;
we have not established it or bounded all strides. The phase-only
R9 alternative needs an extra divisor assumption. Both complexity
arguments are per fixed launch and include discovery on paper.

[R20a-annulus](research/R20a-annulus.md) rules out the common
affine timing law on a first-return invariant annulus for each
fixed thickness order and sufficiently small kick. The new step
beyond twist is the nonzero **duration versus winding** curvature:
the [exact recursion](research/kick_curvature.py) passes the
quartic and Kepler checks. Three reduced cycles realize equally
spaced windings with duration second difference of order `h^(2k)`.
We do not place those cycles on the kicked orbit closure.
[Independent Lean checks](scripts/contracts/KickReturn.lean)
cover signed Jensen stability, observation algebra, phase and
volume factors, the determinant given the sextic coefficients,
cycle summation and the concavity test. The Hamiltonian reduction,
normalization including the sextic extraction, analytic continuation,
invariant circles, physical cycles and machine bounds remain outside
those checks. This separates a neighborhood obstruction (TB-232)
from the point questions (TB-92 and TB-233).

## TB-226 · Removing the phase from the error bound

**Before formalization, 22 December 2026.** Can the width of an
*exact* transported metric in [R30-J](research/R30-J.md) follow
from an analytic spectral splitting of the generator? A moving
oscillator with bounded energy need not admit a narrow frame.

* [Chartier–Murua–Sanz-Serna, Theorems 3.3–4](https://www.ehu.eus/ccwmuura/research/2012exp_small.pdf)
  give an analytic change and exponentially small remainder for
  periodic forcing. [Murua–Sanz-Serna §3](https://arxiv.org/pdf/1512.03601)
  develop formal quasiperiodic averaging. [Piranha](https://github.com/bluescarni/piranha/blob/d6da0a0157cf04c06a7102f852cd383fec1cffa6/include/piranha/poisson_series.hpp#L428-L488)
  integrates supplied Poisson series. A small remainder in the
  generator does not bound lag widths of a long product. Use a
  fast primitive and a second, averaged commutator correction,
  paying the analytic strip losses, without computing the series.
* [Joye, Theorem 2.1 and (5.7–8)](https://arxiv.org/pdf/math-ph/0608059)
  uses analytic time dependence, spectral isolation and Kato
  transport. We can assume semisimple separated blocks but the
  fast phase still enters their base dynamics. Include the
  projector connection; test real exponents as well as oscillatory
  ones. The same initial form must work above the error floor of
  any finite reduction and for every cut. No smooth eigenbasis
  should be required.
* [KickSpectrum](ThreeBody/KickSpectrum.lean) bounds particular
  divisors, [ReturnRigidity](ThreeBody/ReturnRigidity.lean)
  charges shrinking domains, and pinned `dcfa48c`
  [TransportImage](foundation/three-body-lean/ThreeBody/SpaceNewtonTransportImage.lean)
  implements a supplied congruence. Compare the [R30-H](research/R30-H.md)
  Newtonian slow oscillator and [CoOrbital](ThreeBody/CoOrbital.lean):
  try to prove the full form narrow while even the nonconstant
  paired map of [R30-K](research/R30-K.md) is wide at its test cut.
  Keep analytic charts separate from algorithm inputs. No experiments.

**Cut refinement before formalization.** [Prieur–Robutel (31)–(33)](https://arxiv.org/pdf/2604.00623)
study fixed points of the averaged problem. Here differentiating
the drifting frequency once more matters: on a long panel the
linear drift cancels between reflected dates. Test nonidentity of
curvature via R30-H (2)–(3), then use `CoOrbital.bins` inside one
panel as well as across panels. Pay for both endpoint transforms
and the incoming phase. For fine panels try complex start boxes
thin only in the slow variables. Compare the precision split in
[PhaseAmplitude.horizon](ThreeBody/PhaseAmplitude.lean).

**Result and adversarial review.** [R30-L](research/R30-L.md)
derives a short conserved form from a short invertible coordinate
change and separated semisimple means on polynomial slow time.
The block connection transports the projectors without choosing
eigenvectors. A bounded real log amplitude need not exponentiate
cheaply as an arbitrary width fit. On each slow window use one
averaged reference polynomial and integrate a bounded correction
in the enlarged state. The finite reduction is fixed before the
fit precision: once the remainder matters, the physical horizon
is polynomial in that precision. None of the exponentially many
possible reduction steps has to be executed by the R30-J learner.

On R30-H's gravitational arc the zero eigenspace has rank four.
The resulting full form is short while exact paired maps need
superpolynomial width unless `max(0,4m−j)=O(log(m+1))`. Even
one panel fails: the reflected sum retains curvature. This is an
exact-width distinction, not a runtime barrier or a bound for
approximate checks. The [contract](scripts/contracts/HistoryPhase.lean)
checks supporting implications; the analytic and orbital proofs
are on paper. No conclusion for general isolated orbits without
the splitting.

## TB-226 · Checking both halves together

**Before formalization, 22 December 2026.** Can a check use
cancellation between parts of a row which require incompatible
energies in [R30-J §5](research/R30-J.md#5-why-growth-alone-is-a-problem)?

* [Briat–Seuret, Theorems 3.1 and 4.1](https://arxiv.org/pdf/1407.8383)
  relate discrete inequalities to continuous looped functionals for
  pseudo-periodic impulsive systems. Interior monotonicity of the
  original energy is unnecessary. Their common strict decrease and
  interval functions do not give a finite-horizon bit bound for
  exponentially many different rows. Try a two-sided matrix equation
  from each midpoint, separate local bounds, and a form only at the
  sampled dates. In particular physical time reversal conjugates by
  velocity reflection; it is not cancellation of the generators.
* [Hached–Jbilou §1](https://arxiv.org/pdf/1805.10192) vectorize
  Sylvester equations; [Dolgov Algorithm 1](https://arxiv.org/pdf/1403.8085)
  and [tAMEn](https://github.com/dolgov/tamen/blob/2179572837184fad0d1dfbb7f4837c011142e7e7/tamen.m#L1-L37)
  take supplied data. Test whether [R30-I §7](research/R30-I.md#7-polynomial-time-on-a-fixed-size-promise)
  still finds a hidden solution when the equation resets on each
  row to the same unknown start. A single backward estimate cannot
  cross a reset. Use a restriction from the common initial parameter
  to just the relevant row instead.
* Pinned `dcfa48c` [TransportPropagate](foundation/three-body-lean/ThreeBody/SpaceNewtonTransportPropagate.lean)
  transports a correlated enclosure through a supplied step;
  [TransportChain](foundation/three-body-lean/ThreeBody/SpaceNewtonTransportChain.lean)
  checks an explicit list. Compare [HistoryMetric](scripts/contracts/HistoryMetric.lean)
  and [HistoryBranch](scripts/contracts/HistoryBranch.lean). Charge
  the folded residual on both sides, its effect on the sampled form,
  all resets and the precision needed by the last discrete search.
  Check the actual smooth sweep, not just an exactly reversing model.
  No experiments.

**Newtonian check before formalization.** Could a constant change
of variables make reflected generators cancel on the difficult rows?
[Boekholt–Vaillant–Correia §2.2](https://arxiv.org/pdf/2212.09745)
use both free-fall and flyby rates for pointwise step selection.
[R30-E §§2–3](research/R30-E.md), [ProjectedClock](ThreeBody/ProjectedClock.lean)
and the [pin's force derivative bound](foundation/three-body-lean/ThreeBody/SpaceNewtonTransportHessian.lean)
control relative acceleration and local disks. None of these
comparisons alone charges the integrated flyby rate to the free-fall
rate. Try partitioning by gap ranges one edge at a time. Test
the mirror sum in [mass coordinates](research/R30-D.md#1-statement):
sort the masses, use an off-diagonal block on the lighter pair and
retain one strong tide per date on the lightest body's diagonal.
Require absolute constants for arbitrary mass ratios.

**Result and adversarial review.** [R30-K](research/R30-K.md)
retains the sampled-energy idea without requiring strict decrease.
A reset fit must pay `√m` for a shared start error on `m` panels.
Restriction to just the relevant panel gives the inverse estimate;
an earlier solve needs enough bits for the later sampled search,
even for a hit at an unexpected initial matrix. Each cut gets
its own time budget. The smooth R30-J sweep passes with constant
comparisons by squared residual estimates. This does **not** show
its exact paired maps are narrow at arbitrary precision.

For the full Newtonian generator the analogous identity comparison
cannot cover difficult rows: the two-date spectral bound survives
any common similarity. A free-fall clock bound alone controls even
the integrated flyby rates after at most three gap subdivisions,
one stage per edge. A fast pair need not satisfy any pointwise
speed bound from the free-fall rate. With polynomial total clock,
the launch bounds also give moderate inverse gaps. This uses
[R30-E's disk and common-lag conclusions](research/R30-E.md#3-one-local-disk-and-the-few-turn-result);
it does not rule out cancellation on a transverse sector. The
[contract](scripts/contracts/HistoryFold.lean) checks finite
comparisons. The uniform Newtonian width implication and the full
Lean prediction theorem remain open.

## TB-226 · Learning a growth certificate

**Before formalization, 22 December 2026.** [R30-I §7](research/R30-I.md#7-polynomial-time-on-a-fixed-size-promise)
finds the central state at a valid size budget. A smaller budget
could give an unjustified success. Can a second application recover
a proof of growth control, without even the initial form as input?

* [Davis et al. §2.2](https://arxiv.org/pdf/0910.1895) differentiate
  the time-dependent quadratic form. Use only the homogeneous
  identity, immediate by the product rule. Positivity for an arbitrary
  forward inhomogeneous solve would be false even for `A=0,M=I`.
  [Hached–Jbilou (1.1–3)](https://arxiv.org/pdf/1805.10192) compress
  large matrices with given initial data. [tAMEn](https://github.com/dolgov/tamen/blob/2179572837184fad0d1dfbb7f4837c011142e7e7/tamen.m#L1-L56)
  takes the initial snapshot from its input. Neither guarantees a
  low time width for a *selected* positive start. Try the rational
  residual map of R30-I followed by [Basu Theorem 2.27](https://arxiv.org/pdf/1409.1534#page=16)
  on just the fixed number of symmetric entries, including bit heights.
* [DateMetric](ThreeBody/DateMetric.lean) and [R20d §6](research/R20d.md#6-what-buys-a-short-normal-energy)
  allow energy inequalities with other geometry and search hypotheses.
  [R30-H §4](research/R30-H.md#4-the-exact-odd-equation-and-a-scalar-guard)
  bounds relative loss on one sector; it does not assert exact
  conservation. Pinned `dcfa48c` [SpaceNewtonTransportRound](foundation/three-body-lean/ThreeBody/SpaceNewtonTransportRound.lean)
  gives integer domination of a given form. [BlockVolume](ThreeBody/BlockVolume.lean)
  proves Abel's identity. Use trace zero on the physical space and
  a determinant check to propagate positivity along the candidate.
* [Return boxes §§8–9](paper/return-boxes.pdf) obstructs a common
  Fourier metric over phases. Here even a different form on each
  single finite arc is allowed. Test whether a reversible sweep
  through two rotation laws forces high lag rank despite bounded
  real products. Require a fixed polynomial Hamiltonian, short
  rational launches and narrow central records at **all** cuts.
  Compare the finite tone test of [R30-H §5](research/R30-H.md#5-a-distance-test-on-the-remaining-rows).
  This challenges the general implication only. No experiments.

**Result and adversarial check.** [R30-J](research/R30-J.md)
derives a launch-only polynomial bit bound from one narrow conserved
form on the physical variations. A failed free-start feasibility
test pays on the hidden record; any feasible box at a good scale
gives a verifiable form, even if far from the witness. The check
is sound at all scales. Earlier trials and the fixed-dimensional
eliminations count. A polynomial Hamiltonian with rational launches
and two incompatible rotation laws rules out even the relaxation
with polynomial total relative loss in this generality. With just
one law the frame is wide but the form is narrow. These are
single-arc lag widths, unlike the common Fourier obstruction.
[Lean](scripts/contracts/HistoryMetric.lean) checks finite steps;
the algorithm and the example are paper arguments. Neither example
answers whether the Newtonian hypotheses alone suffice.

## TB-230 · One frequency for all turns after escape

**Before implementation, 22 December 2026.** Can the time-72 data
certify an exhaustive turn index beyond 1,000? Require a common slope
with a uniform error for *every* index, then eliminate the unknown
slope for a longer exact count. This tests the extended-horizon gate.

* [Chazy, pp. 79–82](https://www.numdam.org/item/ASENS_1922_3_39__29_0.pdf#page=52)
  studies limiting elements. [Luo–Katz–Dong §§2–3](https://arxiv.org/pdf/1601.04345)
  study averaging and short-period corrections in a hierarchical
  setting, notably the test-particle limit. Neither comparison gives
  the desired finite handoff constants. [R7-Burrau](research/R7-burrau.md)
  proposes a fourth-order secular allowance; `BinaryMoment.fast`
  checks its fast primitive, not the Newtonian fifth-order residual.
  Its external arithmetic misses the width test at 10,000.
* [Duff's frequency theorem](https://github.com/flyryan/three-body-lean/blob/8f22ebf4c4/ThreeBody/SpatialKeplerFrequency.lean)
  also in the pin `dcfa48c4` gives a limiting frequency and eventual
  cubic decay. [Ephem and Drive](https://github.com/flyryan/three-body-lean/tree/8f22ebf4c4/forecasts)
  verify a cubic launch allowance and 2,158 turns through time 1,000.
  Their time grid charges the frequency uncertainty afresh over the
  whole elapsed time. Preserve the full spatial box and both signs,
  charging the 3,896 steps, including the retargeted last eight, of
  `checks/series` and `ephem_tile.py`. The 410-step second triangle is
  a separate comparison in the combined replay.
* Derive a **two-date** corrected-energy bound by integrating the old
  slope on a subinterval with the original speed budget. Pass to the
  limit and integrate the explicit cubic clock tail once. A single
  rescaling of the time grid should then work to infinity. Its slope
  is a proof witness, not available as input. Require an explicit
  envelope using only the published data and a longer exact count;
  stop if the bounds require a separate phase fit per date, miss a
  crossing or need later observations. This does not assert a smaller
  launch-frequency interval, a fourth-order law or the TB-209 cost
  claim. Check by kernel replay, without simulations.

**Sharper differences, before formalization.** The common-slope tube
already gives constant error for differences. Can this be made to decay
as the first index increases, uniformly in the length of both runs?
[Duff's `rotated` and `mean_slope`](https://github.com/flyryan/three-body-lean/blob/8f22ebf4c4/forecasts/Ephem/Angle.lean)
give the instantaneous laws; integrate only between the turns, keeping
the *original* arc and speed allowance. At either end the sine component
vanishes. The first cosine is bounded away from zero by the crossing
test. Use the global tube to exclude a phase slip, then invert sine
locally with Mathlib's `abs_sub_sin_le`. Target a second-difference
error at most `2/(32.6+0.9i)²` independent of stride. A wrong winding
or a subinterval estimate requiring a new launch defeats the refinement.

**Result and review.** [R7-ray](research/R7-ray.md) gives the decaying
error above and an exact count through 8,889, from the same 72 handoff.
The original `Windows` and `Report` stay on the same maximal motion.
The [independent statement](https://github.com/stefan-ernst/three-body-lean/blob/abe5eed43391fdf3c1af1175641a23ece2405cad/forecasts/ray/RayAudit.lean)
quantifies over the 18 input coordinates before choosing the motion,
then a slope and an exhaustive sequence separately for each direction.
No slope is supplied. The proof uses a lower cosine magnitude **at the
turns**, not a uniform lower bound on the angular momentum of arbitrary
escaping binaries. The cut bounds straddle rows 20,501 and 20,502
even at the extremes of the frequency interval. The width of a single
absolute row still grows. This advances the extended-horizon test, not
the proposed fifth-order energy residual, the width test at 10,000 or
the general state evaluation problem.

Regenerated and replayed 3,896 Burrau steps in 82 blocks, and the
410-step comparison in nine blocks. `forecasts/verify.sh` checked 66
modules (802 declarations including 577 theorems), the tightened tile
and source comparisons, axiom reports and fresh `BravoAudit` replay
on `8f22ebf4`. `forecasts/ray/check.sh` passed the clean extension
build with warnings as errors, physical contract, full axiom scan and
fresh `RayAudit` replay at `abe5eed43391`.

## TB-231 · Doubling at a specified rational origin

**Before implementation.** Can two copies at t and 2t be separated
over a free clock without varying the launch? [R24 §§2,7–8](research/R24.md)
explains the generic proof and finite tests. [Duff, Several Dates
§§8–10](https://github.com/flyryan/three-body-lean/blob/8f22ebf4c4/albouy/problem3/dates/SeveralDates.tex)
chooses a good launch for all degrees but need not select a rational
one. [Observation Time](https://github.com/flyryan/three-body-lean/tree/8f22ebf4c4/albouy/problem3/time)
excludes one-state rational clocks. Neither result forces a specified
origin to be good. Checked current upstream `8f22ebf4` and the
`dcfa48c4` pin; the latter lacks the Several Dates package.

* [Jaoui–Moosa, Cor. 6.3 and Thm 6.8](https://arxiv.org/abs/2207.07515)
  distinguish first integrals from proper correspondences. The
  no-almost-fibrations premise is not available. [Binyamini, Cor. 1](https://arxiv.org/abs/1406.1858)
  controls finite multiplicity for a given degree; [Post.py](https://github.com/micheleatunifi/postconditions/blob/cc6e9fff2ac5f607eec86ddbf59c07528dd38068/Post.py#L319-L355)
  starts from a template. Neither checks all degrees at once.
* [Duignan et al., Thm 4.1](https://arxiv.org/abs/1910.05871) and
  [Escape §§6–10](https://github.com/flyryan/three-body-lean/blob/8f22ebf4c4/papers/escape/Escape.tex)
  give the two-variable chart and the first corrections. The existing
  `LogShear.synchronized` uses one common offset. A monodromy
  argument ([Singer, Prop. 1.3.27](https://arxiv.org/abs/0712.4124))
  at each order would require care: independence for nonzero parameter
  does not imply independence over the completed rational clock field.
  For example `exp(λs)` already lies in `ℂ(s)((λ))`.
* Instead test all eight readings per slot **at leading order**:
  three logarithmic projections of the intercept correction and five
  velocity corrections, including two with a normal test one order
  later. The latter derivatives are obtained by differentiating
  minus half the mass norm squared of the velocity primitive with
  respect to the intercept. Mixed radical characters should separate
  the slots. At the right velocity triangle (3,4,5), masses (1,2,3),
  test whether the three pair numerators modulo `p′D−pD′/2` for
  quartics D and cubic p have rank six on the three planar shifts
  and symmetric normal products with zero row sums. Stop after one
  exact matrix and root comparison. Coincident roots or a deficient
  rank reject this particular certificate. This is a symbolic test,
  not an orbit computation. The tip still needs a launch enclosure.

**Rank check and next derivation.** The first 18 rows of the 21 by 18
matrix suffice over the rationals. Across both slots there is **one**
common offset in the six log directions. Use five differences and a
weight-one scale reading, plus the clock and ten corrected velocities.
To replace the model triangle by a launch test, first take the `1/s`
coefficient in each mixed character. This should leave just a common
effective inverse-height variation k. Apply the `ExitHermiteRow` and
`ExitPairDivide` projection of Escape §10 to the k term. Check whether
the forced symmetric tensor for k=1 is definite or fails planar closure.
Stop after symbolic reduction and one enclosure; compatibility with
both restrictions defeats that shortcut.

**Before formalization.** [R24-double](research/R24-double.md) gives
the reduction. The common variation contributes `(a+b)c+hq` to Duff's
pair projection. Cyclic closure identifies this with `pₗ−pᵢ−pⱼ`.
The three forced off-diagonals would have one strict sign, impossible
for a symmetrized product of two zero-sum triples by its principal
minor. The length intervals from a second impulse estimate suffice:
the ratios `10⁹|aᵢ|/Ω` lie in `(9.4,10.3), (8.3,8.8), (25,26.2)`,
disjoint also at half scale. No limiting state is an algorithm input.
Check the new Hermite residual and sign obstruction first. In the
transfer retain the same logarithmic offset for both slots, test both
normal denominator derivatives and use real coefficients for the sign
argument. Neither a finite jet test nor the symbolic matrix computation
is a premise of the proposed proof.

**Residue as a degree test.** For the difference `kⱼ−kᵢ` the extra
numerator is `(abqu+bctu)D+b³PA`. Subtract `ℒ(bctA)` to obtain A
times a cubic with leading coefficient `abq`. The degree estimate in
`ExitLimitPoly.low` still works with a one-degree larger right hand
side. Use this to check the residue obstruction rather than introduce
a new series field. A surviving cubic would invalidate this step.

**Formal intermediate result.** At `9906b81`, `DoublePanel.fifteen` proves
independence over the shared clock of the five intercept differences
and ten velocity corrections under the terminal bounds, the nonplanar
intercept condition and the outgoing branch hypothesis. The coefficient
field in the obstruction is the entire differential constant field:
`DoubleSign` tests the tensor on a real vector perpendicular to the
known normal displacement rather than ordering the unknown coefficients.
`DoublePolar` caught and corrected an edge transposition in the cubic
calculation above. The proof takes no finite-order rank premise.

For the physical transfer use `ExitEntry.open_entry` at a late date
**4d**, with inverse length `1/d` and coupling `1/d`, rather than
`ExitEntry.fits` which forgets that equality. `TailFlight.run` then
uses `T/d−4` at physical time T. In `ExitLog.anchor` change the
intercept to `d b + log(d) A(v)` when restoring physical units. This
is required to avoid silently shifting the doubling origin. The
`ExitPaired.signal` polynomials of the second date can use that
date's leading position factor: the ratio to the first tends to one.
The clock itself supplies the linear drift to subtract in both slots.
Check normalization and the common-parameter transfer before drawing
any conclusion about the product ideal.

**Result and adversarial review.** The [proof](https://github.com/stefan-ernst/three-body-lean/tree/288db49901c0bf7389c9f7bc8287e85ff79d4fd3/papers/escape/double)
implements the transfer above. `DoubleUnits.read` retains $rS=4$
at entry date S, with $r=1/d$. The second chart uses the dilation
of the same logarithmic variables, including the $\log 2$ term. The
original time pair is literally $t,2t$ in the [contract](https://github.com/stefan-ernst/three-body-lean/blob/288db49901c0bf7389c9f7bc8287e85ff79d4fd3/papers/escape/double/DoubleAudit.lean).
Both comparisons quantify over **all** real polynomials and all
ordinary centered comparison states with the given energy and spin.
The clock is arbitrary in the conclusion. The positive-distance lift
uses actual Euclidean distances, and the Cartesian test includes the
18 body components separately in each slot. `Doubling.realized`
chooses an all-future determining motion before the tests; the
equivalence also applies to every short ordinary arc through the data.
The comparison ideal is prime, and a strict extra equation would
give an eighteenth independent reading against the bound $1+8+8$.

This resolves the prescribed-origin question left by the countable
exception bound for this launch and this pair. It uses no late-time
measurement, limiting velocity, coefficient cutoff or genericity
hypothesis as input. For TB-1 it rules out an extra polynomial
identity in the two states and clock, without bounding the cost of
computing either state. It does not settle other schedules or
independence of numbers at one chosen time.

**Composition check.** Separately checked the following against the
verified `JetCount` of TB-227 (`d6e2adc5`) and `DoubleFinal`. It gives
independence of the clock and sixteen scalar jet readings of the first
body's third Cartesian coordinate on the common interval, with origin
zero. The two PRs do not depend on each other. The check reported only
`propext`, `Classical.choice`, `Quot.sound`.

```lean
import DoubleFinal
import JetCount
open Three Three.RealPhase Three.Outward.Example Three.DoubleOrbit Filter Topology
noncomputable section
theorem fixedJet {I : Set ℝ} {p w : ℝ → Triple} (c : m.CartesianMotion I p w)
    (i : 0 ∈ I) (x : p 0 = P) (y : w 0 = V₀) : OneJet.Fixed I p 0 rates := by
  apply OneJet.rich.fixed c
  intro f h
  apply (DoubleLocal.exact_ideal c i x y f).mp
  filter_upwards [(Sampled.times_open c.op).mem_nhds (Sampled.zero_mem i rates)] with t j
  rw [←DoubleLocal.readings]
  exact h t j
#print axioms fixedJet
```

**Verification.** Against upstream `8f22ebf4` and the rational launch
`7fce5343`, `double/check.sh` at `288db499` passed a fresh build with
warnings as errors using the verified Escape, Several Dates and launch
outputs. The independent physical contracts, all-declaration axiom
scan across 33 proof modules and `leanchecker --fresh` replay of
`DoubleAudit` passed. Only `propext`, `Classical.choice` and
`Quot.sound` were used.

## TB-227 · Seven derivatives of one coordinate at several dates

**Before formalization, 22 December 2026.** For specified physical
parameters and a specified nonzero-spin level, can the eight readings
of one centered projection through order seven range over an open set,
and hence carry all eight algebraic degrees per date?

* [Sedoglavic, Corollary 1 and §3](https://arxiv.org/pdf/math/0010045)
  uses the Lie-derivative Jacobian and variational power series for
  generic local observability. [StructuralIdentifiability.jl](https://github.com/SciML/StructuralIdentifiability.jl#assessing-local-identifiability)
  implements a randomized test. An unconstrained initial reciprocal
  variable, random mass or generic level would change the question.
  [The pin's size record](foundation/three-body-lean/docs/SizeRecords.md)
  measures inertia or lengths; rotations preserve those records.
  [R25 §§2–3](research/R25.md) proves generic rank on paper via a
  free-flight witness and a differential-field argument. TB-177's
  [Lean work](ThreeBody/ScalarJet.lean) does not supply a physical rank
  witness on a prescribed joint level. The inverse and global branch
  count are separate questions.
* [Duff, Several Dates A/B](https://github.com/flyryan/three-body-lean/tree/8f22ebf4c4/albouy/problem3/dates)
  gives independent comparison states with the clock(s) free. Its
  eight chart readings use multiple coordinates. `Motion.chain` and
  `Sampled.lift` can transfer physical-time derivatives, but the
  scalar image on the actual level must be established independently.
  Rotation about an axis parallel to spin preserves the observations
  and the level; no assertion covering every axis is warranted.

**Decision and falsifier.** Test the [R24-launch](research/R24-launch.md)
state first, body A, third Cartesian component, with the first and
second axes as fallbacks. Lift the twelve gap coordinates by three
positive scaled reciprocals R=60/r. Include the three equations
R²|edge|²=3600 in the Jacobian alongside energy, angular momentum and
the eight scalar rows. Scale the vector field by 60³ to use integer
arithmetic. Check the variational Taylor recurrence through order seven
exactly, then use the inverse function theorem with the constraints
and integrals fixed. Stop this witness check at the first full rank
or after those three axes. A singular lifted matrix or an unproved
positive-sheet identification defeats this certificate. The fixed
finite calculation is setup, not orbit sampling; the later polynomial
transfer is by substitution on a product of open sets. Keep the fixed
origin existential for prescribed countable catalogues of nonzero
rates and the two-variable claim universal on determining arcs.

**Witness correction.** Lean rejected an order-seven entry computed
by the scratch calculation: the sum edge was formed by concatenating
coefficient lists. After componentwise addition the first choice
(third component) has a nonsingular candidate matrix. Reject the
earlier singularity inference. Use the third component and check all
scaled right-inverse columns against the formal circuit in the kernel.

**Converse, before formalization.** [Duff's RadialCount](https://github.com/flyryan/three-body-lean/blob/8f22ebf4c4/albouy/problem3/ordinary/lean/proof/RadialCount.lean)
counts independent Cartesian polynomials by lifting down chains of
primes. The scalar derivatives also use reciprocals. Use `denom_cart`
from CartesianHeight and Mathlib's `trdeg_add_eq` (tower law, Stacks
030H) to give the phase ring the same bound. Independence on even
one slot should then force the arc ideal to equal the prime shell
ideal by height four. Check primality and the orientation of containment;
if they fail the sufficient direction stands separately.

**Result.** [R25-dates](research/R25-dates.md) and the [Lean proof](https://github.com/stefan-ernst/three-body-lean/tree/d6e2adc5e7d46d99f5dbf00513e9f09932278ad2/albouy/problem3/dates/lean/jet)
give the two equivalences on the exact level and nearby levels. The
kernel checked the full inverse product and the unscaled physical
derivative contracts. A separate import of the R24-launch and R25-dates
extensions checked their composition at the rational launch. No
order-eight inverse or generic-mass argument enters.

## TB-228 · A determining spatial orbit from rational launch data

**Before formalization, 22 December 2026.** [Féjoz–Knauf–Montgomery,
Def. 1.9 and Thm 2.2](https://www.ceremade.dauphine.fr/~fejoz/Articles/Fejoz-Knauf-Montgomery_2021.pdf)
give an invariant free region and eventual entry; [Maderna–Venturelli
1.1](https://doi.org/10.4007/annals.2020.192.2.5) prescribe a limit
shape, not the initial velocities. The [pin's Flyout criterion](foundation/three-body-lean/ThreeBody/SpaceFlyoutCriterion.lean)
controls a distant body relative to a pair. [Duff's Prescribed §4](https://github.com/flyryan/three-body-lean/blob/8f22ebf4c4/papers/prescribed/Separated.lean#L4937)
gives two-sided linear separation by free-flight margins and compact
continuation. [Escape Thm 1](https://github.com/flyryan/three-body-lean/blob/8f22ebf4c4/papers/escape/proof/CycleOutcomeCriterion.lean)
takes a future ray and its limiting triangle as hypotheses.
[Several Dates Thm B](https://github.com/flyryan/three-body-lean/blob/8f22ebf4c4/albouy/problem3/dates/lean/proof/FastOriginFinal.lean)
then takes Cartesian determining as input. All 1,840 ordinary sources
match the beginning of Escape byte for byte. Lean and Mathlib revisions
match. The four modules through `ThreeBody.ContinueTime` match the pin.

**Missing implication.** Give a sufficient one-sided test in Escape's
own coordinates, including an exact rational state, with neither a
solution oracle nor asymptotic data supplied. Use the sup norm of the
two consecutive edges. Require one component per edge initially above
d and its rate above d+2A, with d,A positive and 3GM < A d² (M total
mass). A first velocity deviation of A would force distances above
d(1+t) until then, hence acceleration bounded by A/(1+t)² and strictly
smaller total deviation. The factor two covers the sum edge. Use compact
continuation and local uniqueness, then the integrable tail to enclose
limiting velocities. Certify a nonzero minor and separated squared lengths
throughout the velocity box. Require a spatial launch and one scalene
instant at time zero. Verify the proposed (1,2,3) example after centering,
d=5/2, A=3. Check the first-exit endpoint, escape in finite time, and
that the limit cannot be collinear or equilateral. Costs are finitely
many launch inequalities, not a bound for orbit evaluation. This would
give a rational moving-origin witness; [R24](research/R24.md)'s
specified fixed-origin doubling does not follow from a countable
exceptional set.

**Result.** [R24-launch](research/R24-launch.md) resolves the rational
single-arc and moving-origin questions for one explicit level and gives
an open sufficient test with the level computed from the data. This
addresses the specified-state gap identified in [Ordinary §10](https://github.com/flyryan/three-body-lean/blob/8f22ebf4c4/albouy/problem3/ordinary/paper/source/Ordinary.tex#L505).
The new implication is from finite launch data to the determining
conclusion, not a new general scattering theorem. The [Lean contract](https://github.com/stefan-ernst/three-body-lean/blob/7fce5343d65c5f7174e2cd41778d77c40e38f241/papers/escape/launch/OutwardAudit.lean)
binds the orbit before the finite list. Fixed-origin doubling and the
cost of direct evaluation remain open.

## TB-229 · Can an escape keep even one fixed gap mode?

**Before formalization, 22 December 2026.** [Chenciner §2.1](https://arxiv.org/pdf/1111.1334)
gives the Wintner–Conley operator. [Albouy, Cabral and Santos,
Problem 3](https://arxiv.org/pdf/1305.3191#page=3) asks about invariant
algebraic restrictions. [TB-4](ThreeBody/Generators.lean) and the open
[upstream PR #1](https://github.com/flyryan/three-body-lean/pull/1)
test two second-order matrices. The [pin](foundation/three-body-lean/ThreeBody/PhysicalForces.lean)
supplies the forces; it predates the separate [Escape proof](https://github.com/flyryan/three-body-lean/tree/8f22ebf4c4/papers/escape).
There `ShapeRank.ordinary` concerns squared lengths, not inverse cubes.
`VelocityGap.arc_finite` and `CycleHeight.free` together exclude **any**
nonzero side polynomial on a nonsymmetric escape with noncollinear,
nonequilateral limiting velocity triangle. This works in a fixed plane
too. The two packages use different coordinate types.

Proposed strengthening: either two fixed sides agree throughout, or
every nonempty open interval of the orbit contains two gap matrices with
strictly positive commutator determinant. A common eigenline would force
a singular commutator. Factor it into the square of the two-time contrast
determinant times a positive mass factor. Clear the three cubed lengths
in a putative fixed-contrast equation. Check nontriviality by polynomial
evaluation, including a zero coefficient. Transfer the equation from the
short interval using `Trace.exact_ideal`, not escape hypotheses imposed on
the short interval. Treat identically zero contrast separately. Isolated
equilateral instants cannot supply a nonzero pivot. The converse uses
one persistent tie, not a tie at a single date. Check the one-state
`IsoCartesian.test` against this conclusion. The escape assumptions are
proof hypotheses, not inputs recovered by a prediction algorithm. This
would exclude a fixed-mode reduction, with no first-order commutation
claim, general complexity bound or classification of recurrent motions.

**Basis check.** An invariant line alone need not supply a second one.
For the three bases in `Axial.other` order AB, BC, AC, complete the
obvious line by (m₁+m₂,−m₁), (−m₃,m₂+m₃), (m₃,m₁), respectively.
Substitute in the same second-order matrix and check independence by
positive pair mass sums. This tests actual simultaneous diagonalization.

**Fixed-date sharpness.** [Maderna–Venturelli, Thm 1.1 and Cor. 1.2,
pp. 502–503](https://annals.math.princeton.edu/wp-content/uploads/annals-v192-n2-p05-s.pdf#page=4)
allow an equilateral initial configuration with a scalene limit, and
separately zero-spin escapes. They prescribe asymptotic shape, not
initial velocities. The [separate formalization](https://github.com/SkidanovAlex/leaneval-deepseek/blob/1c9573f094ae097630c155731b11519d3ce27e52/annals_viscosity_solutions/Submission.lean)
uses a different motion type. Use existence only on paper. Thus a
preselected observation really can be scalar on a nonsymmetric escape.
Apply the same two-coefficient test to one arbitrary comparison triangle:
its matrix commutes with all dates in a window exactly when its contrast
vanishes. Injectivity of the inverse cube identifies the exact exception.

**Result.** The [Lean extension](https://github.com/stefan-ernst/three-body-lean/tree/8c0a32644886630e85bcb05ee744463838604247/papers/escape/modes)
proves the equivalence with a common eigenline and a common eigenbasis,
the arbitrary comparison-triangle criterion and a positive determinant
for some pair across two prescribed open windows. The independent
contract checks all four coefficients even at collinear observations,
the limiting triangle and the orbit-level quantifiers. The extension
passed fresh kernel replay and the three-axiom audit. The 4,446-module
archive passed both scans and fresh replay separately. Submitted as
[PR #2](https://github.com/flyryan/three-body-lean/pull/2), using the
Escape package directly, with no import of PR #1. It supplies
no procedure for recognizing the limit or finding the witness dates.

## TB-226 · Locating a missing central block

**Before formalization, 22 December 2026.** After [R30-H](research/R30-H.md)
try a simultaneous fit on a partition of a prefix from the true launch.
Can every failed batch improve the approximation of a *central* row
even when some of the stored directions have wide continuations?

* [Dolgov, Algorithm 1](https://arxiv.org/pdf/1403.8085) takes
  linear tensor data and sweeps through local solves.
  [tAMEn](https://github.com/dolgov/tamen/blob/2179572837184fad0d1dfbb7f4837c011142e7e7/tamen.m#L267-L456)
  uses residual enrichment, step adaptation and a sweep limit.
  [Qin et al., Theorems 2–3](https://arxiv.org/pdf/2207.04327)
  concern existence or accuracy given interpolation sets. Neither
  a sample oracle nor convergence in polynomially many sweeps is
  available here. [Cohen–Musco–Pachocki, Theorem 2.2 and Lemma 3.1](https://arxiv.org/pdf/1604.05448)
  charge supplied rows by ridge leverage. Try that determinant on
  unknown rows grouped by pre-update distance, not on the insertions.
* Pinned `dcfa48c` [SpaceNewtonTransportProjection](foundation/three-body-lean/ThreeBody/SpaceNewtonTransportProjection.lean)
  verifies local first variations. [HistoryFit](scripts/contracts/HistoryFit.lean)
  and [HistorySecant](scripts/contracts/HistorySecant.lean) check
  finite refit, growth and transfer estimates. [R30-A §2](research/R30-A.md)
  gives short witnesses but needs growth bounds for soundness.
  The [R30 §4](research/R30.md#4-why-failure-cannot-consume-the-horizon)
  common space for inaccurate starts uses exactly the extra information
  refuted by R30-H. Its reduced learner uses a symmetry test.

Bisect a success/failure pair of aligned prefix partitions. Extend
the success by one cell, normalize the linear error at its residual
scale, and search for a missing row. Promote an entire affine family
of joins by freeing the initial value. Follow one child if no extra
accurate direction fits; branch only with a dimension increase.
Check the precision recurrence as well as the number of visits:
constant dimension by itself need not give polynomial bit cost.
Check exact nestedness after rounding, nonmonotone prefix decisions
and false insertions. Seek a bound below a full traversal in log size
and identify whether it reaches the requested polynomial. No experiments.

**Result and adversarial check.** [R30-I](research/R30-I.md)
charges a batch rather than every proposed mode. On paper the
normalized correction avoids spending the initial precision twice;
dividing by the augmented scalar avoids amplifying an uncertain join.
The capacity tests are rational inertia counts, without singular
vector conditioning. The grouped search costs `2^O(b^(22/23))`
times a polynomial in input and precision for log-size budget `b`
as specified there. The binary test needs only polynomial precision
but has no polynomial visit proof for repeated intermediate splits.
Unlike cross interpolation no samples are supplied. Unlike R30 §5,
soundness uses an a priori size budget. No uniform polynomial
solver follows. [Lean](scripts/contracts/HistoryBranch.lean) checks
the separation, charge and reserve steps, not the algorithm.

**Second derivation before formalization.** Reuse the same
two-way estimate and rational tests, but keep the *first* block
of a single-child run as the reference for every restriction.
Guess the distance of the true augmented start to its low-residual
space once per dimension gain. Scale the capacity threshold inversely
with that distance. The absolute residual of the projected start
must stay small even when the operator bound on the space is larger.
Check that subtracting this projection before applying the finite
dimension lemma cancels the distance loss. This is an internal
refinement of R30-I, with the same external inputs above.

**Recheck.** [R30-I §7](research/R30-I.md#7-polynomial-time-on-a-fixed-size-promise)
now gives a polynomial paper bound on the R30-A size promise. A
backward estimate preserves separation for every descendant of
the reference block. A dimension gain pays only for the movement
of the projected start; this cancels the inverse distance in the
test. All wrong guesses are counted. The binary schedule supersedes
the grouped bound without an intermediate-split hypothesis.
[HistoryBranch](scripts/contracts/HistoryBranch.lean) additionally
checks these finite estimates and the additive reserve. R30-H
needs no symmetry test for this promise conclusion. The initial
polynomial log-size bound is still a parameter: unlike the full-frame
certificate of R30 §5 this does not justify accepting an early
success while trying unknown growth bounds.

## TB-210 · Can an unseen co-orbital mode sweep through many frequencies?

**Before formalization, 22 December 2026.** Try to disprove the isolated
implication of [R30-F §§1–4](https://github.com/stefan-ernst/three-body/blob/f32068e4e1c701f9e257b0be87547653563f72d0/research/R30-F.md) with two equal planets
related by a half-turn. Require an actual eccentric spatial solution,
not a solution of the averaged equations.

* [Robutel–Pousse §2 (1),(7)](https://arxiv.org/pdf/1304.1048)
  give the heliocentric momenta, indirect kinetic term and resonant
  sum and difference. [Prieur–Robutel §§2.1–2.2 (27)–(33)](https://arxiv.org/pdf/2604.00623)
  identify the inclined Euler branch at opposition, including the
  bifurcation near 146 degrees. They discard the remainder in (27)
  for that averaged analysis. A circular equilibrium alone would give
  no frequency sweep. Test a secular Poisson bracket **off** that
  family, then average the scaled odd equation directly, retaining
  bounded errors. Stability of all secular modes for infinite time
  is unnecessary.
* [REBOUND `gravity.c` 552–581](https://github.com/hannorein/rebound/blob/fbc838abcb9cec8bdea27c828631697b03f90ac0/src/gravity.c#L552-L581)
  propagates physical differences. Pinned `dcfa48c`
  [SpaceNewtonTransportProjection](foundation/three-body-lean/ThreeBody/SpaceNewtonTransportProjection.lean)
  bounds local variation defects; its [fast forecast draft, AA12–13](foundation/three-body-lean/docs/drafts/fast_forecast.md)
  uses finite differences of a near-identity cycle map. Use the latter
  argument on the **energy-parametrized** symmetric strobe with a
  uniform lag observation. Neither tangent integration nor that
  interpolation estimate supplies a width lower bound.
* Compare [R16 §7](research/R16.md#7-why-a-proof-using-only-polynomial-variation-cannot-work),
  [HistoryFit](scripts/contracts/HistoryFit.lean), [ProjectedClock](scripts/contracts/ProjectedClock.lean)
  and [R20d §6](research/R20d.md#6-what-buys-a-short-normal-energy).
  Extract distinct cosine bins on short slow-time windows. Check
  genuine intrinsic excitation, polynomial guard bits, all cuts and
  precisions for the central state, and survival under both removals.
  Test a scalar energy and exact symmetry restriction for discovery,
  including rounded starts, rejected trials and unconditional checking.
  No simulation or claim about the cost of general prediction.

**Result and adversarial check.** [R30-H](research/R30-H.md) gives
a paper counterexample. Energy replaces the common action, so the
fixed complex tube works directly in physical time without cycle
interpolation. The sign test uses high inclination; the near-planar
calculation only proves analytic nonidentity. A rational approach
at speed `1/m` tolerates any finite order of vanishing. The exact
odd equation retains bounded errors on the slow scale; no stability
claim from the circular model is imported. One squared-distance
difference kills all five symmetry columns and the entire central
signal. Squaring the displaced fits therefore avoids paying for
central profiles at unbounded probe precision. A narrow quadratic
guard controls growth. Exact symmetry permits verified polynomial
prediction on this family by the reduced R30 learner. The stronger
cell premise of TB-224 is not used. [Lean](scripts/contracts/CoOrbital.lean)
checks three implications only; general state-only discovery is open.

## TB-244 · Can order exchanges replace the zero-spin test?

**Before implementation.** [R8-B](research/R8-B.md) leaves an additional
integrated potential bound at zero spin when the events are pair
minima. [Montgomery, Thm 1.1](https://people.ucsc.edu/~rmont/papers/noSyzygies.pdf)
forces collinearities for zero angular momentum and negative energy
apart from Lagrange homotheties, including binary continuation. A
change in one coordinate ordering in space is a different event:
it need not be a syzygy and we require quantitative depth and time
at arbitrary spin and energy. The pin comparisons immediately below
apply here too: inertia floors are not pair floors, and
`checks/src/stable_events.py` uses flow panels for strict minima.
Neither [R20k](research/R20k.md)'s acceleration norm nor the local
[turn argument](ThreeBody/EndpointTurn.lean) gives the signed pull
on a whole interval of fixed coordinate order.

**Decision.** Use the sum of absolute components for one short pair,
then, if isolation is lost, the sum of the three coordinate ranges
of the entire configuration. On a fixed ordering each is a linear
projection; extreme bodies accelerate inward. Choose the decreasing
time direction separately at each stage. Test whether the resulting
time to a genuine order exchange or ordinary boundary is at most a
mass-dependent multiple of the initial gap to power `3/2`, with the
exchanging pair still short. Use the R8-B energy bound for the
converse. Stop at that implication; no observation algorithm or
numerical experiment.

**Result.** [R8-C](research/R8-C.md) replaces the pair-minimum and
zero-spin tests by one event bound. The [contract](scripts/contracts/OrderExchange.lean)
derives `u d² < 8 A³` directly from the Cartesian equations for
initial span at most `A`, nonpositive initial span derivative,
minimum mass at least `u`, unchanged extreme labels and the explicit
outsider distance test. With all three bodies the last test is empty.
Two applications give the paper event implication. Unlike the
syzygy result, these exchanges need not involve collinearity, and
the proof assumes no spin or energy sign. The arithmetic separation
and uniform sign computation remain open.

## TB-243 · Are close endpoints timed pair minima?

**Before implementation.** [R8-A](research/R8-A.md) makes uniform
inverse-gap height necessary for every explicit predictor. [R8](research/R8.md)
asks about one fixed future. The timing suggestion in archived TB-62
requires isolated passages and phase estimates. Here both the launch
and date vary; neither isolation nor a return law is available.

* [Sundman 1912, introduction and §§21–24](https://zenodo.org/records/2440705/files/article.pdf)
  distinguishes finite collision boundaries and bounds overall size
  away from zero at nonzero angular momentum. This does not bound the
  shortest edge. At the [pin](https://github.com/flyryan/three-body-lean/tree/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec)
  `ThreeBody/SpatialRatio.lean` and `SpatialHorizonFloor.lean` prove
  an input-only inertia floor for a spatial run in its own clock.
  Drafts `fast_forecast.md` (AA2) and `mass_scales.md` (BS5–6)
  bound the exterior speed during isolated passages given an overall
  floor; BS permits varying masses. Use ordinary-time versions and
  track the binary lengths. No prediction runtime follows from these
  estimates: even BS charges mass and negative-energy factors by value.
* The pin's `docs/drafts/encounter_count.md` (BF1) and
  `checks/src/stable_events.py` certify strict pair minima from
  regularized flow panels under margin tests. They do not separate
  those events arithmetically from rational dates. Local
  [virial](ThreeBody/VirialClock.lean), [moment](ThreeBody/GramNormal.lean)
  and [edge](ThreeBody/Dynamics.lean) identities apply on ordinary arcs.
  No solver or event list is assumed.
* **Decision.** Test an equivalence to separation in time **and**
  depth from pair minima (also finite ordinary boundaries), plus a
  log bound on accumulated potential only at zero centered spin.
  A bounded integral gives a past sample with all edges moderate.
  Without a nearby minimum a tiny edge must then stay tiny forwards.
  Two such edges contradict inertia convexity. For one, dilation
  and spin control the exterior velocity; compare the short-interval
  virial gain with exterior motion. Conversely use energy to control
  the time needed to halve a gap. Stop at the general reduction;
  no phase model, continuation through collision or experiments.

**Result.** [R8-B](research/R8-B.md) proves the paper equivalence.
The timing loss uses depth plus time error to power `2/3`. At
nonzero spin this gives endpoint loss up to additive `O(L+1)`.
At zero spin the supplementary integral equals a change in dilation
after energy drift. Both costs are necessary; their sum up to
constant factors and linear input cost suffices. No overall-size
minimum event, sign of energy or fixed mass range is needed. This
does not bound the arithmetic losses or the [R20k](research/R20k.md)
relative length. The latter is charged by value, not in bits.

## TB-242 · A fixed integer sign and the cost of writing an endpoint

**Before implementation, 24 December 2026.** For TB-240, separate
polynomial output length from the remaining computational question,
independently of the R20i scheduler. Can both be posed at time one,
on integer data, with the computation asking just one unit-gap
Cartesian sign? Stop at the general equivalence or an obstruction.

* [Chenciner, §1](https://perso.imcce.fr/alain-chenciner/CelMechSaari.2001.pdf)
  gives Lagrange–Jacobi and energy. [Moeckel](https://www-users.cse.umn.edu/~rmoeckel/notes/CentralConfigurations.pdf)
  discusses scaling. At `dcfa48c` the foundation's
  [sensor_eq](foundation/three-body-lean/ThreeBody/SpaceFlyoutCoulombImpactSensor.lean)
  reads binding from inertia derivatives. Locally [GramNormal.moment](ThreeBody/GramNormal.lean)
  and [PhaseDrift.similarity_on](ThreeBody/PhaseDrift.lean) check
  physical identities, the latter preserving masses. [R8](research/R8.md)
  prices velocities from positions at a fixed launch ordinary forever.
  We must control positions too, with varying inputs and no safe future.
* [Doron-Arad–Mossel v1, Thm 1](https://arxiv.org/pdf/2612.22767v1)
  treats distance hardness. [R15-A](research/R15-A.md) conditionally
  encodes TQBF by a coordinate sign. Neither gives the converse
  reduction for all ordinary inputs. [R31-A](research/R31-A.md) uses
  a real launch. [R20i](research/R20i.md) halts exactly on ordinary
  queries; [cmd/predict](cmd/predict/main.go) has finite certificate
  and time budgets. [R32-B](research/R32-B.md) can reject and
  [R30-I](research/R30-I.md) requires growth and width bounds.
* **Decision.** Differentiate `I−tI′+2Et²` to control `x−tv` by
  launch inertia and endpoint binding. Scale masses with space and
  signed time, clearing denominators exactly. Use tolerant comparisons,
  adaptive endpoint clearance and one inward difference. Charge
  off-gap calls explicitly. Distinguish ordinary-promise correctness
  from sound certification of ordinariness itself. No experiments.

**Result.** [R8-A](research/R8-A.md) gives the paper equivalence, with
the bit-cost reduction valid separately on the ordinary promise and
with a sound domain test. Only the endpoint gap enters output height.
One inward date suffices even at a negative query. The sign reduction
can promise final distances at least one if the integer size bound
holds. Without that distance promise, `O(L+p+g+1)` sign calls suffice
with no gap advice. Unlike a lower bound on the R20i schedule, the
comparison applies to every predictor under the same output convention.
DAM F.2 (481)–(482), (490)–(491) would already force `P=PSPACE` from
the sign algorithm alone, using the speed bound to normalize even
the whole arc. No general polynomial upper bound, class separation
or independent proof of the external reduction is asserted.

## TB-241 · Weight of the Newtonian correction

**Before implementation, 23 December 2026.** General endpoint step:
does the force update preserve polynomial-width witnesses without a
separate width assumption on its iterates? Stop at this implication
or a counterexample. It cannot give uniform coverage of ordinary
queries or bound the cost of discovering a representation.

* [Calvo–Makazaga–Murua (11)–(14)](https://arxiv.org/pdf/2406.03124)
  truncate Picard iterates in a small parameter with an outer order
  shift. [TaylorFourier.jl `integrate!`](https://github.com/jmakazaga/Taylor-Fourier/blob/main/code/TaylorFourier.jl#L252)
  uses supplied harmonics and floating-point arrays. Neither the
  periodic grid nor the numerical cost applies to our arbitrary real
  generators and signed primitive witnesses.
* [SpaceJet](foundation/three-body-lean/ThreeBody/SpaceJet.lean) at
  `dcfa48c` proves normalized scalar convolution. [PowerLogJet](ThreeBody/PowerLogJet.lean)
  uses Leibniz and algebraic roots in a power-log basis. [R17c §§2–3](research/R17c.md)
  counts correction trees; [TB-225](research/R30-G.md#7-from-values-to-derivative-profiles-in-lean)
  takes a finite value formula as input. None checks its weight
  directly on the Banach-valued `stage`.
* **Decision.** Factor out the outer `z` before induction. Allow
  weight `14j+10` in order `j` of the remaining bracket. A child
  brings this factor back, paying for up to four more seeds. Prove
  closure under analytic substitution at a zero constant term by
  the chain and product rules, including the inverse three-halves
  germ. Commute continuous linear observations and the primitive
  operator with jets. Check the result against the independent
  signed-integral `Recipe` specification including the empty sum.

**Result.** [R30-G §8](research/R30-G.md#8-the-newtonian-recurrence-in-lean)
proves the implication. Unlike the supplied-harmonic calculation,
[CorrectionJet](ThreeBody/CorrectionJet.lean) uses scalar analytic
substitution at zero and [CorrectionWeight](ThreeBody/CorrectionWeight.lean)
tracks the actual shifted iterates. The [contract](scripts/contracts/PointPrediction.lean)
forms the Jacobian and adjoint defect from input rows. It gives
weight `14j` for any derivative order `j`, `14m` for the sum below
`m`, then the same real profiles for the central correction and its
launch derivative. The seed space allows exact resonances and both
signs of time. The physical realization, full lifted profiles and
launch-only machine costs still require separate arguments. A width
witness alone does not bound the work at an arbitrary endpoint.

## TB-225 · From signed primitives to real lag profiles

**Before implementation, 22 December 2026.** In [R30-G §5](research/R30-G.md#5-width-is-enough-even-at-resonance)
does a bound on seed factors and primitives per product suffice for
the actual differentiated lag fits, independently of coefficient
height and the number of summands?

* [Calvo–Makazaga–Murua §§2,5.2](https://arxiv.org/pdf/2406.03124)
  use Taylor coefficients and Fourier labels for periodic or
  non-resonant generators, with a tensor grid for discrete interpolation.
  [TaylorFourier.jl `integrate!`](https://github.com/jmakazaga/Taylor-Fourier/blob/main/code/TaylorFourier.jl#L252)
  divides by nonzero multiples of a supplied frequency. We need an
  existence result even when a nonzero label sums to frequency zero.
* At `dcfa48c` [SpatialAverageSquare](foundation/three-body-lean/ThreeBody/SpatialAverageSquare.lean)
  evaluates a particular primitive in anomaly coordinates.
  [SpatialRows](ThreeBody/SpatialRows.lean) tracks powers and logs,
  [Spectrum](scripts/contracts/Spectrum.lean) checks one signed
  primitive, [PointPrediction](scripts/contracts/PointPrediction.lean)
  counts rates and bounds the derivative error. None supplies the
  real lag decomposition of nested integrals.
* **Decision.** Track a box of integer labels and a separate time
  degree. Add budgets at products, take maxima at sums and allow a
  zero-label constant at every integral. Translate inside that same
  span, split real and imaginary parts. Use Mathlib v4.36.0
  `Submodule.isClosed_of_finiteDimensional` in the pointwise topology
  to pass to launch derivatives with the *same* generators without
  differentiating a selected factorization. Test arbitrary collisions,
  negative time, large cancellations and the order of quantifiers.
  A budget on an expanded branch is not a time bound for enumerating
  a tree. The chart, derivation of the branch budget and R30 discovery
  remain distinct obligations.

**Result.** [R30-G §7](research/R30-G.md#7-from-values-to-derivative-profiles-in-lean)
uses the same dictionary before every cut and for both the correction
and its launch derivative. The [contract](scripts/contracts/PointPrediction.lean)
tests signed definite integrals and arbitrary finite formulas. At
branch weight `n` the real width is at most `2(n+1)(2nL+1)^5`.
The fixed-band premise is on approximant values near launch; the proof
needs no choice of differentiable coefficients. It cannot be inferred
from small central width alone; compare [R30-H](research/R30-H.md).
The remaining link to [PointResponse](ThreeBody/PointResponse.lean)
is to derive the bounded-weight formulas from the Newtonian recurrence.

## TB-224 · Point prediction without spectral identification

**Before implementation, 22 December 2026.** Does a physical
five-torus supply the *inequalities* of [R17c §2](research/R17c.md#2-a-finite-test-using-the-force)
at nearby grid points, and do those inequalities buy the full lifted
history hypothesis of [R30](research/R30.md)?

* **External.** [Chierchia–Pinzari, Thm 11.2](https://www.mat.uniroma3.it/users/chierchia/REPRINTS/Invent11.pdf)
  gives positive measure on the leaves with a common suspended
  Diophantine family. [Bounemoura–Farré, Thm 1 (3.1–3.3)](https://arxiv.org/pdf/2105.01297)
  assumes a canonical analytic torus chart. It controls a change on
  `3r`, an exponentially small Hamiltonian remainder and the integrable
  part relative to order one; it does not bound a wound complex flight.
  Use [R16d's section](research/R16d.md#keeping-the-axial-rotation)
  and shrink before taking derivatives. [TaylorFourier.jl](https://github.com/jmakazaga/Taylor-Fourier/blob/main/code/TaylorFourier.jl)
  takes `omega`, uses floating transforms and divides by nonzero
  harmonics in `integrate!`; it cannot be charged as a learner.
* **Lean.** At `dcfa48c`, [SpatialFormula](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  proves an exact series with unique clock inverse and disk tail, no
  profile bound. [Prediction](kam/Prediction.lean) uses `five_tori`;
  [VerifiedGrid](scripts/contracts/VerifiedGrid.lean) checks prediction
  to inverse mesh up to a constant. [Spectrum](scripts/contracts/Spectrum.lean)
  controls the pairing along a line, signed primitives, rational rate
  counts and a single Banach-space correction. It does not supply a
  differentiated error or the 21-dimensional learner.
* **Paper plan and failure tests.** Follow [R30-F §6 at f32068e4](https://github.com/stefan-ernst/three-body/blob/f32068e4e1c701f9e257b0be87547653563f72d0/research/R30-F.md#6-a-shorter-route-from-a-coarse-seed).
  Truncate the unwound chart directly, check the moving derivative
  including frequency shear and reciprocal differentiation, transport
  the pairing from zero (the passive chart need not be canonical).
  Reserve slack for a complex change of the initial defect only.
  Test Cauchy loss, zero-rate primitives, potentially unbounded
  coefficients, the three independent reciprocal directions and short
  launch words. Select uniform budgets before counting points. Charge
  [R30 §§2–5](research/R30.md#2-local-norms-and-budgets), including
  failures; no use of [R17-cell](research/R17-cell.md)'s identification
  or seed search. The chart transfer and learner remain paper obligations.

**Result and adversarial check.** [R30-G](research/R30-G.md) needs
only first offset jets at the point. The transported reverse product
has small derivative too, so even the derivative-energy bounds hold.
The normalized correction test tends to `1/16`, leaving room for
the initial perturbation without changing the rates. The corrected
column costs `40B+O(1)` guard bits. Counting labels after primitive
resets is valid at resonance; no bound on individual coefficients
is inferred. [Lean](scripts/contracts/PointPrediction.lean) checks
the differentiated iterate, real rate count, common-budget selection
and actual-length transfer. The grid theorem explicitly assumes
the local physical profile bound and R30 machine implication. The
derivation on paper uses the physical family, R16d and Thm 1 above,
not an oracle or the spectral search of TB-173. The `N²` horizon
is for point queries using compressed histories, not a new record
over R16d or a resolution of the isolated response problem.

## TB-222 · Can the missing spatial direction remember the marks?

**Before implementation, 21 December 2026.** [R15-B §7](research/R15-B.md#7-where-the-endpoint-problem-begins)
leaves open a symmetry-breaking response. Its isosceles clock
is easy by [R17d](research/R17d.md). The ambient variation need
not satisfy [R30-D](research/R30-D.md)'s moderate growth premise.
Seek an obstruction for **all spatial stays** on the calendar scale,
including the final date. This is a prediction question, not a test
of how long a given launch stays.

* [Moeckel](https://www-users.cse.umn.edu/~rmoeckel/research/Block5.pdf)
  studies isolating blocks and the saddle splitting; compare
  [Zhou–Long §3.2 (3.6)](https://arxiv.org/pdf/1510.06822v3)
  for the planar circular polynomial. The [pinned AA, final section](foundation/three-body-lean/docs/drafts/fast_forecast.md)
  gives the other eigenvalue and an exponential real-name input loss
  at fixed masses. These results do not bound the cost for short
  rationals. [R17e §2](research/R17e.md#2-reduction-and-the-missing-vertical-mode)
  uses a body frame singular at a line. Use the **spin** and the
  occupied Jacobi vector instead. Check resonances even at exact 2:1.
* [R17i §§2–4](research/R17i.md) and [SaddleEnds](ThreeBody/SaddleEnds.lean)
  already handle a slow saddle and one unresolved launch subtraction.
  Here the saddle is fast. Remove quadratics, use a mixed boundary
  solve on `ρ² T` small, and keep the unknown last scalar as a
  polynomial variable. [kickclock](cmd/kickclock/) supplies neither
  transverse forcing nor that mixed solution.
* [Faliszewski–Hemaspaandra, Thms 2.22–23 and minimum path proof](https://arxiv.org/pdf/cs/0506082#page=13)
  explain Toda's way of obtaining uniform consequences from short
  lists of joint answers. We need no P-selector. For each batch of
  same-length questions take its own latest date. Isolate roots in
  the one free coordinate and list all robust answer patterns. If
  this works, apply the minimum path argument to same-size padded
  formulas, then verify small circuits by self-reduction. Mere
  polynomial advice, or assuming a positive time buffer after the
  last reading, would give a weaker conclusion.

**Result.** [R15-C](research/R15-C.md) gives a paper obstruction for
any fixed positive rational masses, including the full symmetry-breaking
directions at R15-B's scales. On a promised stay of radius `ρ` about
the circular Euler shape with `(1+T)ρ²` small in spin units, the
joint list uses one scalar per time direction and includes terminal
readings. The mixed-boundary method and minimum path argument are
precedents; the spatial reduction and polynomial dependence on a
shared unknown link them. A same-size TQBF realization would imply
`P=PSPACE`. [Lean](scripts/contracts/EulerBatch.lean) checks the
frequency and sign estimates. Neither the terminal subtraction for
one rational launch nor the case of repeated excursions is resolved.

## TB-221 · How much motion fits in one projected order?

**Before implementation, 21 December 2026.** [R30-D §6](research/R30-D.md#6-what-this-distinguishes)
asks whether a wide pair response can hide on a narrow orbit. Test
the necessary geometry without assuming width or stability.

* [Boekholt–Vaillant–Correia §2.2, (3)–(6)](https://arxiv.org/pdf/2212.09745)
  use free-fall and flyby rates for step choice. [Antoñana et al.,
  Theorem 2, (11)–(14)](https://arxiv.org/pdf/2001.01221) bound
  a complex physical disk via sums of absolute pulls. A distant heavy
  source can accelerate a light pair together; exploit the **difference**
  instead. The pinned [Arb checker](foundation/three-body-lean/checks/series/newton_disks.py)
  validates proposed cells; [SpatialAverageSecant](foundation/three-body-lean/ThreeBody/SpatialAverageSecant.lean)
  rationalizes the inverse-cube difference. None of these comparisons
  bounds the number of cells by macroscopic direction changes.
* [Montgomery Thm 1](https://people.ucsc.edu/~rmont/papers/LeviS.pdf)
  concerns syzygies of bounded zero-spin motions. [R20d-frame §2](research/R20d-frame.md#2-a-rotation-frame-in-phase-space)
  uses concavity of the outer separation on a fixed line. Here labels
  keep order along an axis with projection margins in space, at
  arbitrary spin. Outer concavity alone misses an inner binary.
* Try the sum of the two adjacent log gaps and a large multiple of
  the outside log gap. Prove from `Solves` that its negative second
  derivative pays for all three free-fall rates squared, uniformly in
  mass ratios, with the projected speed terms retained. Use nearby
  axes and interior bounds to control analytic disks and tangent
  width. Reject any argument requiring comparable gaps, ignoring a
  common acceleration, or treating many turns as hardness. Test the
  reverse implication on the [fast circle](research/R20a-circle.md).

**Cut refinement, before implementation.** [Awerbuch–Kleinberg,
Prop. 2.2](https://www.cs.cornell.edu/~rdk/papers/OLSP.pdf) select a
maximum-volume basis of a compact spanning set. [BlockBasis](ThreeBody/BlockBasis.lean)
uses Mathlib's `det_updateRow_sum` in a rational discovery algorithm;
the pinned foundation's `SpaceSharedExtract` concerns mass centering,
not selecting rows. Apply the existence result to *approximants* of
the squared physical clock on any subset of the rows at one cut.
Transfer domination back to the exact positive rates before taking
square roots and integrating. Can this give one lag partition for all
rows with few turns, even when the exceptional times drift and there
are exponentially many rows? Neither a row oracle nor measurability of
the approximants is available. Use this to locate a possible failure
of R30-A, rather than counting only the total turns of the orbit.

**Result.** [R30-E](research/R30-E.md) bounds both rates on the
interior of a single projected order with margins. Comparing the
two pulls also in the complex disk avoids the absolute-acceleration
loss. The log-gap curvature and maximum-volume transfer are
[verified](scripts/contracts/ProjectedClock.lean); the disk, common
lag partition and width conclusions are paper arguments. The latter
use no optimization oracle. Under R30-A's promises, at a cut with
wide response the obstruction survives on rows with many turns
*in each row*. The fast inverse-mesh family meets this necessary
geometry too. The unresolved distinction is how successive turns
affect one another, not how many can occur.

## TB-219 · Fixed masses for the schedule

**Before implementation, 21 December 2026.** [DAM v1](https://arxiv.org/pdf/2612.22767v1)
Definition 3, Lemma 1.2, A.8–9 (68)–(84) separate a circuit-dependent
ordered calendar from the reciprocal updates in B–E. Their full
realization changes mass ratios. [R15-A](research/R15-A.md) and
[R30-C](research/R30-C.md) also do. The
[TB-60 branch](https://github.com/stefan-ernst/three-body/blob/98adf3d4ae64e41826e8884079aacaeb0e168155/research/R17.md)
obstructs energy transport with limited apsidal motion in a distant
planar hierarchy. Choose a different, spatial regime. At the pin
[AA](foundation/three-body-lean/docs/drafts/fast_forecast.md) and
[BS](foundation/three-body-lean/docs/drafts/mass_scales.md) charge for
long negative-energy times. Neither asserts efficient interval search
on this regime. The real-name records of AJ are a different input.

[Grotta-Ragazzo–Liu–Salomão §5 (5.6)](https://arxiv.org/pdf/2503.03226)
gives the reduced quartic coefficients. [R20a-kick §§1–3](research/R20a-kick.md),
[KickNormal](ThreeBody/KickNormal.lean), [KickClock](ThreeBody/KickClock.lean)
and [kickclock](cmd/kickclock/) give two reduced shifts and the
physical azimuth. Their raw `O(d)` scaled errors exceed the spacing
we need. [R17d](research/R17d.md) forecasts an individual date on a
much larger horizon; its list does not search the dates.

**Decision.** Tune the doubled vertical rate relative to rotation by
a rational approximation approached from below, with a small inverse
step. Supply an independent radial velocity. Keep the polynomial
corrections at both ends: at small vertical phase the even corrections
cancel, leaving a quadratic displacement plus a linear drift. Test
all returns, including those far from the target, and ordinary
integer dates. Compare interval detection and counting by substituting
a verifier with ordered input labels into DAM A.9. A schedule without
a feedback channel cannot by itself give the R15-A endpoint reduction.

**Continuous-time check before extending the result.** [Reif–Tate](https://users.cs.duke.edu/~reif/paper/DynamicSelfOrganization/papers/nbodysim.pub.pdf)
consider many particles at a specified target time. AA optimizes
pair distances over real windows with a time-dependent budget.
Here the base vector has an exactly zero vertical component. Use
the angle as a gate: a small ball about one horizontal vector can
only be entered near a complete turn. Check that the radial change
in that neighborhood is negligible and squared distance strictly
convex. Similarity should give a unit target with a fixed gap.

**Result.** [R15-B](research/R15-B.md) implements the ordered marks
with one fixed rational triple at both integer times and complete
turns. It keeps both endpoint corrections and uses a small timing
offset relative to the block length. With a [counting verifier](https://people.seas.harvard.edu/~salil/cs221/spring14/spr10-lec13.pdf#page=4)
in DAM A.9, a sliding fixed-duration window selects all witnesses
of one input. This yields NP-hard occurrence and #P-hard counts on
paper, for integer distance-band readings and also for continuous
visits to a fixed cylinder after scaling. The launch is common per
size. [Lean](scripts/contracts/ReturnGrid.lean) checks finite reductions.
The individual endpoints here are easy by R17d. A Newtonian update
responding to the marks is still missing for the fixed-mass version
of R15-A.

## TB-220 · Which Newtonian responses have to be composed?

**Before implementation, 21 December 2026.** Can the three rows
of launch derivatives of half squared distances replace all tangent
histories in [R30-A §3](research/R30-A.md), without a return layout?

* [Chenciner §§2.1, 2.4](https://arxiv.org/pdf/1111.1334) gives the
  common mass-symmetric force matrix and angular momentum as the
  pulled-back skew form. [Rein–Tamayo (6), (23)](https://arxiv.org/pdf/1603.03424)
  and [REBOUND](https://github.com/hannorein/rebound/blob/fbc838abcb9cec8bdea27c828631697b03f90ac0/src/gravity.c#L552-L583)
  give the inverse-cube and radial inverse-fifth terms, integrating
  variations alongside the reference trajectory. These are local
  equations, without a binary-date composition cost.
* The [pin](foundation/three-body-lean/docs/SideRecord.md) determines
  distance histories by exact jets; [Reduced](ThreeBody/Reduced.lean)
  evolves the Gram matrix. [LaunchVariation](ThreeBody/LaunchVariation.lean)
  pairs two **tangents** and [R20d-frame](research/R20d-frame.md)
  treats homogeneous vertical errors. Neither reconstructs an arbitrary
  forced variation from three radial channels with aligned width bounds.
* Pair an actual coordinate with a tangent coordinate in Lean. Integrate
  the uncancelled source; combine with the differentiated phase Gram
  matrix to solve on the image of the constant spin matrix. Test the
  kernel separately: a planar vertical perturbation must be invisible.
  Charge every variable denominator explicitly; real nonvanishing alone
  gives no low-width inverse. Stop at a physical sufficiency theorem if
  this fails to give state-only discovery.

**Impulse test, before extension.** [Dellago–Mukamel (3)–(5)](https://mukamel.ps.uci.edu/publications/pdfs/475.pdf)
use Poisson brackets for short pulses and ensemble response. Here use
one orbit, no averaging. [The pin's comparison](foundation/three-body-lean/ThreeBody/SpatialSideDecision.lean)
handles two exact records, not rank of the derivative. Check its
skew-coefficient argument at first order, including the equilateral
exception. Use the symplectic duals of the side jets to generate the
fixed-spin directions by actual pair impulses at six nearby dates;
Newtonian scaling and rotations must supply the missing spin changes.
Require polynomial bit conditioning of this span before claiming a
width transfer. Check the impulse duality on Newtonian tangents in Lean.

**Result.** [R30-D](research/R30-D.md) obtains a paper equivalence
with short tangent histories in the fixed span of the relative motion,
under state and stated reciprocal conditions. Up to eight individual
pair impulses among six dates suffice. A fixed-order launch test selects
them without the late trajectory. In the zero-spin plane a moving
velocity column with unit spin variation completes the fixed-spin
solutions by one primitive. In space the missing axis costs one
state reciprocal. This uses the pulse identity on individual motions
and a differential rank proof, neither an inference from ensemble
averages nor differentiation of an exact uniqueness implication.
[Lean](scripts/contracts/RadialTransport.lean) checks the physical
identities and reconstruction algebra. The rank selection, width and
prediction cost are on paper. Fast point evaluation need not give
short histories; this does not resolve the converse or TB-210.

## TB-217 · Can every question of a given length use the same rational orbit?

**Before implementation, 21 December 2026.** The fixed-real hardness
headline is already in [AJ at the pin](foundation/three-body-lean/docs/drafts/fixed_orbit.md)
and [AX](foundation/three-body-lean/docs/drafts/inertia_alphabet.md).
Rechecked [upstream at e8e367d](https://github.com/flyryan/three-body-lean/blob/e8e367d6e173816caf75ca6ff7b652ffd877c442/docs/Prediction.md)
without changing the pin. AX's rational finite records can cost linear
bits in the number of letters. [R31-A](research/R31-A.md) uses real
coordinates too. [DAM v1, Thm 1, p. 7 and F.2](https://arxiv.org/pdf/2612.22767v1)
give explicit rational inputs but encode the instance in the launch;
they ask about one fixed system. Seek an intermediate quantifier:
**one polynomial-time generated explicit launch per binary length**.

* Use the usual quantified reachability formula ([Chattopadhyay–Murali,
  §2.2](https://www.cs.cornell.edu/courses/cs6810/2026sp/lec7.pdf)) with
  input cells free. DAM Definition 2, (28)–(38) use both assignments
  in positive orientation in an existential gate, counting identity
  slots. [EncounterWord](ThreeBody/EncounterWord.lean) proves the whole
  word and [EncounterPrefix](ThreeBody/EncounterPrefix.lean) checks
  one inner cut. [R29-G §§2–5](research/R29-G.md) changes the formula
  with the instance. Its uniform physical expansion and
  [R29-H §5](research/R29-H.md) allow inspecting other **regular**
  prefixes. The paper estimates are inputs, not consequences of the
  external Lean headline. The [R20i machine](ThreeBody/EndpointMachine.lean)
  supplies no uniform fast preprocessing guarantee.
* [Representative equivalence, Def. 7](https://arxiv.org/pdf/1012.3018v1)
  addresses preprocessing a fixed part. Here a direct advice argument
  suffices if the entire launch and threshold depend only on length.
  This would be a conditional limit on reuse even with unlimited setup
  time and polynomial retained space.
* **Decision.** Put an always-false gate around the open formula,
  then existentially bind the address. Verify that each chosen positive
  child is entered with identity response and count the preceding bits
  without learning its truth. Use Kepler timing to remove the varying
  baseline, and Newton scaling to reach integer dates. A truth-dependent
  prefix, an unresolved baseline at signal precision, or a scaling
  depending on the address would defeat this transfer. This cannot by
  itself settle [R15](research/R15.md).

**Result and scope.** [R15-A](research/R15-A.md) puts all `2^r` inputs
on one orbit. [Lean](scripts/contracts/EncounterAddress.lean) checks
the unsimplified prefix, index, order and conditional scalar margin.
The paper transfer uses R29-G's uniform regular response, including
its individual position estimates, with the DAM physical bounds.
It time-adjusts the Kepler reference at each address, chooses one
dummy prefix and rescales once. Two alternative calendars give
one distance against a length-only threshold or one Cartesian sign
at unit accuracy. Their integer dates have a common binary length.
Polynomial retained advice and fast queries would imply
`PSPACE ⊆ P/poly`. Unlike DAM's main reduction the instance bits
do not set the launch; unlike AJ, data are explicit rationals. The
mass ratio still grows, so DAM's p. 7 fixed-system question is open.

## TB-216 · Reading the effect of a whole block

**Before implementation, 21 December 2026.** [R29-H](research/R29-H.md)
recovers an index and one projected product, not the truth of every
interior block. [R30-B](research/R30-B.md) shows that a short record
can miss the relevant context even on easy launches. Does *uniform*
distance prediction reveal the block answers at arbitrary assigned
branches? Can we classify whole date intervals by a law for combining
assignments, holding the physical launch fixed at each size?

* [Huang–Sebek–Martin, §II, (2)](https://doi.org/10.1103/PhysRevSTAB.13.114002)
  fit a transfer matrix from phase-space observations spanning the
  input directions. Here there is only one scalar and one launch.
  [EncounterWord](ThreeBody/EncounterWord.lean) checks both orientations
  of the compiler; [EncounterPrefix](ThreeBody/EncounterPrefix.lean)
  checks one specific growing mode. The pinned foundation's
  `SpaceNewtonTransportTable` materializes signed products on a local
  grid; it does not recover them from a distance. Try the two positive
  copies with different incoming columns in the outer false disjunction.
  Across a lower shear, a preserved area should force one visible
  difference without any bound on the condition number of the prefix.
* [Pan–Vardi §§2–3](https://www.cs.rice.edu/~vardi/papers/cp042.pdf)
  and [CUDD's abstraction routines](https://www.cs.rice.edu/~lm30/RSynth/CUDD/cudd/cuddBddAbs.c)
  combine restrictions symbolically; intermediate diagram size can
  dominate. Prefer an algorithm-independent test where available.
  [Creignou–Khanna–Sudan ch. 6](https://doi.org/10.1137/1.9780898718546.ch6),
  [Chen Thm 2.26](https://arxiv.org/pdf/cs/0607106) and
  [the statement with constants, Thm 2.2](https://arxiv.org/pdf/cs/0406006)
  give the Boolean quantified constraint dichotomy. A common AND, OR,
  majority or minority operation preserving all relations gives P;
  otherwise PSPACE-completeness. This concerns explicit constraints,
  not measurement times. [Aspvall–Plass–Tarjan](https://doi.org/10.1016/0020-0190(79)90002-4)
  give the two-literal example.
* Test the transfer on one polynomially generated rational launch per
  size. Select a relation menu and then the constraints by universally
  bound address bits, with false completed branches. For the upper
  bound every required partial assignment must still give an allowed
  constraint problem; for hardness one outgoing date must suffice without
  solving any skipped branch. Stop if this needs a supplied syntax
  tree, variable launch per address or precision growing with nesting
  beyond a constant number of bits relative to R29-H's signal scale.
  Keep the physical estimates external as in R29-G/H. [R31-A](research/R31-A.md)
  instead fixes a computable real launch for all sizes.

**Result.** [R30-C](research/R30-C.md) obtains two columns inside one
word. Taking differences on both sides of a turn uses their area
without estimating a transfer matrix by least squares. Eight outgoing
distance readings recover any assigned subformula for layouts available
from the launch. For the constructed intervals the layout is regenerated
from length; no general parser is assumed. Balanced addresses match
the incoming and total actions, and a single date selects an arbitrary
quantified constraint instance. Thus the existing four-operation test
classifies those intervals, at one precision per launch, conditional
on the R29-G/H inputs. Disjoint triples show why freedom of wiring
matters. The [contract](scripts/contracts/EncounterBlock.lean) checks
finite implications, not the classification or orbital estimates.
The concurrent [R15-A](research/R15-A.md) independently selects all
same-length instances via existential address branches and calibrates
integer dates at unit accuracy. R30-C uses universal branches and
keeps the original bounded units to compare easy and hard intervals
and to read arbitrary interior blocks.

## TB-215 · When the other start is in the same orbit closure

**Before implementation, 21 December 2026.** Can the [R31](research/R31.md)
separation obstruction survive *every* polynomial launch equation at
a fixed bounded nonperiodic launch? Test the real version first; do
not transfer the result to exact rational inputs by rounding.

* [Guardia–Martín–Paradela–Seara v1, Thm 1.4, §§6.1–2, pp. 28–32](https://arxiv.org/pdf/2207.14351v1)
  give a reduced hyperbolic shift and a rotation extension for planar
  positive masses not all equal. Use a compact finite alphabet only.
  A shift step is not a unit of physical time, and density downstairs
  does not give a prescribed absolute rotation upstairs.
* [Vasiliev–Pavlov Thms 2,4](https://arxiv.org/pdf/1704.08762) concern
  Sitnikov and real input precision. [DAM v1 p.7](https://arxiv.org/pdf/2612.22767v1#page=7)
  vary rational inputs. Pin `dcfa48c` [AI (AI3–4,10–14)](foundation/three-body-lean/docs/drafts/final_motions.md)
  gives positive-mass spatial two-sided joins; [AJ (AJ1–2)](foundation/three-body-lean/docs/drafts/fixed_orbit.md)
  already encodes every E language with a polynomial-time real velocity
  at fixed physical samples. These are drafts. Neither that one-sided
  construction nor the [R15](research/R15.md) tape supplies an alternative
  start in the *same* orbit closure. [R20a-jet](research/R20a-jet.md)
  finds equations but cannot remove limit points. The [R20i machine](ThreeBody/EndpointMachine.lean)
  charges exact rational inputs; [R31's Lean test](ThreeBody/EndpointPrice.lean)
  has global joins. A failure for the latter need not apply to the former.
* **Decision.** Use dense words in both time directions. Pull two
  lifts back along the same negative returns and use compact group
  recurrence ([Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Group/SubmonoidClosure.lean#L93-L97),
  `closure_range_zsmul_eq_nsmul`) to align phases. Test separation at
  equal physical times by the first clock discrepancy on a transverse
  section. If it works, apply it to the finite-alphabet return above
  and independently adapt AJ with gaps to insert a dense future.
  Failure of phase alignment, a third-body collision, or a loss of the
  clock margin would invalidate the relevant transfer. Rationality
  of a qualifying section point is not assumed.

**Extension before implementation.** Can we make the GMPS launch
itself polynomial-time computable and separate predictions at a
*prescribed* date, without assuming effective coordinates at infinity?
[Meyer–Sell, pp. 127–133](https://da.lib.kobe-u.ac.jp/da/kernel/0100499537/0100499537%20in%20infty%20PDF.pdf)
invert a hyperbolic sequence derivative in the sup norm for shadowing.
This is not a bit-cost estimate. GMPS (13)–(16), (21), (59), pp. 31–32
give the cyclic variable, energy reduction and ordinary finite returns.
AJ1 uses rational corrections at single sites with small couplings;
there is no such smallness assumption here. Use finite rational tables
for a **truncated inverse** at fixed accuracy, after moving sections to
ordinary algebraic slices. Test the residual by the same finite physical
arcs as in AJ, with the launch chosen by the contraction. Replace AJ2's
short/long height test by long constant blocks around two disjoint
reduced periodic traces. This would remove dependence on AI–AJ and
cover arbitrary fixed unequal positive rational masses, with full-state
readout. It fails if the truncation radius must grow with precision,
the phase drifts beyond the block, or the chosen cycles coincide as
flow traces. The cost claim is nonuniform in the fixed dynamics.

**Scalar refinement before writing up.** GMPS p. 32 gives unbounded
returns in the *same* countable shift. Periodically approximate a
single large excursion before fixing the finite alphabet. Use
[the virial identity](ThreeBody/VirialClock.lean#L47-L60) at the
global inertia maximum, integrated twice to control displacement
without a uniform speed assumption over the countable shift. Compare
[AI1](foundation/three-body-lean/docs/drafts/final_motions.md) (outer
Jacobi radius) and [R15 §3](research/R15.md) (fixed-time distance on a
different tape). For a prescribed pair reading we need a high window
wider than the *low* return period. Subtract a fixed transition clock
correction after a long low guard; a drift bound depending on the
high period alone would not suffice.

**Result.** [R31-A](research/R31-A.md) uses GMPS directly, with a
finite-alphabet continuation to rational energy and spin in ordinary
slices. The two-sided inverse table gives a polynomial-time real
launch; the integrated virial estimate and a fixed clock correction
give **one pair**, at `Wk²`. Unlike AJ's prescribed rational placement,
the coordinates here may all be real. Unlike a bare shadowing or tape
argument, the alternative starts belong to the same physical closure
at every long signed date. This answers the real-data price question,
conditional on GMPS, not the explicit rational one. The clock-window,
rotation and price reductions are [Lean checked](scripts/contracts/ReturnClosure.lean);
the physical and bit-complexity transfer is on paper.

## TB-210 · Can an early piece of one record predict its shifts?

**Focused follow-up before implementation, 21 December 2026.**
Return to [TB-169](research/R29.md). Test a stronger, observable
condition on an isolated orbit: every translate is approximable with
bounded weights from a short prefix of translates. No variations.

* [Balle et al., Thm 2.1 and Lemma 4.1](https://borjaballe.github.io/papers/preprint-bclq13.pdf)
  use an exact Hankel rank factorization to recover a weighted
  automaton. [Arbabi–Mezić, Prop. 1](https://arxiv.org/pdf/1611.06664)
  give an almost-everywhere limit on a finite invariant space in
  the ergodic setting. [PronyMethod.jl](https://github.com/IlianPihlajamaa/PronyMethod.jl/blob/2a132488dffee18f9db43313f8881a6725b8510e/src/Prony.jl)
  computes roots of a fitted recurrence. None gives the following
  finite error budget for a binary index. Use polynomial-time rational
  linear programming (Schrijver, *Theory of Linear and Integer
  Programming*, Thm 13.4) to refit at each doubling, not a long
  power of a fitted companion matrix.
* The pinned `dcfa48c` [side record](foundation/three-body-lean/docs/SideRecord.md)
  gives uniqueness, not the cost. [R17b §§2–4](research/R17b.md)
  recover separated tones using moments; use the underlying tone
  estimates to test the condition without giving the algorithm any
  frequencies. [R30-A](research/R30-A.md) gives a promise verifier,
  not isolated discovery. Try transferring the fit through symmetry
  of the **same** scalar time sums. Price every refit and every seed
  sample. On [R29-H §5](research/R29-H.md#5-the-scalar-that-remains)
  compare identical copies of a false wrapper before the amplified
  [R29-G cut](research/R29-G.md#4-exact-growth-of-the-observed-contrast).
  This tests accumulated response after removing the indexed clock
  and reference, without rechecking the external physical estimates.
  Stop at the visibility condition. No experiments.

**Result.** [R30-B v1](https://github.com/stefan-ernst/three-body/blob/b64b15330a5eacfa919a0422ebaa685691e2023c/research/R30-B.md)
transfers a bounded fit by exchanging the lag and start. Only one
LP per binary digit is needed; no root recovery or long matrix
power. The R17b paper tone estimates suffice for this promise.
The discrete R29-H product repeats on two copies of the identity
wrapper but differs at the amplified offset. The normalized distance
conclusion uses R29-H's external estimates and bounded weights. The
same obstruction on a syntactically easy family limits what this
says about hardness. [Lean](scripts/contracts/DelayFit.lean) checks
the finite refit, transfer, doubling and identical-window implications.

## TB-210 · What an orbit alone certifies

**Before implementation, 21 December 2026.** Drop the first-variation
width from [R30](research/R30.md). A rounded restart need not be
the true state. Does the rank of just the true solution suffice?

* [Bachmayr–Dahmen, Algorithm 5.1, Theorem 9](https://arxiv.org/pdf/1304.7796)
  use an operator contraction and recompression. A polynomial bound
  on **log** inverse norm gives no affordable Richardson count here.
  [Bachmayr–Jin–Sachsenmaier–Vismara, §§4–5](https://arxiv.org/pdf/2608.06905)
  control spatial ranks over successive time steps. [TT-Toolbox](https://github.com/oseledets/TT-Toolbox/blob/master/%40tt_tensor/tt_tensor.m)
  sweeps SVDs through an input array. None supplies an implicit
  chronological solve. [Kawamura, Thm 3.2](https://arxiv.org/pdf/1004.4622)
  has a computable Lipschitz field with a PSPACE-hard solution, not
  a width promise on these binary Newtonian inputs. Try proving
  two-sided promise certificates by bounded row selection at every
  cut and [R30's](research/R30.md#2-local-norms-and-budgets) residual
  estimate. A short witness need not be deterministically discoverable.
* [Féjoz §2](https://www.ceremade.dauphine.fr/~fejoz/Articles/Fejoz_2014_nbp.pdf)
  gives the Galilean and scaling symmetries. [Yomdin Thm 1.3](https://arxiv.org/pdf/0911.1937)
  controls polynomials from finite norming sets. For first differences
  use a sharper elementary axis-pair count on a Cartesian grid, not
  interpolation over a whole ball. [R19c §2](research/R19c.md#2-bootstrapping-the-true-variation)
  and [EndpointProbe.frame](ThreeBody/EndpointProbe.lean) bootstrap a
  full frame of secants via the mass form. The pinned `dcfa48c`
  [transport projection](foundation/three-body-lean/ThreeBody/SpaceNewtonTransportProjection.lean)
  checks supplied local data. Neither derives aligned widths.
  Use *pairs* of physical histories, possibly neither through the
  center; recover transverse reciprocal offsets by variation of
  constants, checking closure of width under integration even for
  arbitrary nonmeasurable profile factors. Test the gap on the
  [R16 §7](research/R16.md#7-why-a-proof-using-only-polynomial-variation-cannot-work)
  variable rotation with its initial amplitude set to zero. No experiments.

**Result.** [R30-A v1](https://github.com/stefan-ernst/three-body/blob/2fa87f69657de6aea59041173858f4fff1d9140d/research/R30-A.md)
selects bounded row combinations independently at each cut. Rounding
them gives a polynomial-size broken-residual witness without constructing
the full table. With the size promise this gives both yes and no
certificates for gapped prediction; the witness search remains open.
For discovery the count `>M¹¹` in an `M¹²` launch grid supplies every
relative axis, with different pairs allowed. R19c's symplectic bootstrap
at an anchor and one integral for the independent offsets recover the
full R30 condition from a physical ensemble. [Lean](scripts/contracts/HistorySecant.lean)
checks the pair count, finite width transfers and one rounding layer.
The complexity and Newtonian conclusions are on paper. The zero-amplitude
example rules out inferring the variation width from the isolated
state by polynomial-field arguments alone.

## TB-214 · One convex search for a signed endpoint

**Before implementation, 21 December 2026.** Can [directional tides
and rates](research/R20d-frame.md#1-recovering-the-local-data) give a
static search at any ordinary spatial date, including the missing sign?

* [Fantuzzi–Goluskin (2.5), Thm 2.1](https://arxiv.org/pdf/1907.10997)
  use pointwise transport inequalities for peak bounds; their sharpness
  theorem assumes compact confinement and existence from a neighborhood.
  [Henrion–Korda (16), Thm 2](https://arxiv.org/pdf/1208.1751)
  dualize a constrained region-of-attraction LP over measures. Neither
  gives the binary date cost of deciding the branch of one launch.
  [TMJets21a `post`](https://github.com/JuliaReach/ReachabilityAnalysis.jl/blob/00760867ac82bbf3aa448e34b9d2e5f4c998aa4c/src/Algorithms/TMJets/TMJets21a/post.jl)
  calls validated integration and builds a flowpipe. The pinned
  [spatial series and tail](foundation/three-body-lean/ThreeBody/SpatialFormula.lean#L48-L70)
  use a disk clock; [BJ](foundation/three-body-lean/docs/drafts/polynomial_collapse.md#a-search-using-only-polynomial-bit-work)
  gives rational ellipsoid arithmetic for a different feasibility problem.
* [R20 §3](research/R20.md) searches one new graph row at a time;
  [R20a](research/R20a.md) allows unknown start sets but joining two
  unknown sign predicates is not linear in their coefficients. Reuse
  [its checked continuation](ThreeBody/EndpointDomain.lean) and
  [R20a-jet](research/R20a-jet.md) for exact restrictions (compare
  [Binyamini Cor. 1](https://arxiv.org/pdf/1406.1858), finite order on a
  nonsingular polynomial trajectory). [R20i](research/R20i.md) already
  gives ordinary termination; [R30](research/R30.md) assumes small
  aligned widths for the motion and variations. The target here is a
  different sufficient cost condition, not termination alone.
* **Decision.** Bound the cost of a bad prefix or a wrong endpoint by
  adding the costs of its two halves. Test on all triples, jointly in
  all coefficients and the answer. Use a mixed product of one edge at
  the two ends to preserve relative sign. Test completeness by compact
  path separation; use [Basu Thm 2.27](https://arxiv.org/pdf/1409.1534)
  at fixed state dimension and BJ for discovery. Check the cost against
  the [off-circle disturbance](research/R20a-circle.md) and distinguish
  a small number of levels from a bound on polynomial degrees and bits.

**Result.** [R31](research/R31.md) gives a joint affine search with a
strict margin obtained by translating the prices. A bounded polynomial
step and a sum of rim penalties replace the planned qualitative separation
argument and give a polynomial precision bound at a fixed query. This
does not imply an efficient date bound. Even with perfect cells,
[EulerPrecision.common and separated](foundation/EulerPrecision.lean#L102-L123)
force linear degree plus log height in the top unrestricted price.
The automatic quadratic restriction removes the obstruction on that
example. [R30-A](research/R30-A.md) gives witnesses for one history
and discovery from an ensemble; neither is needed as input here, nor
do we deduce small prices from those hypotheses. The [contract](scripts/contracts/EndpointPrice.lean)
checks soundness and finite inequalities. Search, sizes and physical
application of the lower bound are paper arguments.

## TB-218 · Switching dates after noisy replies

**Before implementation, 21 December 2026.** Can one improve the
23-date guarantee of [TB-204](research/R17a-count.md) by choosing
some dates after seeing readings, keeping its arbitrary `c/H` errors?

* [Krieg–Novak–Ullrich](https://arxiv.org/pdf/2412.06468) allow
  designed continuous measurements of vectors. The pin's
  `SpatialDimensionAdaptive.adaptive` (namespace `MeasurementDimension`)
  and `SpatialWeighedLower.lower` use smooth fixed-history measurements
  on open parameter sets and indistinguishable exact curves for impact
  data. Here the only sensors are time evaluations; recovering a discrete
  label from noisy replies on a grid need not recover a continuous state.
* [Breiding et al., Answers 2–3](https://arxiv.org/pdf/2108.13208)
  concern finite fibers of generic linear/polynomial measurements.
  [Sontag Thm 1](https://arxiv.org/pdf/math/0111135v2) concerns exact
  identification. Neither supplies uniform separation on the **limits**
  of the normalized secants in TB-204 after conditioning on answers.
  Use [Loi, §1](https://maths.anu.edu.au/files/CMAProc43_Loi1.pdf)
  on restricted analytic functions, [Coste Thms 3.18, 3.22](https://arxiv.org/pdf/2611.32426)
  for fiber and boundary dimensions. Use only existence of a finite
  rational menu; keep TB-203's polynomial fits, without a subanalytic
  decision oracle.
* **Decision.** Try `2+1+17`: on the boundary, time and similarity
  should spend two dimensions for the common values, and variation
  of one endpoint two more for their normalized differences. A third
  date should cut every positive-dimensional jet cell and lower the
  boundary count once more. Use compact projection (Mathlib
  `isClosedMap_fst_of_compactSpace`) for robustness. For a converse
  use [Bostan–Dumas](https://arxiv.org/abs/1301.6598) on ten independent
  analytic variations, then count quantized Newton coefficients
  generated online, since the TB-204 eleven-date packing depends on
  the entire schedule. No orbit simulations.

**Result and second check.** [R17a-adapt](research/R17a-adapt.md)
gives **11–20** adaptive readings on paper in sufficiently short
windows. Two fixed dates, one switched date and seventeen final
dates suffice in every window. The two common answers cut two
parameters of the boundary by isolation on each time/scale orbit,
even when the Jacobian is singular. The normalized difference imposes
two further independent cuts. Compactness keeps the order of decisions
under noise. Conversely, the Wronskian argument yields within-label
separation simultaneously for all short ten-date designs on a positive
subset of each family. Quantized Newton words give the adaptive
contradiction. The previous eleven-date obstruction still requires a
fixed design. [Lean](scripts/contracts/AdaptiveLabel.lean) checks
the order argument for invariant shifts, noisy margins and finite
word count; physical geometry, dimension and bit costs are on paper.

## TB-204 · Counting fixed scalar dates

**Before implementation, 21 December 2026.** Can eleven fixed scalar
dates always suffice at the sharp precision in an arbitrarily short
window? Is there a concrete uniform count on all TB-203 rows?

* [Sontag Thm 1 and Remarks 1.1–2](https://arxiv.org/pdf/math/0111135v2)
  separate distinguishable analytic responses by `2r+1` experiments.
  [Analytic inverse problems Thm 2.6, Cor. 2.7 and Thm 3.4](https://arxiv.org/pdf/2608.14324)
  distinguish uniform from pointwise identification and use normalized
  secants under differential injectivity. The pin's `SpatialWindowSharpBudget`
  treats a finite list of proposed impact motions. Need Lipschitz control
  of a **jet**, including singular limits, with rational dates. Try
  compactifying normalized jet differences after quotienting two axial
  rotations, then use the TB-201 companion system.
* [Petrica–Popescu Thm 2.2](https://arxiv.org/html/2408.14616v3)
  gives short-design rank locally; [Baranowski](https://arxiv.org/pdf/2610.15906)
  studies minimax state recovery at singular schedules. Here we want
  only a discrete frequency. Test whether rank loss compresses the
  volume of the observed grid while a fixed-label slice retains rank.
  [Chierchia–Pinzari Thm 11.2, (11.1)–(11.2)](https://www.mat.uniroma3.it/users/chierchia/REPRINTS/Invent11.pdf)
  supplies tori of high relative measure near coplanar circles, not
  an observability determinant or a count of rounded labels.
* **Decision and finite checks.** For eleven rows vary the sight axis.
  Test absolute irreducibility of the degree-ten reduced determinant
  by the closed-form rank test ([Ruppert matrix, §1](https://homepages.math.uic.edu/~jan/mcs563s14/lec30.pdf)).
  Compare `scripts/eight_match.py` for inverse-cube Taylor recurrence;
  use exact first variations over a prime field instead of intervals.
  Check one generic specialization for rank 109 on pairs of degree
  at most nine and one circular specialization for nonzero sixth
  mass coefficient. Stop at these two identities; a failed rank or
  zero coefficient rejects that certificate. The circular limit is
  only to produce a sign change on a positive-volume spatial family.

**Result and second check.** [R17a-count](research/R17a-count.md)
gives **12–23** for the worst-case nonadaptive count in arbitrarily
short windows on paper. Applying the incidence argument to a compact
semialgebraic family of normalized jet differences yields Lipschitz
control on all rows, including singular limits. For the obstruction,
the [exact checks](scripts/label_rank.py) gave rank 109 and sixth
coefficient 10 mod 101. CP's relative measure estimate puts spatial
witnesses in the sign neighborhood. Irreducibility forces a rank loss
transverse to the frequency slice for some orientation, even though
local full rank is generic. Packing **within** each label before
rounding forces ambiguity **between** labels after rounding; a
state inverse bound alone would not imply this. The dates may vary
with depth. [Lean](scripts/contracts/LabelCount.lean) checks compact
separation and the finite decoding contradiction. The Newtonian
specialization, dimension, volume and algorithm estimates are on paper.

## TB-205 · Discovering reusable histories

**Before implementation, 21 December 2026.** Return to the structural
question of TB-169. Can low approximate rank of aligned blocks of the
actual orbit and its first variation suffice without any feature map
for predicting from a new state?

* [Dolgov §3.4, Algorithm 1](https://arxiv.org/pdf/1403.8085) enriches
  space-time tensor trains with residuals. [tAMEn](https://github.com/dolgov/tamen/blob/2179572837184fad0d1dfbb7f4837c011142e7e7/tamen.m)
  uses adaptive intervals, limited sweeps and local solves. Neither
  step counting nor convergence from a rank promise for this nonlinear
  initial-value problem follows. [Qin et al., Thms 2–4](https://arxiv.org/pdf/2207.04327)
  analyze cross interpolation with selected samples or their existence.
  We have no sample oracle. [Cohen–Musco–Pachocki, Thm 2.2 and
  Lemma 3.1](https://arxiv.org/pdf/1604.05448) bound online leverage
  by determinant growth on supplied rows. Use that potential on
  implicit chronological prefixes and separately on failed fits.
* [R16-learn](research/R16-learn.md) uses known monomials in restart
  states, with a common approximation on nearby balls. Its
  [volume identity](ThreeBody/BlockVolume.lean) recovers the inverse
  fundamental matrix. [R16-check](research/R16-check.md) contracts
  residuals with monomial bounds. Compare the pinned `dcfa48c`
  [transport check](foundation/three-body-lean/ThreeBody/SpaceNewtonTransportProjection.lean)
  on supplied local data. None locates an unknown temporal subspace.
  [TB-158](research/R16-cell-scale.md) supplies restart fits; the
  [TB-169 flyby](research/R29.md#4-same-masses-and-final-date-high-width-easy-queries)
  defeats unrestricted shift rank. Test both. Use the external
  [DAM v1](https://arxiv.org/pdf/2612.22767v1) estimates (92)–(95),
  (107), (119), (224), (291), (449a), E.2 and F.2 to test a dyadic
  cut on the hard family. A failed test is not a runtime lower bound.

Try chronological linearized least squares in the span of previously
split blocks. Extend only across small Gram determinant changes or
one Taylor cell. Refit the entire prefix at each step to avoid
compounding losses. An unsuccessful fit must add information even
after rounding; store more accurate child joins, never the hits.
Use first variations to cover the actual displaced starts and to
check the final answer via independent launch probes. As a negative
control for necessity, vary the rational eccentricity in
[R20a-ellipse §1](research/R20a-ellipse.md#1-the-leaf-and-the-clock):
the Kepler inverse loses bits as the minimal radius shrinks, but
its logarithmic price is charged in the launch. No experiments.

**Result.** [R30 v1](https://github.com/stefan-ernst/three-body/blob/924562a50f818cd44e156198aa08f70272518461/research/R30.md)
uses the initial-value equation to choose coefficients without cross
samples. A refit of the whole prefix pays for a quadratic predictor
error rather than iterating a linear loss. The determinant bound on
stored joins uses a common space only for the exact state and its
first variations; it charges misses even at the rounded starts.
[Lean](scripts/contracts/HistoryFit.lean) checks the finite reset,
novelty, determinant growth and separated peaks implications. The
rank-to-bit theorem and physical applications are on paper. TB-158's
disk and polynomial estimates give the condition, as does TB-169's
isolated flyby, despite its unrestricted shift width. Conditional on
DAM's estimates its drifting central passages violate the condition;
the fixed-mass eccentric control does so unconditionally while allowing
fast inversion. This tests the representation, not hardness. R30-A
asks whether the variation width assumption can be removed.

## TB-203 · Sharp precision without choosing a chart

**Before implementation, 21 December 2026.** Does TB-201's fixed
stencil work on every TB-182 row with error `c/H`, keeping even the
old rounding budget `h`? Its algebraic reconstruction loses a constant
factor in the bit count. Local Jacobian tests do not cover singular
limits or two distant launches with the same trace.

* [Malgrange VI §1, pp. 86–87](https://mathweb.tifr.res.in/Documents/Publications/Studies/SM_03-Ideals-of-Differentiable-Functions.pdf)
  characterizes the smooth ideal of analytic generators by formal
  membership at every point; [Bierstone–Milman Thm 10.1](https://www.numdam.org/item/AIF_1987__37_2_49_0.pdf)
  treats matrices. Hence the ideal is closed. Uniform boundedness
  (compare Mathlib `Analysis/LocallyConvex/Barrelled.lean`) should
  control evaluations divided by the size of a two-copy jet by
  finitely many smooth seminorms. This needs **membership**, not
  equality on the zero set. The pinned `SpatialSignalCompare` and
  [TB-201](research/R17a-fixed.md) supply finite equality and a
  short-time Lipschitz test, without a long-time uniform constant.
* [Bounemoura–Farré Thm 1](https://arxiv.org/pdf/2105.01297)
  gives a translation normal form on shrinking tubes, not measured
  frequencies. [Laskar analysis Thm 1.2](https://arxiv.org/pdf/2608.02182v1)
  estimates a frequency of an analytic quasiperiodic input.
  [NAFFlib](https://github.com/xsuite/NAFFlib/blob/main/nafflib/naff.py)
  refines an FFT estimate numerically. Need uniform **derivative**
  decay for differences of two estimators also off the tori, with
  the same carriers for a measured and a trial launch.

**Decision.** Compare neighboring TB-182 filters on one normal form.
Localize the difference of their corrections on shrinking physical
balls, then apply the fixed ideal estimate and sum. Test trial centers
by finite variations and transition bounds, using TB-201's polynomial
fit on a fine polynomial mesh. Require one trial near the unknown
truth to pass, and prove correctness for every passing trial by
induction on carriers. Keep the final TB-182 phase margin on the
actual row. No new positive-measure selection or orbit experiment.

**Result and second check.** [R17a-sharp](research/R17a-sharp.md)
attains `B+O(1)` bits on the full promise on paper. A two-copy linear
ODE gives actual ideal membership for localized changes of estimates.
Malgrange gives closedness; Baire then bounds the cost by one fixed
derivative order. Using a common finite normal form makes the changes
flat on shrinking balls. Finite derivative and transition checks let
a trial without known torus data use the same estimate. Complexity
is polynomial with existential constants. The original endpoint
margin, rather than a rate for an ideal quasiperiodic signal, pays
for rounding. [Lean](scripts/contracts/SharpLabel.lean) composes
finite loss, carrier induction and nearest-bin recovery; ideal
closedness, physical bounds and algorithm costs are on paper.

## TB-201 · Fixed observations for the frequency bin

**Before implementation, 21 December 2026.** Can the scalar reader
of TB-182 use a fixed interval and polynomial work on *all* its rows?
Can a positive grid fraction attain the adjacent-label noise bound?

* [Gerbet–Röbenack §§II–III](https://stccj.ucv.ro/index.php/stccj/article/download/15/11/149)
  stabilize the two-copy Lie ideal to test distinguishability.
  [Pegasus `Rank`](https://github.com/LS-Lab/KeYmaeraX-release/blob/2753f99b53cea5f946386998a39faded05ede677/keymaerax-core/src/main/resources/Pegasus/Primitives/LZZ.m#L57-L75)
  tests next-derivative membership by polynomial reduction. The pin's
  [finite_ideal](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialSignalFinite.lean)
  and [compare_finitely](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialSignalCompare.lean)
  give uniform exact finite determination even at singular evaluations.
  Need quantitative control of the **next** derivative, inversion of
  noisy samples, and efficient continuation without a unique state.
* [Lenstra, p. 538](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1983i/art.pdf)
  prices integer linear feasibility with fixed variable count;
  [Basu Thm 2.27](https://arxiv.org/pdf/1409.1534#page=16) prices
  real polynomial decisions with fixed dimensions including bit sizes.
  Use the former on coefficients of a bounded-degree annihilator
  (compare [Kannan–Lenstra–Lovász](https://doi.org/10.1090/S0025-5718-1988-0917831-4)
  on algebraic reconstruction), the latter on bounded real states.
  Neither decides nonlinear integer launch feasibility here.
* [Petrica–Popescu Thms 2.2, 3.3 and text after Ex. 2.3](https://arxiv.org/html/2408.14616v3)
  transfer full sensitivity rank, including unknown initial states,
  to short fixed designs with local stability. R25 §2 uses a free-flight
  limit for a **centered** component plus conserved data. Need a new
  rank proof for the relative component modulo axial rotations alone;
  a local branch would not cover an arbitrary existing selection.

**Decision.** Bound the two-copy ideal coefficients on a compact box.
Absorb the finite-difference bias on secants of jets. Fit a representative
by real feasibility, recover the initial algebraic jet by height, then
choose fresh local representatives to continue only the jet out to
TB-182's polynomial dates. Separately try all three free-flight edges
and maximal differential rank for eleven samples on one chart.

**Result and second check.** [R17a-fixed](research/R17a-fixed.md)
uses a fixed stencil with `O(B)` bits on every TB-182 row. The ideal
identity gives a Lipschitz bound for jets without any rank condition.
Fixed-dimensional polynomial decisions fit noisy data and refresh
representatives; integer **linear** decisions in at most nine variables
recover the initial algebraic jet. Costs include polynomial internal
time and precision. On a new positive-fraction selection, separating
three branch pairs gives generic rank eleven modulo rotation; local
inversion and the old tube estimate attain `B+O(1)` bits. The local
rank theorem alone does not give the full-promise threshold.
[Contract](scripts/contracts/FixedLabel.lean) checks the compact-domain
sampling implication, restart budget and separated axial kernel.
Physical transfer and complexity remain on paper.

## TB-198 · From collision torsion to a zero-energy family

**Before the repair.** [Zhao §§3–7 and Appendix B](https://arxiv.org/pdf/1308.2484)
gives the regularization, quadrupole and the coplanar octupole test.
Its linear truncation loses the quadratic action term. Also, integrating
just in the outer periapse in §4.3 does not account for the other
component of the secular vector field. A positive-measure set at fixed
hierarchy need not hit a shrinking transverse strip.
[Delshams–Gutiérrez, Theorem E](https://web.mat.upc.edu/amadeu.delshams/articles/nkjde.pdf)
preserves energy, but its displayed volume estimate is in the full
domain. Instead solve for the inner action, bend the suspension energy,
use [Biasco–Chierchia, Theorem 1, (27), (35), (38)](https://arxiv.org/pdf/1612.01903)
on a block inside the crossing region and translate the extra action
back. `kam/SpatialKAM` and pin `dcfa48c` do not implement these KS
coordinates or this zero-energy transfer.

Test the local action by an independent quartic calculation on the
signed cylinder. Retain the entire slow rotor after averaging the
faster secular oscillator: an octupole divided by a small frequency
may displace the action by the width of the crossing region. Require
nonzero twist, all intersections transverse and a measure argument
on the prescribed energy, not just a surviving nearby torus. These
are existence witnesses, not inputs to the prediction algorithm.

**Result, 21 December.** [R16-close-T](research/R16-close-T.md)
identifies the area action through the rectilinear ellipse. The
signed-cylinder quartic gives the same `7/2+25/(16β²)`; the scaled
determinant tends to `−14`, not zero. The
[contract](scripts/contracts/BinaryClearance.lean) checks the pole
cancellation and limiting algebra. The paper argument retains a
rotating slow level with two simple crossings, applies the full-volume
theorem to a bent suspension inside that region and projects along
the free inner action. The chart, analytic estimates, KAM and measure
transfer are paper results. The unequal-mass octupole and dyadic
oracle restrictions remain essential to this route.

## TB-184–198 · Which conclusions survive the premise audit?

The [claim-by-claim review](research/premise-audit.md) qualifies the
results below. The two Zhao papers use **different** expansions.
[1308.5529, Appendix C](https://arxiv.org/pdf/1308.5529) does not
control the mixed Hessian term by comparing separate determinants.
R16-lunar §2 instead inverts the averaged action on a circulating patch.
[1308.2484, §6.2.2 and Appendix B](https://arxiv.org/pdf/1308.2484)
uses linear truncation near the degenerate ellipse. The nonzero
quadratic action coefficient can affect the limiting torsion there
even for unequal masses (TB-198). Before using that family, expand the
displayed quadrupole to second order at fixed positive `α−β`, invert
the mean action as in R16-lunar, then examine the one-sided limit.
That check alone cannot justify passing to the collision chart.
Pin `dcfa48c` supplies neither KAM input. Keep the two physical
premises explicit. Neither enters the planetary `inverse_grid` proof.

The [publication review at `0bcaabf`](paper/publication-review.md) compares
the candidate manuscripts, their closest precedents and proof coverage.
For slow escape it distinguishes Chazy §13 and Lévy §19 from estimates
on the actual separation of the surviving pair.

## TB-202 · Recovering the regular schedule

**Before implementation, 21 December 2026.** [R29-G §6](research/R29-G.md#6-what-remains-open)
asks for the one unmatched reference kick from a rational launch and
date, with no formula or event index.

* [Doron-Arad–Mossel v1](https://arxiv.org/pdf/2612.22767v1)
  A.8–9, (63)–(81), (90) evaluate a specified index given the
  formula. B.1, (95), (100), (108), (111), B.21 and F.2 describe
  the physical encoding and its rounding. Use these as external
  inputs, together with C.9, E.1–2 and [R29-D §2](research/R29-D.md#2-locating-the-window-without-finding-the-event)
  for the clock, and R29-G's signed estimate for prediction.
* [Karp, p. 100](https://cs.umd.edu/~gasarch/BLOGPAPERS/Karp.pdf)
  packs exact-cover incidences into radix digits. Here the digits
  are gate incidences with repeated inputs, and neither wire labels
  nor the packing scale are given separately. The pinned `dcfa48c`
  [radix proofs](foundation/three-body-lean/ThreeBody/SpaceNewtonRadixDigits.lean)
  use a supplied integer. Its [seek](foundation/three-body-lean/ThreeBody/SpatialFareySeek.lean)
  and [CPython bisect_right](https://github.com/python/cpython/blob/v3.13.0/Lib/bisect.py)
  count probes or locate an insertion point given a test or ordered
  access. None supplies the missing map from launch to that test.

Invert the launch by angular momentum, mass and polar radius.
Read the first label using `ℓ₁=2`; use the prescribed coordinate
slots in A.9 to unpack the wire columns. Determine the gate count
from the total weight, contract repeated-input negations and order
the free components by single flips at index one. Then search
the recovered chronological clock. Sharpen the error via (27)
on the inner formula and the lower shears in the false wrapper.
For the converse use the outgoing geometry of R29-F §5 at a fixed
anomaly after each regular encounter. Unlike the Boolean readout in
R29-G, subtract the recovered unmatched reference and divide by
`A₀ δ` to read a scalar first variation. No orbit experiments.

**Result.** [R29-H](research/R29-H.md) recovers the signed first
label, including enough information to evaluate the A.9 circuit on
arbitrary indices. The identity `α/(3γ)=4^(g+1)−1` gives the gate
count. Single flips sorted by label resolve the input order without
assuming a wire-number convention. Unlike forward grid access this
supplies the missing clock test from the rational launch alone.
Given the external estimates and R29-G, one projected derivative
and all-date distance prediction on the regular prefix reduce to
one another with constant bit loss in the specified range. Applying
(27) only to the inner formula and padding the R29-G chain leaves
less than `0.014n+O(√n)` bits between the sufficient and hard offsets.
[Lean](scripts/contracts/EncounterAudit.lean) checks finite steps,
including the clock ambiguity and both readouts. The inversion and
the complexity and orbital bounds are paper arguments.

## TB-200 · A hard prefix inside a false formula

**Before implementation, 21 December 2026.** Can the regular part
of [R29-F](research/R29-F.md) expose a larger response than at its
chosen cut, with no exceptional encounter?

* [Barrington, §4](https://mriedel.ece.umn.edu/wiki/images/3/3f/Barrington_Bounded-Width_Polynomial-Size_Branching_Programs_Recognize_Exactly_Those_Languages_in_NC1.pdf)
  uses commutators of permutations to compute conjunction in a word
  of length exponential in depth. [Boneh, §1](https://crypto.stanford.edu/~dabo/papers/barrington.html)
  gives two-dimensional examples over fields. These completed-word
  semantics do not quantify the size of a real intermediate signal.
* [Doron-Arad–Mossel v1](https://arxiv.org/pdf/2612.22767v1)
  (16), (23)–(36), A.3–4 give specific rational factors, indexed
  bits and upper bounds on products and defects. E.1(b) compares
  reciprocal gaps in (461). We use B.33, C.1, C.9, C.26, C.30,
  C.35, D.14, E.1–2 and F.2 as external inputs as in R29-F.
  [R29-C](research/R29-C.md) reads one completed operand. The
  [exact script](scripts/encounter_words.py) expands two short words;
  [Lean](ThreeBody/EncounterWord.lean) verifies the compiler semantics.
  Neither gives a growing lower bound at a specified cut. The pinned
  [transport tables](foundation/three-body-lean/ThreeBody/SpaceNewtonTransportTable.lean)
  compute supplied matrix products; [TB-179](ThreeBody/TidalResonance.lean)
  bounds powers in a different, nonhyperbolic regime.

Descend into the positive right operand of a conjunction with false
right child. Use a chain of true-left conjunctions to repeat a suffix
matrix with eigenvalues `2,1/2`. Check that both the seed and the
gap contrast see its expanding component. Retain the signed sum
of regular impulses in R29-F; telescope it using (16), (52) and
(461). Price the physical distance at each cut and again after
the full word cancels. No orbit experiments.

**Result.** [R29-G](research/R29-G.md) realizes both modes in the
actual 64-bit expansion. The expanding projection depends on a
quantified subformula even though the completed program is identity.
This intermediate effect is not a consequence of the completed
commutator semantics alone. The signed sum of regular impulses
telescopes up to the reciprocal and update defects. Under DAM's
estimates the paper transfer gives an adjacent-bit decision at
each of linearly many dates, saving one bit per level. At the later
R29-F probe the reference suffices on this subfamily. [Lean](scripts/contracts/EncounterAudit.lean)
checks the cut, projected growth, accumulation bound and conditional
readout. The uniform worst-date threshold on this prefix is still open.

## TB-199 · Uniform distance precision

**Before implementation, 20 December 2026.** [R29-E](research/R29-E.md)
sees a rotation on a short arc. Can another date on these same launches
expose the response at substantially lower precision, and how large is
the worst response over **all** dates?

* [Doron-Arad–Mossel v1](https://arxiv.org/pdf/2612.22767v1)
  (108)–(117), B.33 (189), C.1, C.9, C.26, C.30, C.35,
  (298)–(302), (339), D.14, E.1–2 and F.2 are external hypotheses.
  Their last selected impulse dominates a terminal phase calculation;
  it happens near half the horizon. The uniform state error (294)
  loses powers of the small geometric parameter. R29-D's all-date
  budget inherits that loss. Neither a terminal phase comparison nor
  the local cubic expansion gives the leading all-date distance error.
* [Schaub (2002), (13)–(14), (22)](https://hanspeterschaub.info/Papers/RelativeOrbit.pdf)
  relates mean and eccentric anomaly variations and the along-track
  effect of periapsis rotation. [Orekit `KeplerianOrbit`](https://github.com/CS-SI/Orekit/blob/develop/src/main/java/org/orekit/orbits/KeplerianOrbit.java)
  implements element propagation, Cartesian position and Jacobians
  numerically. These take orbital data as given. The pinned
  [radial arc](foundation/three-body-lean/ThreeBody/KeplerArc.lean)
  treats `u−sin u`; [Burrau anomaly rates](foundation/three-body-lean/ThreeBody/SpatialBurrauAnomalyMotion.lean)
  keep perturbation terms for another mass family. We need a uniform
  estimate as eccentricity tends to one and a bit algorithm from launch.

Use (189) for the eccentricity vector and angular momentum, tracking
the powers of `h` on the near grid. Combine the absolute phase estimate
of R29-E with the eccentric-anomaly derivative to separate a rotation
from changes in shape and phase. Test the regular cut before alignment
and the exceptional kick afterward at radii of order one. For a matching
predictor try a partial rotation chosen from the error allowance alone.
For the central range, test cancellation at the phase anchor in (302)
and use Schaub (22a) with a uniform error bound to retain the smaller
shape change. No trajectory experiments.

**Result.** [R29-F](research/R29-F.md) gives a conditional
worst-date precision scale for each of the three distances. The
two velocity signs reverse together, so the two orbital axes turn
in the same sense with different amplitudes. The leading phase
terms at the anchor cancel. This allows a smaller shape response
to be read in each central distance. The all-date predictor uses
the allowed error to set the correction; unlike a propagation
from supplied orbital elements, it uses only the rational launch
and query. A common date near apoapsis gives hardness within a
vanishing relative margin in tolerance. The regular-cut probe
also improves on R29-E without the exceptional impulse. The
[contracts](scripts/contracts/EncounterAudit.lean) check finite
implications; the uniform estimates use DAM on paper.

## TB-183 · One date on the incoming arc

**Before implementation, 20 December 2026.** [R29-D](research/R29-D.md)
uses three distances to eliminate the clock. Its minimum result changes
the length scale. For one sample on the original launch, use the two
coordinates in [R29-C](research/R29-C.md) and
[Doron-Arad–Mossel v1](https://arxiv.org/pdf/2612.22767v1) (100),
(187), (209), (224)–(226), (236), C.17, C.26, C.35, (339), D.14,
(444)–(445), E.1–2 and F.2 as inputs. The phase integrals control
prefixes if estimated in absolute value; their terminal readout is
at another encounter. The secant of (236) may expose a velocity
direction change much larger than the radial gap.

[Schaub, 2002](https://hanspeterschaub.info/Papers/RelativeOrbit.pdf)
maps orbital element differences to linearized relative positions at
small relative radius. Here the motions are counter-rotating and the
input is a launch, not the later elements. [Orekit](https://github.com/CS-SI/Orekit/blob/develop/src/main/java/org/orekit/propagation/events/ExtremumApproachDetector.java)
uses propagated velocities and positions. The [pinned hodograph](foundation/three-body-lean/ThreeBody/SpatialSightProjection.lean)
projects a Kepler velocity. [TB-179](ThreeBody/TidalFrame.lean)
uses signed tidal data for variations. None of those operations
alone reads the hidden perturbation from a single distance.

Test a lookback of order `h³δ` where `δ=2^(−7n)`. Anchor the
Kepler phase at the common radial direction, bound its error by
integrating (339) and C.35, and compare the incoming conic with
the two launch Kepler orbits. The leading velocity perturbation
is perpendicular to the relative motion. Keep the first tidal
term in the squared-distance difference and a remainder proportional
to the perturbation. If nonzero, tune the date to three fine error
units and compare adjacent precisions using a launch-only baseline.
No orbit experiments.

**Result under DAM v1 and the paper expansion bounds.** [R29-E](research/R29-E.md) uses a longer incoming
lookback `h³/L` up to constant factors, `L=log₂ H`, so the Taylor
terms are better separated from the error in the proxy derivative.
The missing phase bound follows by applying the absolute integral
argument of DAM D.20(a) to both bodies and using C.35. The first
visible range correction is cubic in scaled lookback. Tuning the
date gives adjacent easy and PSPACE-hard precisions for one ordinary
distance without changing the launch. Unlike a state transition
matrix from supplied elements, the cheap reference here comes
from the raw launch. [Lean](scripts/contracts/EncounterAudit.lean)
checks the finite response under expansion bounds; the physical
argument is on paper and uses DAM's external estimates.

## TB-182 · Short scalar samples for the exact bin

**Before implementation, 20 December 2026.** Can the distant queries
in [R17a-label](research/R17a-label.md) be removed, with all samples
of just the specified real component and no frequency list as input?

* [Tong–Li, Cor. 3.5](https://arxiv.org/pdf/2205.09496) give stretched
  exponential convergence of weighted averages for analytic Diophantine
  rotations. Their [frequency map Thm 1.2](https://arxiv.org/pdf/2608.02182v1)
  gives error `O(exp(−cT^(1/(τ+β))))`, `β>1`, for a weighted
  frequency estimate of an analytic quasiperiodic signal. [NAFFlib](https://github.com/xsuite/NAFFlib/blob/main/nafflib/naff.py)
  windows samples, locates an FFT peak and refines it numerically.
  Here a nearby rational orbit need not be quasiperiodic, the wanted
  line need not be globally strongest, and a half-bin error matters.
* [R17 §§2–3](paper/shared-curves.typ) give old-profile tracking,
  [R17b §§2–4](research/R17b.md) use high-order gamma integrals and a
  new graph for many tones. [R7 §1](paper/capped-date.typ) charges the
  scaled size for a launch-only query. The [pinned series](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  has a unique clock and a tail, without that short-date bit estimate.
  [SharedCurves.leakage](ThreeBody/SharedCurves.lean) controls one
  geometric sum; [RowLabel](ThreeBody/RowLabel.lean) uses dates to `H/2`.
* **Decision.** Use `B` convolved short boxes against all retained
  sidebands, one longer box for localization and a shift `S` comparable
  to the support. Test half-integer thresholds by signed rotations.
  The shift must buy back the `O(Sδ)` error of the old profile. Reject
  the argument if aliases of retained modes survive, weak lines can
  move the maximum outside the unambiguous arc, error needs `o(δ)`
  in a short sample, or the threshold search scans exponentially many
  labels. Compare two adjacent rows for a converse in the scalar oracle
  model. No orbit experiment is needed.

**Result and second check.** [R17a-short](research/R17a-short.md)
uses a window of length `34S`, `S=C₁B^(τ+1)`, and error `cS/H`.
The selected line is that of the old scaled witness, not a presumed
Fourier line of the rational solution. A mesh rate proportional to `B`
avoids aliases up to the analytic cutoff. The matched lower bound
uses two neighboring actual rows and common midpoint observations.
This sharpness concerns worst-case scalar noise, not sample count
or prediction cost from exact launch. [Lean](scripts/contracts/ShortLabel.lean)
checks the decoder from filtered bounds; the family comparison, R7
cost and physical noise threshold are paper arguments.

## TB-157 · Identifying one promised frequency row

**Before implementation, 20 December 2026.** Can the label of the
[R17a](research/R17a.md) table be decoded from a rational row with
polynomial bit work, including the cost of obtaining the probes?

* [Kimmel–Low–Yoder v3, Theorem I.1 and errata](https://arxiv.org/html/1502.02677v3)
  use perturbed sine and cosine probabilities, charging time proportional
  to the experiment index. Their errata replace the `π/(2k)` accuracy
  event with `π/(3k)` for the unwrapping analysis. [pyGSTi's
  `extract_rotation_hat`](https://github.com/pyGSTio/pyGSTi/blob/master/pygsti/extras/rpe/rpetools.py)
  unwraps estimated angles against a previous estimate. [Hassanieh et
  al., §3](https://groups.csail.mit.edu/netmit/wordpress/wp-content/themes/netmit/papers/SFFTstoc.pdf)
  use two filtered samples and phase differences to locate isolated
  coefficients of an exactly sparse transform. Here deterministic errors
  are constant relative to a visible line, not small compared to a bin.
* [R17 §§2–3](paper/shared-curves.typ) allow any fixed multiple of the
  mesh distance and charge old-phase drift. [R16d v2](research/R16d.md)
  supplies the longer **paper** query bound. Neither the
  [pinned `SpatialFormula`](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  clock and tail nor the shorter R16c Lean theorem supply that cost.
  [PairedCurves](ThreeBody/PairedCurves.lean) checks the competing arrays
  and [MatchedRates](ThreeBody/MatchedRates.lean) fits many rates;
  neither returns this row's exact two digits.
* **Decision.** Follow TB-146 comment 7095 and TB-1 attachment 1073,
  R17a-label addendum. Retain the entire mixed phase; use a dyadic
  residue induction with a separate allowance for score arithmetic.
  Snap normalized centers before the second similarity and mark one
  denominator. Failure of a window at any low digit, loss of the
  common phase across labels, insufficient inverse rounding margin,
  or needing a supplied witness, depth or enumeration would defeat the
  launch-only variant. Check the sign induction and tag arithmetic in
  Lean; no sampling experiment can establish the uniform claim.

**Result and second check.** [R17a-label](research/R17a-label.md)
uses `KP(2n+1)` predicted values and a signed margin of at least
`39|z|²/64` after both window and rotation errors. It works on the
whole low-digit range before the rectangle argument restricts it.
The modified family stays within `33δ` of the scaled witnesses.
Cubing the rounding comparisons gives a polynomial inverse on valid
tags even at ties. The cost is for exact dyadic bin recovery from
certified point queries, not accuracy of a continuous angle estimator.
[Lean](scripts/contracts/RowLabel.lean) checks the noisy recursion and
tag estimates. The R16d call bound and R17a table transfer are on
paper. No membership test or raw-coordinate lower bound follows.

## TB-181 · Recovering a gap from physical distances

**Before implementation, 20 December 2026.** [R29-C §4](research/R29-C.md)
gives the response at a specified regular encounter. Use
[Doron-Arad–Mossel v1](https://arxiv.org/pdf/2612.22767v1) B.1,
B.7–9, (122), B.33 (187), C.9 (226), (239), E.1–2 and F.2 as
external inputs. The nominal clock uncertainty `P H⁻²` exceeds the
gap scale `H^(−3+o(1))`. The authors' final distance uses a later
phase drift, not the distance at this encounter.

[NASA handbook II, App. N pp. 63–64](https://www.nasa.gov/wp-content/uploads/2026/08/ca-handbook-volume2-nasa-sp-20205011318-rev2-vol2.pdf)
projects a rectilinear encounter for collision probability given
relative state and uncertainty. [Orekit's detector](https://github.com/CS-SI/Orekit/blob/develop/src/main/java/org/orekit/propagation/events/ExtremumApproachDetector.java)
tests relative position dotted with relative velocity during propagation.
The [foundation at dcfa48c](foundation/three-body-lean/ThreeBody/SpatialRibbonMeasured.lean)
defines measurements at actual visits; [R25a](research/R25a.md)
uses a fixed stencil on separated launches. Here neither state,
event times nor a propagated trajectory are supplied.

Derivation to test: take three equally spaced dates before the
nominal alignment at a spacing slightly larger than the clock error.
Use (187b) on the incoming side and the difference of the two Kepler
accelerations to control the error in **squared** range. Fit all
three coefficients (two dates would require a sharper speed bound).
Bound interpolation error on a short interval containing the unknown
vertex and minimize there. Check that projection and rounding errors
are smaller than the R29-C signal after scaling. No orbit experiments.

Two controls using the same argument: (294) and D.14 suggest a
coarser arbitrary-date predictor using the Kepler motions started at
the given launch. For a minimum over a prescribed interval use (187b)
on both sides and align the leading distance with a dyadic by E.5
([rescaling contract](scripts/contracts/EncounterAudit.lean)).
This second observable permits an adjacent-bit test without needing
the date of the minimum.

**Result under DAM v1.** [R29-D](research/R29-D.md) uses three incoming distances
and a rational discriminant to remove both timing and speed uncertainty.
The uniform launch-based Kepler predictor works at coarser precision,
including on these dates. A rational similarity gives an adjacent-bit
transition for a physical minimum over an interval. Unlike the NASA
and Orekit procedures, the three-date decision takes only scalar
answers, with deterministic error bounds from the DAM construction.
[Lean](scripts/contracts/EncounterAudit.lean) checks the finite
implications; the dynamics and bit costs are on paper. See TB-183
for the separate conditional one-date argument.

## TB-179 · A curvature test on a bounded variation

**Before implementation, 20 December 2026.** [Duval, Gibbons and
Horváthy §5.1](https://arxiv.org/pdf/hep-th/0512188) lift the Newtonian
problem off collisions to a Ricci-flat metric. The directional Jacobi
operator still sees the potential Hessian. [Cariñena et al. §4.1](https://arxiv.org/pdf/0803.1824)
give an exact oscillator invariant given a positive auxiliary solution.
Neither supplies a short metric on the constrained normal quotient
from instantaneous scalar tidal data. The [pinned series](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
supplies physical states via a clock. [TB-125](ThreeBody/EndpointEllipse.lean)
and [cmd/ellipse](cmd/ellipse) already give an eccentric rational test
orbit and readout. [TB-151](ThreeBody/SectionClock.lean) bounds oscillator
angular speed, not near-preservation of squared length.

Test [R20d §2](research/R20d.md) on the antisymmetric vertical tilt
without fixing the spin vector. At equal scalar tide identify the
forms at times ±3/4. Compose the two resulting forward inequalities
at periapsis. Reject this obstruction if the product fails to expand
or the quotient removes the tilt. Stop at the exact two-leg test and
its signed radial correction. The two legs need not be consecutive
on any orbit; a failure would concern the metric restriction alone.

**First result.** [R20d-tide](research/R20d-tide.md) identifies the
two-dimensional quotient using energy and two Runge–Lenz rows on
the symmetric subspace, without fixing the spin. [Lean](ThreeBody/TidalTilt.lean)
checks the physical oscillator, a uniform loss over every subdivision
for scalar-tide-only forms and an exact invariant using signed radial
speed. This recovers the classical invariant with a locally available
radius. Unlike a growing Euler mode the true response is bounded.
The quotient and the comparison to the R20d budget are on paper.
No improvement in general prediction cost follows.

**Second test, before formalization.** [Chenciner–Féjoz–Montgomery
§4.2](https://www.ceremade.dauphine.fr/~fejoz/Articles/rotatingEights.pdf)
use commuting momenta and Jordan blocks for the periodic eight.
[Fontich–de la Llave–Sire (45–48)](https://arxiv.org/pdf/0903.0311)
complete an isotropic frame for torus transport. [R20d §6](research/R20d.md)
already handles an analytic isometric flag. The [pinned angular
identity](foundation/three-body-lean/ThreeBody/SpatialReserve.lean),
[ShapeDrift](ThreeBody/ShapeDrift.lean) rows and [one-return
checker](cmd/eulercheck/README.md) concern respectively spin, shape
and a particular vertical mode. [R16-tilt](research/R16-tilt.md)
uses return calculations and twist near the eight.

Try the two actual horizontal position/velocity rows `F` as vertical
solutions for any compact planar carrier, without a return assumption.
Split in `[F,JF]`, use the conserved pairings and price the defect
`FᵀJF` for spin of order `1/N`. Check recovery from three labelled
tidal blocks and signed derivatives. Reject any estimate dividing by
triangle area, using long transport as input, or controlling only rigid
tilts. Stop at the one-step vertical test; the planar block is separate.

**Result and recheck.** [R20d-frame](research/R20d-frame.md) gives
the four-dimensional vertical bound for arbitrary dates at zero
spin, or `64 C max(1,|T|) |j| ≤ 1` with a uniform frame margin.
The [Chenciner–Montgomery eight](https://arxiv.org/pdf/math/0011268)
supplies a changing-shape example through repeated alignments.
The zero-spin mechanism is the known isometric flag, here expressed
by local phase columns. The nonzero-spin calculation bounds its
defect. The three labelled tides and signed rates themselves recover
the centered state up to inversion, so their availability at the
target cannot be assumed. [Lean](ThreeBody/TidalFrame.lean) checks
the dyad reduction, frame algebra, pairing derivative and one-step
estimate. The physical identification and analytic budgets are on
paper. This removes the vertical metric hypothesis in the stated
regime, not the planar one or the carrier search.

**Third test, before formalization.** [Chenciner–Féjoz–Montgomery](https://www.ceremade.dauphine.fr/~fejoz/Articles/rotatingEights.pdf)
derive the planar Hénon branch with a numerical nondegeneracy input.
[Maissouradze Thm 7, Table 3 and §§12.2–4](https://arxiv.org/pdf/2612.29181)
give a computer-assisted analytic branch at fixed period, angular
momentum slopes per radian and the zero-spin return shear. The
response programs use a short transition; symmetry gives the exact
mixed zeros. [R16-tilt §5](research/R16-tilt.md) already derives
ellipticity at pole 3. [PaperLib Floquet](research/proof-reuse.md)
and [cmd/eulercheck](cmd/eulercheck) address iterates given a
return or enclosure. The pin's angular conservation and spatial
series do not provide a well-scaled quadratic form at a Jordan limit.

Use a single bounded labelled return `M` starting at the current
phase. Try `−Ω(x,Mx)+32|Wx|²` as a conserved charge controlling the
complementary pair, then add the short tilt readout at date scale.
Check the sign of the co-rotation, degeneracy at zero spin and
access to the period without a future-state oracle. Stop at the
bounded-period implication and its planar eight application.

**Result.** [R20d-cycle](research/R20d-cycle.md) uses the one-period
form at the current phase. Co-rotation is by the **negative** angle.
The inverse horizontal slopes and the normal slope give strict slack
for the residual pair, uniformly through zero spin. This goes beyond
R16-tilt's spectral sign by constructing a conserved expression and
a uniformly scaled date metric. [Lean](ThreeBody/TidalCycle.lean)
checks the linear implication. The orbit is Maissouradze's external
input; the application and local period refinement are on paper.
It costs a bounded solve per probe, not the intervening revolutions.
Neither poles on other branches nor a nonperiodic flow are inferred
from this test.

**Fourth test, before implementation.** Can the response stay bounded
on positive planar volume with no relative period? [R16-eight §§2–5](research/R16-eight.md)
left vertical probes open. [R16-tilt §§2–5](research/R16-tilt.md)
matches [Kapela–Simó §5.2](https://arxiv.org/pdf/1105.3235) and the
CAPD archive to [Maissouradze §§12–12.4](https://arxiv.org/pdf/2612.29181),
and gives the weighted return. Its spatial tori use an annulus away
from the planar pole. One cannot set the last polar action to zero
in its torus theorem.

* [Figueras–Haro–Luque Thm 2.5, Lemmas 2.8–10](https://arxiv.org/pdf/1601.00084)
  give the fixed-frequency Lagrangian step for exact maps and a
  Fourier validation method, not control of the transverse pair.
  [Caracciolo–Figueras–Haro §§2–3](https://arxiv.org/pdf/2405.06432)
  adjust parameters to fix elliptic frequencies in a Hamiltonian
  flow algorithm. Here we need convergence and measure for a map
  on a family of Newtonian levels, with **map** divisors.
* The [pinned angular identity](foundation/three-body-lean/ThreeBody/SpatialReserve.lean),
  [EightTilt](ThreeBody/EightTilt.lean), [EightSuspension](ThreeBody/EightSuspension.lean)
  and [DateMetric](ThreeBody/DateMetric.lean) supply conservation,
  finite signs, suspension and conditional tests. They do not give a
  reducible normal pair on the planar Cantor set.

Use reflection at pole 3 and scale `j=ρu` with **independent** `u`.
On a single fixed iterate seek the model frequencies `tAI,tνu`.
Solve first for the planar torus at fixed shape frequencies, then
use `u` to cancel the mean rotation error. Check the doubled normal
divisors, Lipschitz losses, descent and spatial probe cost. Stop at
the nonperiodic implication; no product growing with the query date.

**Result and comparison.** [R20d-torus](research/R20d-torus.md)
uses the reflection-fixed pole, not a limiting spatial annulus.
The planar Newton solve leaves spin free. The elliptic solve uses
that parameter for the diagonal mean and divides the other two
entries at **twice** the target angle. Fixed map divisors give a
Lipschitz family on a positive-measure set. A corrected roof clock
yields bounded complex vertical transport, hence spatial probes by
[R16c](research/R16c.md) even around these planar carriers. The
finite [Lean reductions](ThreeBody/TidalTorus.lean) do not prove
the analytic iteration, physical identification or costs. The
correction is an existence witness, not a local jet formula.

**Fifth test, before implementation.** Keep the Diophantine base in
[R20d-torus §2](research/R20d-torus.md), but allow every spin in its
interior band. Can one remove all *normal* divisor tests?

* [Avila–Jitomirskaya Thm 6.3](https://arxiv.org/pdf/0805.1761)
  gives a real polynomial estimate for Schrödinger matrices.
  [Ge–You–Zhou v2 Prop. 3.2, (3.4)–(3.9) and §4](https://arxiv.org/pdf/2407.05490v2)
  gives analytic changes on adjacent scales for near-constant
  `SL(2,ℝ)` maps over a Diophantine translation. Our [date metric
  §8](paper/date-metric.pdf) used weaker bounds for polynomial
  growth. Try to keep the small off-diagonal in (3.4) when bounding
  powers, interpolate the conjugacies, and pay for errors with (3.5).
  The goal is linear growth on a **fixed** strip outside uniform
  hyperbolicity, including the finite-resonance alternative.
* [Leguil–You–Zhao–Zhou Thm 3.2, Remark 3.1](https://arxiv.org/pdf/1712.04700)
  gives the parabolic reduction at exact resonances without uniform
  hyperbolicity. Check actual levels by a monotone spin sweep.
  [Figueras–Puig §2](https://arxiv.org/pdf/2410.18536) validate
  hyperbolicity for a particular spectral problem. [Eulercheck](cmd/eulercheck)
  encloses a periodic instability, not this quasiperiodic derivative.
  [LaunchRows](ThreeBody/LaunchRows.lean), [DateMetric](ThreeBody/DateMetric.lean)
  and the pin's angular identity give cone, discount and conservation
  tools, not a growth bound for the intervening scales.

Stop at the dichotomy and the resulting cost on the R16-tilt paper
inputs. Do not assume a gap opens or supply products as query data.

**Result and recheck.** [R20d-resonance](research/R20d-resonance.md)
keeps (3.4) in the triangular power bound via the large singular
value. On a narrower fixed strip (3.6)–(3.8) pay for both frames
and (3.5) pays for all intervening errors. This sharpens the §8
polynomial argument to at most linear under the stronger inputs.
The physical application retains the base divisors and the paper
premises of R20d-torus §§1–2. Uniform hyperbolicity forbids this
metric; outside it the discounted integral is a proof witness.
The monotone spin parameter and the LYZZ **map** theorem yield
bounded singleton resonances or linear growth at the ends of an
instability interval, without establishing that one opens. The
[Lean checks](ThreeBody/TidalResonance.lean) concern the finite
estimates, not the external reductions or the physical dichotomy.

**Sixth test, before implementation.** Which instability intervals
can actually open? [Maissouradze (5)](https://arxiv.org/pdf/2612.29181)
gives a labelled permutation after one third-period. Try the
corresponding local return with inverse permutation as an exact
root; use intersection of cohomologous Lagrangian graphs to show
it preserves the iterate torus. Test the unstable-line degree before
counting labels. [LYZZ Thm 3.2 and §6](https://arxiv.org/pdf/1712.04700)
control parabolic reductions and Schrödinger gaps. Instead compare
angular displacements in one frozen edge frame using the monotone
Newtonian spin. [Kapela–Simó](https://arxiv.org/pdf/1105.3235)
explain finite nonresonant normalization for symplectic maps.
Use the [CAPD archive](https://ww2.ii.uj.edu.pl/~kapela/papers/KAM/KAMstability.tar.gz)
`result/eight.tex` eigenvalue boxes for the matched orbit; check
the extension with body spin before applying the parameter theorem.
Neither the pinned angular identity nor EightTilt or TidalResonance
checks higher divisors, primitive labels or opening.

Bounded arithmetic check: seek two independent integer relations
approximating the two fast turns simultaneously, denominators at
most 200000. Stop at a pair excluding every nonzero resonance of
length at most 67, or at the cap. Require interval slack and an
integer kernel check. No motion or gap simulation.

**Result and recheck.** [R20d-gap](research/R20d-gap.md) uses
the third circuit with inverse permutation; the sixth-circuit
reflection changes the spin. Exact graph intersection forces the
short map to act on the same torus. Only a `1/(3N)` fraction of
long resonant labels passes the short congruence in density.
The arithmetic search stopped at denominators 832 and 4985.
[Lean](ThreeBody/TidalGap.lean) checks from the four CAPD boxes
that no nonzero fast index through length 67 resonates. The
weighted expansion then has order `ρ^33` remainder per full circuit
on paper. Comparing the corrected model angle and separately using
the LYZZ shear with a frozen frame gives a total scaled width
`O(ρ^32 (1+log(1/ρ))²)` along the selected sequence for fixed
Diophantine base. Neither this estimate nor the external archive
establishes that a surviving interval has positive length.

**Seventh test, before implementation.** Is there a convergent test
for simultaneous cancellation on a spin window? [Avila–Krikorian
Thm 2.1, §§2.2–2.3, 2.9](https://arxiv.org/pdf/1310.0703) give a
continuous rotation gauge analytic in a monotone parameter on an
open zero-exponent interval, and disk contraction off the real axis.
The [Herman–Avila–Bochi formula, Thm 2 here](https://arxiv.org/pdf/1004.4800)
averages a full rotation twist of a fixed cocycle, not the changing
Newtonian family. [Figueras–Puig Thm 2.1](https://arxiv.org/pdf/2410.18536)
validates a candidate hyperbolic frame at a given parameter.
[TidalTorus](ThreeBody/TidalTorus.lean) divides at good frequencies;
the pin `dcfa48c` supplies angular conservation and Mathlib supplies
maximum modulus and contraction estimates, not an all-label test.

Try the third return itself. Straighten two good endpoints, subtract
each resonant Fourier value before division on a complex spin disk,
and bound the inverse by endpoint cancellation on its boundary.
Check necessity by analytic continuation in spin. Seek an error
bound for testing nonvanishing, without numerical orbit screening
or assuming the existence of a gap.

**Refinement before the length test.** AK Lemma 2.6(2), Prop 2.12
and §2.9 also control boundary agreement almost everywhere where
the exponent vanishes. Verify their circular-parameter hypotheses
by a smooth extension. Use the same division directly on the circle,
without subtraction, to compute negative Laurent coefficients. Try
to bound those by the length of the real unstable set via the jump
across the diameter, and fill the disk if they all vanish.

**Result and recheck.** [R20d-window](research/R20d-window.md)
normalizes the third return and interpolates the two endpoint frames.
Their short translation differences cost `O(ρ^32/M)`, retaining
the small short angle scale. Endpoint zeros bound division on the
spin circle uniformly in the label. The inverse problem on that
circle contracts by `O(ρ^32)`. AK Prop 2.12 and Lemma 2.6 apply
after a smooth monotone extension around a turn. Their almost
everywhere agreement at zero exponent supports a lower bound on
total instability length by any negative Laurent coefficient.
Conversely, if all vanish, the disk fills and the vertical response
is bounded on the window. The geometric tail and finite mode
cutoff concern given analytic return data. [Lean](ThreeBody/TidalWindow.lean)
checks the division and finite detection implications; the jump
argument and physical transfer are on paper. No nonzero Newtonian
coefficient has been certified.

**Eighth test, before implementation.** Can the Newtonian reverser
remove the unknown jump magnitude? [Maissouradze (5)](https://arxiv.org/pdf/2612.29181)
and [Chenciner–Féjoz–Montgomery §§3–4](https://www.ceremade.dauphine.fr/~fejoz/Articles/rotatingEights.pdf)
give the isosceles reversal and the spin action on the reference
orbit. Establish its action on the nonperiodic graphs and check
that adapting the odd frame retains the short angle scale.
[AK Prop 2.12 and Lemma 2.6](https://arxiv.org/pdf/1310.0703) give
agreement almost everywhere, not necessarily at a symmetric launch.
Try bounded radial regularization before selecting the phase.
[Poltoratski–Remling §2](https://arxiv.org/pdf/0805.4439) use the
imaginary part of a logarithm to encode reflectionless sets for
Herglotz functions. Here test for a jump of exactly `±iπ` in each
gap, then apply Mathlib's `AddCircle` Parseval theorem on the
spin interval and price the discarded modes. Neither the pin
`dcfa48c` nor TidalWindow gives a fixed-phase width identity.
Stop at a two-sided test if no positive width follows; no orbit
sampling.

**Result and recheck.** [R20d-mirror](research/R20d-mirror.md)
uses the spin-preserving reversal on the same torus. Averaging
the odd frame retains the short-step error by an exact transport
identity. Apply the AK agreement to bounded regularizations first;
the integrated identity extends by continuity to the four fixed
phases. There the two gap lines are distinct conjugates. The
logarithmic jump divided by `πi` is a signed indicator, so interval
Parseval gives the entire unstable length. The four phases also
separate degree parity. [Lean](ThreeBody/TidalMirror.lean) checks
the frame identity, jump, parity sign, Parseval application and
truncation inequality. The Newtonian and boundary arguments remain
on paper. An explicit matrix family satisfies the reversal and
opens any chosen surviving label; this refutes a symmetry-only
collapse argument, not collapse for the actual Newtonian return.

## TB-176 · Polynomial amplitudes through resonances

**Before implementation, 20 December 2026.** Can [R17-cell §6](research/R17-cell.md#6-joint-selection-and-proof-boundary)
produce one polynomial list at each accuracy, with the same five phase
laws before all addresses and no test of a specialized rate? Can it
supply the [R25a](research/R25a.md) scalar windows on the same cells?

* [Taylor–Fourier (12)–(14), §5.2](https://arxiv.org/pdf/2406.03124)
  iterates primitives with given nonresonant generators.
  [TaylorFourier.jl, `integrate!`](https://github.com/jmakazaga/Taylor-Fourier/blob/main/code/TaylorFourier.jl)
  separates the constant and divides by `ikω`. Even one separate
  coefficient can have a pole when the integrated value is regular.
  [CellSpectrum.primitive_eq and crossing](ThreeBody/CellSpectrum.lean)
  check that value at a given rate. The [pinned spatial formula](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  gives an exact clock inverse from launch, not an offset-polynomial
  phase representation.
* [Bounemoura–Farré Thm 1](https://arxiv.org/pdf/2105.01297) supplies
  the nearby normal form in the R17-cell existence proof. A Diophantine
  reference does not by itself test a learned record. Use [Lenstra,
  pp. 538–539](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1983i/art.pdf)
  for fixed-variable integer linear feasibility in the five *label*
  coordinates to check a finite gap box in polynomial bit time.

**Decision and attempted falsification.** Strengthen seed acceptance
before the first hit. At low correction orders expand only the reciprocals
in the offset perturbation, leaving all phase factors untouched. At high
orders the horizon is bounded by a fixed power of the order. Use entire
primitives relative to the outgoing phase, without a frequency division.
Use one auxiliary series degree across a whole correction so that nested
primitives cannot multiply truncation degrees. Check the time degree,
denominators, total majorant, failed trials and a possible bad earlier
seed. Expanding all phases at coarse precision, assuming all rational
rates nonresonant, or using separate positive fractions would fail.

**Conditional on the R17-cell seed.** [R17-cell-A](research/R17-cell-amplitudes.md)
gives a paper construction for uniform error on the whole cell, not
polynomial identities for the old exact divided coefficients. The
integer test has five variables and ten cases, independent of the
size of the label box. The large-order rule retains the incoming
phase, even at a zero; its exponential mass costs only polynomially
many **bits** because that rule starts above the tested cutoff.
The [contract](scripts/contracts/PhaseAmplitude.lean) checks the two
primitive estimates, the budget switch and the shared tail implication.
The scalar decoder uses the good seed's all-phase comparison for
the longer tube, not an extrapolation of inverse-mesh tracking.
The short-window construction still uses other components.

## TB-171 · The spatial pair near the eight

**Before implementation, 20 December 2026.** Does the fixed-energy
return twist in three actions at small nonzero spin?

* [Chenciner–Féjoz–Montgomery §§4.3–4](https://www.ceremade.dauphine.fr/~fejoz/Articles/rotatingEights.pdf)
  describe the neutral blocks and the two spatial reflections.
  [Maissouradze Thms 2, 5, 7, §§7, 12](https://arxiv.org/pdf/2612.29181)
  gives a shooting root, angular momentum per radian **per period**
  and the vanishing mixed energy pairings. The [return code](https://arxiv.org/src/2612.29181v1/anc/response/returnmap.py)
  checks a rank-eight minor and intervals on the diagonal; consistency
  and the exact mixed zeros use the proof. Neither a Morse count nor
  the existence of three branches is a three-action twist test.
* [Kapela–Simó §§3, 5.2–3](https://arxiv.org/pdf/1105.3235) and the
  [CAPD archive](https://ww2.ii.uj.edu.pl/~kapela/papers/KAM/KAMstability.tar.gz)
  give the planar rank test. Use `BasicEightMap`'s positive section,
  `data/eight.txt`'s energy and `result/eight.txt`'s parallel enclosures.
  See [TB-150](#tb-150--from-the-figure-eight-to-physical-launch-volume)
  on eigenvector normalization. Check the orbit identification by
  interval Taylor bounds on one twelfth and the contraction matrix
  in `response.cpp` (§7.1). Limit this check to four point residuals;
  stop if a tube, contraction domain or final box inclusion fails.
* [Ding–Shang Theorem 4.1](https://arxiv.org/pdf/1805.03425) needs
  fixed analytic domains and quantitative nondegeneracy. The existing
  [suspension contract](scripts/contracts/EightSuspension.lean)
  uses two return angles and eight launch coordinates; the
  [pin](foundation/three-body-lean/ThreeBody/SpatialFormula.lean) gives
  an ordinary clock readout without these volume or cost bounds.

**Decision.** Give body momentum weight two on the full section.
Test whether the two symmetries remove mixed action terms, then
scale spin and fast actions together. Compare a recurrent iterate
with the Euler top and planar twist on a fixed annulus. A surviving
coupling, singular twist, lost exactness or nonliftable angle would
invalidate this route. No stability conclusion from simulations.

**Conditional on Maissouradze and Kapela–Simó.** [R16-tilt](research/R16-tilt.md) derives the spatial
extension on paper. The [interval certificate](scripts/eight_match.py)
puts all twelve shooting coordinates strictly in the archived boxes
after scaling, reversal and relabelling, using M's contraction estimate.
The zero mixed energy entry preserves the rotational shear at fixed
energy. The plane and sixth-period symmetries kill the mixed terms
in the resonant projection. On the scaled sphere the Euler-top
twist is minus half the sum of the two transverse reciprocal
differences. Use the in-plane elliptic axis 2. A recurrent iterate
keeps the map theorem on fixed domains. The [contract](scripts/contracts/EightSuspension.lean)
checks finite implications and the new dimensions; the chart,
normalization, KAM, physical estimates and cost are paper arguments.

## TB-173 · One spectrum for a whole launch cell

**Before implementation, 20 December 2026.** Can a common record
learn the frequencies *as functions of launch* through `H=2^(2B)`?

* [Chierchia–Pinzari Thm 11.2](https://www.mat.uniroma3.it/users/chierchia/REPRINTS/Invent11.pdf)
  gives a positive-measure family of five-dimensional analytic
  translations for two planets on leaves, suspended in the passive
  pair. [Bounemoura–Farré Thm 1 (3.1–3.3)](https://arxiv.org/pdf/2105.01297)
  gives a symplectic change on a fixed angle strip and shrinking action
  ball with exponentially small remainder. Neither supplies the chart
  to a rational-input program. Use [R16d](research/R16d.md) at radius
  `N^(-1/2)`, `N=2^B`, retaining a growing **unwound** offset disk.
* [TaylorFourier.jl](https://github.com/jmakazaga/Taylor-Fourier/blob/main/code/TaylorFourier.jl)
  takes `omega` in `PeriodicODEProblem`, uses floating FFT interpolation
  and divides by multiples of that frequency in `integrate!`. See the
  [TB-160 comparison](#tb-160--refine-a-single-coarse-spectrum).
  [R17b](research/R17b.md) and [R17c](research/R17c.md) learn individual
  lists; even accurate independent lists can use incompatible labels.
  The [pin](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  gives a launch series with a clock, not a uniform short cell seed.
* [CellDegree](scripts/contracts/CellDegree.lean) forces linear degree in
  `N` at our target date on selected cells. [Spectrum](scripts/contracts/Spectrum.lean)
  checks weighted tone recovery and refinement given operator tests.
  **Decision:** retain five strong lines across a fixed tensor stencil,
  decode weak tones at predicted centers, interpolate before winding
  and differentiate the resulting seed to obtain the frame. Test
  defects at formal labels and recover the inverse test by transporting
  the pairing from time zero. Check loss of labels at amplitude zeros,
  action shear, products at unrelated phases, exact resonances in
  refinement, and selection on the *same* cells as the degree bound.

**Readout contract.** In Mathlib v4.36.0,
[`integral_exp_mul_complex`](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean)
requires a nonzero divisor and treats degree zero. Check the two
branches of R17c §3 for every time degree by differentiating the
recursion and applying `intervalIntegral.integral_eq_sub_of_hasDerivAt`.
Bound the difference from the zero branch inside the integral using
`Real.norm_exp_I_mul_ofReal_sub_one_le`; this requires no gap.

**Conditional on the chart, normal form and paid seed search.**
[R17-cell](research/R17-cell.md) gives a paper construction
through `N²` with one precision-independent seed, using the physical
five-tori of [R16-kam](research/R16-kam.md) and the [R16d](research/R16d.md)
spin section. The five visible rows need only be independent, not a
unimodular basis. The forward and adjoint defects control the inverse
even though the passive extension need not be symplectic. R17c's
primitive divisions are specialized at rational addresses; for oracles
reserve half the launch tolerance and compare two contractions with
the *same* rounded seed. The TB-159 degree obstruction remains on
these cells. Lean checks [four reductions](scripts/contracts/Spectrum.lean),
not the grid or bit theorem. The high-order readout still branches
on zero rates; it is not a list of polynomial amplitudes at all orders.

## TB-174 · Fixed samples of one light body

**Before implementation, 20 December 2026.** Can one fixed rational
stencil of a centered component, with energy and spin, replace the
18-output query on a common positive fraction through inverse-mesh time?

* [Hong–Ovchinnikov–Pogudin–Yap Thm 3.16](https://arxiv.org/pdf/1801.08112)
  uses dominance and a generic fiber of truncated Taylor data for
  rational models. [StructuralIdentifiability.jl](https://github.com/SciML/StructuralIdentifiability.jl/blob/master/README.md)
  tests generic identifiability and computes identifiable functions.
  Neither supplies a noisy all-phase inverse on the positive reciprocal
  graph. [R25 §§7–9](research/R25.md#7-a-reflection-cannot-hide-in-the-scalar-observation)
  supplies a rational readout on paper for unequal hidden masses;
  [ScalarJet](ThreeBody/ScalarJet.lean) checks parts of its argument,
  not the degree theorem. [Binyamini Cor. 1](https://arxiv.org/pdf/1406.1858)
  bounds finite vanishing order at nonsingular points of polynomial
  fields. Neither that bound nor the [ideal test](research/R20a-jet.md#2-a-stopping-test-using-two-linear-solves)
  gives a lower bound on a nonzero coefficient.
* [Delay embedding of periodic orbits, Thms 8,14–15](https://arxiv.org/pdf/1710.00128)
  allows perturbing signals or fields on periodic orbits. We must fix
  Newton's field, sensor and spacing and invert across different orbits.
  The [pin, SpatialFormula](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  goes from full launch to a clock and state. [R16-cell-scale §§2,4](research/R16-cell-scale.md)
  supplies real rephasing and paid signed predictions from launch;
  [R16d](research/R16d.md) uses additional normal-form estimates for
  longer dates. Use only the inverse-mesh scale.

**Decision and countertests.** Analyticity and minimality give a short
forward shift with nonzero denominator from every reference phase.
Compactness gives finitely many rational shifts. Align them on a finer
mesh and maximize the absolute denominator on noisy forward differences.
Correct their bias by subtracting the candidate's own difference error
before each rational inversion. Its Lipschitz constant must tend to
zero, not just its size. Check the seed, rounding, branch choice and
local backward flight. Axial rotations and the zero-axial-spin reflection
can persist forever; remove null sets **before** selecting the grid.
Any loss of uniform margin, growing guard bits or supplied good phase
would break the reduction. No numerical test.

**Result and second check.** [R25a](research/R25a.md) gives the
promise reduction assuming R25's paper inverse (TB-177), energy, spin
and scalar replies within `2^−(p+C)`. The noisy proxy
chooses a shift; applying the mean value theorem to a *difference* of
two signals makes the correction contract even below the fixed bias.
The [contract](scripts/contracts/ScalarSamples.lean) checks the analytic
cover and sample-to-error estimates with explicit local hypotheses.
Real rephasing is used before counting cells, so there is no intersection
of independently positive fractions. The polynomial charge includes the
fixed calls when implemented by R16-cell-scale. The scalar data themselves
do not establish ordinary existence. Neither generic identifiability nor
periodic delay embedding alone supplies those guarantees.

## TB-178 · Schedule or accumulated response?

**Before implementation, 20 December 2026.** [R29-C](research/R29.md#5-interpretation-and-a-joint-paper)
asks for a stable rank test on normalized gaps after reindexing by
encounter. Take [Doron-Arad–Mossel v1](https://arxiv.org/pdf/2612.22767v1)
A.1, A.3, (52)–(61) and E.1 as external results. They bound the error
and provide a bit and grid index in polynomial time. They do not charge
for answering a normalized gap query by random access to a bit.
[Andersson–Carlsson §§2,5–6](https://arxiv.org/html/1705.07892v2)
factor structured sums on supplied samples. [R21](research/R21.md)
and [R29](research/R29.md) use physical dates. The [foundation](foundation/three-body-lean/docs/Prediction.md)
distinguishes uniform prediction from a fixed input. `ShiftWidth`
and Mathlib supply a dominance argument; [EncounterWord](ThreeBody/EncounterWord.lean)
supplies the shear identities.

Test `F∨Φ` with a long, always false left operand. Subtract two
windows in the commutator with matched flanks and different centers.
For cumulative computation use the first ordinary kick of `F` after
the right operand: the preceding inverse commutator has identity
derivative. Compare the precision needed for this displacement with
the cost of predicting the unperturbed schedule. No orbit experiments.

**Result under DAM v1.** [R29-C](research/R29-C.md) finds a robust identity minor
at `p=n` even though all normalized gaps are cheap at that precision.
For one specified interior gap of the same wrapped family a rational
midpoint suffices at `7n−1`, but at `7n` every valid answer recovers
the truth bit. Easy subformula evaluation suffices for all indices at
the finer request by skipping complete children. These conclusions
use DAM's physical estimates. [Lean](scripts/contracts/EncounterAudit.lean)
checks the two-window test, compiler cut and conditional threshold.
Neither the index nor the auxiliary Kepler alignment is a prescribed
rational date. R29-D asks for a local physical readout.

## TB-175 · Checking the hardness construction

**Before implementation, 20 December 2026.** [Doron-Arad–Mossel
v1](https://arxiv.org/pdf/2612.22767v1) pp. 3, 9–12, A.1–A.5, E and
F.2–3. The authors report Lean verification on pp. 1 and 12. The
[v1 source](https://arxiv.org/src/2612.22767v1) contains TeX and
metadata. No corresponding Lean files located in it or via GitHub
and web searches. [Lax434930](https://github.com/EdouardBonnet/classical-complexity/blob/main/concepts/Lax434930/PolynomialSpace.lean)
defines PSPACE via deterministic work space; neither it nor the
foundation pin above supplies this reduction. `ThreeBody.Solves`,
[Newton](scripts/contracts/Newton.lean) and `PhaseDrift.similarity_on`
cover ordinary dynamics and a fixed-mass similarity. TB-108 and TB-169
check output operations, not the truth-to-distance implication.

Check `∀X₀ X₀` and `∃X₀ X₀`. Reconstruct the actual 64-bit
substitutions of A.3 and test the products in encounter order, including
inverses. Prove the Boolean compiler identity by structural induction;
use exact prefix bounds to control the nonlinear remainder in (52)
and then check the conditional readout. Wrong products, excessive
growth, undefined updates or failure to separate the output intervals
would invalidate the corresponding check. Stop after the two words.
The asymptotic `n₀≥3120` is not a concrete cutoff for the physical
theorem. No sampling of trajectories. As an independent check of the
linearization, use [GMP directed integer division](https://gmplib.org/manual/Integer-Division.html)
and integer square roots to enclose the original reciprocal recurrence
on these same two words. At `n=16384` even interval widening by a
factor below 4 per kick can fit the `2n` spare bits (use the actual
component bounds). Check the signed bands with the full allowed
per-step errors. Stop at a failed domain, rounding or band check.

**Result.** [Two worked examples](research/TB-175.md) pass the exact
prefix and nonlinear interval checks. [Lean](scripts/contracts/EncounterAudit.lean)
checks the arbitrary-formula shear identity, example lengths, abstract
error accumulation, Newtonian scaling and the final threshold implication.
The examples do not establish that the rational launches realize the
allowed errors, or prove (477). Treat hardness as an external dependency.

## TB-169 · Reusing one orbit across time shifts

**Before implementation, 20 December 2026.** Can one distinguish the
two families on the same labelled distance, independently of the cost
of a particular algorithm?

* [Doron-Arad–Mossel v1](https://arxiv.org/pdf/2612.22767v1), Def. 1,
  Thm 1, Lemma 1.3, F.2–F.5: varying planar rational instances, ordinary
  through readout. The fixed-date gap uses a computed dyadic threshold;
  their sampler is a separate conditional result. For the actual orbit
  use (92)–(95), (107), (119), (224), (298), (449), Lemma E.2 and
  (486), not a symbolic encounter or a presumed Lyapunov exponent.
* [TB-158](research/R16-cell-scale.md), [VerifiedGrid](scripts/contracts/VerifiedGrid.lean)
  and the local TB-166 `Review.Paper.checked` supplement at base
  `ebc26afc` distinguish depth cost from actual input length.
  [TB-108](ThreeBody/EndpointDistanceGap.lean) decides a gap, not a
  rational distance approximation. [BlockRoot](ThreeBody/BlockRoot.lean)
  implements the integer root. [R16-learn](research/R16-learn.md)
  charges trials; `Setup.Data.Analytic` shares a polynomial across
  starts, and `Cell.Expansion.tail` holds for **every** order.
  [SpatialFormula](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  at `dcfa48c` gives an exact clock, and
  [draft AL](foundation/three-body-lean/docs/drafts/intrinsic_length.md)
  charges intrinsic duration on compact mass ranges. Neither gives this
  uniform date-bit test.
* [Andersson–Carlsson §§2,5–6](https://arxiv.org/html/1705.07892v2)
  factor sampled exponential sums and recover modes from supplied
  noiseless data. [R21 §§4–5](research/R21.md) uses squared gaps and
  precision depending on rank. [R17](research/R17.md) shares curves
  across launches; [TB-159](research/R16-cell-degree.md) varies launch
  within a cell. Here both axes are times on **one** orbit. Mathlib
  supplies the strict diagonal dominance and matrix rank lemmas.
* For the control family, [Pouly Thm 7](https://arxiv.org/pdf/1608.00135)
  charges the integral of the coefficient sum times the capped state
  norm to the field degree, not its logarithm. A small physical interval
  alone does not control the reciprocal lift. Use a hyperbolic-sine
  clock and scale only the approaching relative vector; bound the
  transformed coefficients, state, duration and oracle costs separately.

**Decision and falsifiers.** Extend the mesh factorization to fractional
dates by splitting the start fraction before adding a delay; derive a
geometric tail by subtracting consecutive endpoint sums. Use the cubic
lifted readout, not rank preservation under square root. At the first
proxy crossing compare the actual distance with a rounded V, then take
second column differences. Require polynomial-bit rational dates and
accuracy after physical scaling, and challenge necessity on a weak
flyby with the very same masses. Check the binary scalar decoder and
the robust finite-width implication independently. A carry-dependent
choice of start features, an unpriced threshold, or ordinary motion
only at sample points would break the argument. No simulations.

**Result.** [R29](research/R29.md) gives polynomial shift width on
the inverse-mesh rows and, assuming DAM v1 and the physical reduction,
exponential width at linear precision on
every sufficiently large F.2 launch. This contradicts polynomial
`Uniform.Horizon` budgets there, independently of `P` versus `PSPACE`.
The same masses admit a fast, bounded-variation flyby with exponential
width in physical time but polynomial width after a clock change.
The [Lean contract](scripts/contracts/ShiftWidth.lean) checks binary
readout and the finite width implication. The continuous bridge, DAM
estimates and transformed IVP argument are paper dependencies. Rechecked
[Chierchia–Pinzari Thm 11.2](https://www.mat.uniroma3.it/users/chierchia/REPRINTS/Invent11.pdf)
and [Vasiliev–Pavlov](https://arxiv.org/pdf/1704.08762): neither real
torus volume nor hardness with oracle initial values resolves the
rational comparison. The first pass tests representation, not logical
depth. R29-C asks for an encounter-indexed comparison.

## TB-155 · Mixed gates at planetary mass ratios

**Before implementation, 20 December 2026.** Does [R28](research/R28.md)
hold pointwise for the actual algebraic masses of the verified fast
rows? [R28-grid](research/R28-grid.md) needs this for regular germs;
the stronger test allows the same Laurent class as R28.

* [Grotta-Ragazzo–Liu–Salomão §5](https://arxiv.org/pdf/2503.03226#page=31)
  reduce at fixed spin, scale energy and coordinates, and give the
  general mass quartic in (5.1),(5.6) and combinations in (5.7).
  Their Theorem 5.1 is about a Hopf link, not the jets of a subgroup
  fixing shorter inputs. Compute the Hamiltonian from Newton, use
  canonical relative height and **radial** return in physical time.
  [ReturnIdentity.normal](ThreeBody/ReturnIdentity.lean) only checks
  mass ratio ten. [KickDrift.twist](ThreeBody/KickDrift.lean) uses the
  other clock. The [pinned isosceles estimates](foundation/three-body-lean/ThreeBody/SpatialAxisExpansion.lean)
  control a pair in a tidal regime, not a nonlinear holonomy.
  [ore_algebra](https://github.com/mkauers/ore_algebra/blob/a9bce94221c11ae142a0e95e26baa8987783d246/src/ore_algebra/analytic/analytic_continuation.py)
  continues a supplied linear operator on given paths; numerical
  connection coefficients would not prove the uniform statement.
* [R26 §§2–4](research/R26.md), [R27 §§4–9](research/R27.md),
  [R28 §§2–6](research/R28.md) and their cited sources give the pole
  calculation, section test, fixed-mass recentering and mixed word.
  [R25 §§2–3](research/R25.md) supplies the local observation minor
  for all positive masses. The [fast-row contract](scripts/contracts/FormatRows.lean)
  fixes a rational ratio below `1/3` before depth.

**Adversarial review and decision.** Irrationality fails already at
`μ=11/41` (`ω=6/5`). Check only orders one through four by
`1<ω<5/4`; allow no uniform eccentricity as `μ↓0`. Reject a zero
isoenergetic derivative, lost factors from time or action scaling,
coincident shear lines, counting a period as an earlier-fixing loop,
or specializing a generic formula to a symmetric orbit. Derive
polynomial generators for `λ=4(1+2μ)/(4+μ)` with denominators
`λ,4λ−1`, check both homological equations and the radial multiplier
in Lean. Retest `μ=10` exactly, and review the section closure and
codimension transfer at fixed mass before applying the grid count.
No experiments.

**Conditional on the paper return, continuation, group and transport arguments.**
[R28-planetary](research/R28-planetary.md) supplies (G)
for each fixed rational `0<μ<1/3`, in fact in R28's Laurent model.
Using length scale `(1+μ/4)^(1/3)` leaves time unchanged. Converting
(5.6) back from the two normalized actions gives the independently
derived coefficients; the radial angle derivative is `2πω²` times
`−279μ(4+μ)/(32(12+31μ))`. The shorter rates stay inside the
ordinary strip on all translated pole loops. The period normalizes
their group and its surviving cubic forces the full quartic kernel.
Fixed-mass transfer costs the same twelve conditions as in R27.
[Parametric checks](scripts/contracts/PlanetaryReturn.lean) and the
[same-mass grid check](scripts/contracts/FormatRows.lean) leave
the physical and Galois steps on paper. Applying R28-grid to the
inverse-mesh rows additionally requires regularity at zero and the
compiler, contact, properness and projection arguments.

## TB-152 · Fixed time windows and thin frequency strips

**Before formalization, 20 December 2026.** At the prescribed denominator
`N=2^B`, can [R22c](research/R22c.md)'s real witness average over
similarities and a **fixed** short physical interval reach `N^(−12/7)`?
The five-parameter cost per physical pair is right, but the Fourier
cutoff `K=N^(5/7)` now gives tolerance comparable to `K`. Even the
zero-source exclusion fails. Grouping by rational matrices and ignoring
the displacement over the time window loses the fine pair count.

* [Srivastava §1, Thm 1.4](https://arxiv.org/pdf/2407.03078) assumes
  curvature (CC) and sums over denominators up to a height. [R22b
  §§4–5](research/R22b.md) controls pairs for one curved scalar line,
  not all five-frequency resonances. [R22a §2](research/R22a.md)
  supplies a second moment at radius `N^(−3/2)` even for dependent
  rotation/scale matches; R22c supplies one at `N^(−188/125)`.
  A fixed time average at either **coarse** radius follows by translation
  in time and Jensen. Neither proves the fine moment.
* [Biasco–Chierchia Thms 1–2, §§6.3–6.5, (41),(47),(50–51)](https://arxiv.org/pdf/1612.01903)
  give more than a measure estimate for a nondegenerate, sufficiently
  small analytic perturbation: the rescaled embedding extends close
  to identity in Lipschitz norm over a whole parameter patch. Use
  [R16-lunar §§1–4](research/R16-lunar.md)'s full five-action twist,
  with fixed divisor exponent **5** (allowed since `5>4`). Verify the
  ambient chart, the boundary margin and uniform budgets on the
  entire retained Diophantine set; arbitrary further measurable
  selection would lose the strip description.
* [Bounemoura–Farré Thm 1 and its proof](https://arxiv.org/pdf/2105.01297),
  [Jorba–Villanueva Thm 3.8, (3.27–33)](https://web.mat.upc.edu/jordi.villanueva/publications/normal_behaviour.pdf)
  give the analytic first normalization, with fixed width, norm and
  divisor budgets. Only the quadratic comparison is needed, not the
  higher nondegeneracy data of Theorem A. [R16d](research/R16d.md)
  and [R20b §5](research/R20b.md#5-after-frequency-drift) add the
  off-graph controls and priced rational endpoint search. The analytic
  theorems by themselves have no binary discovery guarantee.
* In LeanPool `44167a34`, `Planetary/WeakMeasure/Diophantine`,
  `PGMeasure/ResonanceFast` and `TwoScale/LimitMapReal` handle
  continuous strip measures and parameter embeddings. The [checked
  planetary theorem](kam/SpatialKAM.lean) exports existence, not the
  required chart for this lattice count. The [pinned upstream series](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  inverts ordinary time. [TimeShiftGrid](ThreeBody/TimeShiftGrid.lean)
  and [RotationGrid](ThreeBody/RotationGrid.lean) reduce moments and
  charge each row once. None of these routines estimates fine strip
  mass from a coarse moment.

**Decision.** For a mode of size `K`, charge at most
`min(1,K^−6/r)` of a fine bump of radius `r` to a coarse bump whose
support lies in the strip widened by `O(d)`. Cap the sum at one
*before* using the second moment. With `O(K^5)` modes per octave the
tail from `L` should cost `O(1/L+d r^(−5/6))` in ordinary volume.
Check the two sums, weighted transfer and simultaneous horizon
implication. Try `r=N^(−12/7)` with R22a and `N^(−9/5)` with R22c;
keep `m=6` throughout. This tests sampling on a structured family,
not a prediction lower bound or a novelty claim.

**Conditional on R16-lunar and the §3 chart.** [R22d](research/R22d.md) argues for both scales for
each fixed positive rational mass triple. The fixed window at coarse
radius is covered by translated short windows. A whole pulled-back
coarse bump fits in every charged enlargement, so the capped sum
works even at repeated hits. The tail cost above tends to zero
after taking the grid limit and then `L→∞`. At `9/5` the fine
second moment actually grows at least as `N^(3/5)`; the first moment
on this structured set suffices for signed `exp(c N^(3/10))` at
`m=6`. BC's extension across the excluded frequencies matters here,
as do the uniform first-normalization estimates. [Lean](ThreeBody/StripGrid.lean)
and the [contract](scripts/contracts/StripGrid.lean) check the capped
charge, sums and transfer with those inputs external. The endpoint
second moment for arbitrary sets remains [R22d-V](research/R22d.md#6-proof-boundary-and-open-question).

## TB-154 · Exact formats on fast rational rows

**Before implementation, 20 December 2026.** Assuming the [R28](research/R28.md)
generic exclusion at the **same** planetary mass triple, how many
successful rows can have a small regular-at-zero format? Can the size
grow with depth? This is about equality of analytic germs, not a
polynomial fit at one date as in [TB-159](research/R16-cell-degree.md).

* [R26 §8](research/R26.md#8-fixed-formats-and-the-kepler-control) and
  [R27 §10](research/R27.md#10-scope-and-checks) localize fixed formats.
  [Chevalley](https://stacks.math.columbia.edu/tag/054K) gives constructible
  images, not degree control. The scalar chain rule still needs the
  total Jacobian. R28's proved mass cases do not imply the planetary
  hypothesis (TB-155). [ScalarGate](ThreeBody/ScalarGate.lean) checks
  transport and Lie algebra, not the generic theorem.
* [Binyamini (1), Cor. 1](https://arxiv.org/pdf/1406.1858#page=4)
  bounds **finite** contact at a nonsingular point in affine space,
  `d≥n−1`. Use `t′=1` before clearing, not a stationary initial field.
  [Helfgott Lemma 2.4](https://arxiv.org/pdf/0807.2027) bounds component
  degrees under intersection. Cut only noncontained components and
  project by a coordinate transcendence basis to avoid a dependence
  on the number of equations. [SymPy's `groebner`](https://github.com/sympy/sympy/blob/sympy-1.14.0/sympy/polys/polytools.py)
  supports lex elimination on explicit polynomials; no claim about
  algorithmic elimination cost follows. The [pin's Bézout witness](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpaceRarityBezout.lean)
  checks a univariate identity. Mathlib's [Schwartz–Zippel](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Algebra/MvPolynomial/SchwartzZippel.lean)
  allows different sets on the twelve axes.

**Decision and falsifiers.** Charge full shorter jet rectangles,
free constant slots, gates, wires and discrete codes. Test whether
the differentiated equations admit a linear-size ambient system of
polynomial degree, even with repeated squaring. Reject spurious
components at denominators, a wrong reciprocal sheet, a cutoff that
tests fewer than all possible finite orders, or an exponential number
of auxiliary jet variables. Target `exp(O(s² log(s+1)))` total degree.
Check the passage to counts and growing budgets on the very same
charged machine rows in Lean; keep generic exclusion, contact and
geometric elimination explicit. No experiments.

**Conditional on same-mass (G) and the paper elimination steps.**
[R28-grid](research/R28-grid.md) obtains the proposed
rate with the stated charge. Keeping slope and arithmetic wires in
the differentiated system gives degree `≤2r+5` for `r` dynamic
implicit coordinates. The common reciprocal lift and its irreducibility
([R24 §4](research/R24.md#4-the-generic-newtonian-level)) rule out
dense spurious coverage on other sheets under (G). Binyamini's `d,δ`
are upper bounds in (1); use `d=s, δ=s²` and test through the cutoff
inclusive. The Bézout sum is over components, not all contact orders.
[Lean](ThreeBody/FormatContact.lean) takes both external estimates and
properness explicitly. The [contract](scripts/contracts/FormatRows.lean)
requires one paid grid with `0<μ<1/3` before any exceptional tests.
TB-155 is still needed there. At the R27 masses, R28 and
[R16-lunar](research/R16-lunar.md) already overlap on paper at
`2^⌊B/5⌋`, using exactly the same twelve relative coordinates. No
runtime lower bound or singular-format exclusion follows.

## TB-168 · Mass variation at a fixed physical launch

**Before formalization, 20 December 2026.** Can the R17i logarithm
be priced for *every* binary launch at almost every mass? Can
finite mass grids and R17h's full prediction use the same proof?

* [Cárcamo-Díaz et al. (1.1)–(1.8)](https://academica-e.unavarra.es/server/api/core/bitstreams/a52c87d5-b097-492a-a135-32ac13a4f404/content)
  give restricted spatial **action** coefficients. [Shevchenko's
  NP package](https://arxiv.org/pdf/1312.7102) treats the planar
  normal form through degree six. Neither holds the unweighted
  physical perturbation fixed while varying both masses. Try to
  rule out a common zero of the detuning via the two signed Routh
  collisions of the rational restricted expression. Test the
  exceptional radial plane explicitly.
* [Kleinbock–Margulis Thm A and §3](https://arxiv.org/pdf/math/9810036)
  give extremality on a nondegenerate manifold and local power
  bounds for small values. Use the circular arc for fast divisors.
  For the moving saddle sheets we need a lower derivative bound
  surviving a **growing** normalization and fast phase variation,
  not just nondegeneracy of a limiting function. Try a larger
  mark radius and an exponentially small mixed-boundary correction
  before slicing the mass plane.
* [R17h](research/R17h.md) counts launches at one mass; [R17i](research/R17i.md)
  charges the signed displacement one launch at a time. The
  [pinned spatial series](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  uses arbitrary masses without this width estimate. Compare
  [BinaryClearance](ThreeBody/BinaryClearance.lean) and Mathlib's
  outer-measure Borel–Cantelli lemma for simultaneity. Count all
  lengths and horizons before taking a null set. A mass oracle
  cannot be treated as a finite input; check the dyadic version
  separately. No orbit experiment.

**Result and review.** [R17j](research/R17j.md) subtracts the
equilateral completion of the binary before varying the masses.
Clearing the two restricted projections gives a degree-at-most-six
polynomial. Both collision signs force zero internal data. The
finite-type estimate persists in two mass dimensions, and along
intervals with any sufficiently small fixed third mass. The large
mark disk controls finitely many derivatives despite shrinking
divisor disks. For the full mixed sheet the moving reference itself
is exponentially small on a smaller mass disk. Sum over all codes
before selecting masses: almost every regular mass gives linear
slow duration to first exit (or horizon) in input length, and
whole-interval prediction when that length fits the normalization
cutoff. The dyadic version requires enough mass bits relative to
the other inputs. Neither version settles a specified rational
triple at unbounded heights. [Lean](scripts/contracts/MassSplit.lean)
checks the restricted algebra and the countable selection step;
continuation, uniform sublevels and prediction are on paper.

## TB-167 · Two ends and one launch subtraction

**Before formalization, 20 December 2026.** Can a mixed boundary
calculation for the full field replace R17h's blocks during one
unresolved saddle stay? Charge recovery of the terminal coordinate.

* [Bolotin–Negrini §§4–5, especially Thms 4.2–4.3](https://arxiv.org/pdf/1308.4604)
  use Shilnikov boundary conditions, an exponentially small twist
  and fixed-energy connection near a symplectic manifold of equilibria.
  Here three fast phases run, the external actions drift and the
  boundary values must come from a launch. Their asymptotics do
  not give a bit algorithm for inverting this relation.
* [Murray–Mireles James §§2–4](https://arxiv.org/pdf/2405.12446)
  validate periodic-orbit manifold charts and connecting Chebyshev
  arcs. [BoundaryValueDiffEq](https://github.com/SciML/BoundaryValueDiffEq.jl)
  supplies collocation and shooting solvers. Neither supplies the
  required bound polynomial in **log** duration. The pinned
  [SpatialFormula](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  gives a unique stamp inverse on ordinary dates, without that cost.
* Use [R17h §§2–3](research/R17h.md) for an exact saddle plus a
  small analytic forcing, [refine_disk](ThreeBody/RateRefinement.lean)
  for marked integral equations, and
  [growOn](ThreeBody/PowerStability.lean) for scalar comparison.
  Try a backward unstable integral and forward remaining integrals,
  keeping the two decay factors separate. For differences multiply
  by the inverse outgoing decay **in the equation**. A large neutral
  phase shear, unbounded primitive coefficients or a hidden terminal
  input would defeat the claim. Test normalized secants, a buffered
  interior readout and the price of absolute subtraction separately.
  No experiment.

**Result and review.** [R17i](research/R17i.md) uses the mixed
condition to keep the two real exponential factors decaying from
their respective ends. The running fast phases cost a bounded
integral after subtraction of the saddle carrier; the external
actions use a duration weight. The response is computed from a
normalized linear equation, not by subtracting rounded launches.
For the given launch there is still a different subtraction.
One signed log of this difference at the horizon is equivalent
to the stopped time and state and supplies all earlier stopped
queries. Absolute precision can cost linear slow duration to
exit; the overlap bound applies to real enclosures, not arbitrary
algorithms on binary inputs. On a promised stay, a fixed earlier
fraction is cheap without that log. The [contract](scripts/contracts/SaddleEnds.lean)
checks differential estimates, scalar accuracy, overlap, exit
log and subdate arithmetic. Mixed existence, Newtonian transfer
and polynomial list evaluation are paper arguments.

## TB-165 · Resolving and counting the saddle band

**Before formalization, 20 December 2026.** Can we move the R17g
`O(e)` exclusion to the accuracy of a finite normalization without
supplying an orbit-dependent energy or crossing time?

* [Biasco–Chierchia Def. 2.2 and Thm 3.1 (27)–(36)](https://arxiv.org/abs/2306.00875)
  describe logarithmic singularities in generic standard form;
  their reference critical values are distinct. Our leading extrema
  repeat. Use vertical parity for the finite model, and a local
  product chart for each saddle. [Marín–Villadelprat Thm A](https://doi.org/10.1016/j.jde.2020.11.020)
  and [the coefficient paper §1](https://arxiv.org/abs/2105.09785)
  concern planar passage times between sections. Here the initial
  energy must also control a rapidly forced motion with drifting
  actions through a binary horizon. Bound that error by the
  unremoved Hamiltonian and invert log distance only on resolved gaps.
* [R17f §§4–7](research/R17f.md) has an exact block method and a
  one-cycle check. [R17g](research/R17g.md) excludes one small frame
  near sufficiently long saddle stays. Price a larger frame in bits
  for a logarithmic stay. Do not integrate the fast phase as part of
  the slow solver. [kickclock](cmd/kickclock/main.go) uses three
  launch clocks, not this model; the [pin's time inverse](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  has no such bit bound.
* [PlanetaryBlocks.fraction](ThreeBody/PlanetaryBlocks.lean) and
  [CellInterior](ThreeBody/CellInterior.lean) charge grid collars.
  Use one reference amplitude per shell and a uniform product-tube
  estimate after physical mesh thickening. A gap defined by a
  different model at every point could invalidate the count.
  Check confinement even in the undecided band, then price slow
  blocks there and test for a polynomial **mean** on fine grids.
  A grid coarser than the needed collar or a period exponential in
  the gap bit count would defeat that argument. No orbit experiments.

**Result and review.** [R17h](research/R17h.md) uses period `π`
from the exact finite recursion, so neighboring maxima agree.
The signed gap to the moving saddle drifts by less than the test
slack. In log coordinates the passage cost is polynomial in gap
bits. This permits a larger frame than R17g's excluded class when
the gap budget is large. The exceptional count charges a physical
cube width `h/ρ²` in the saddle variables, without multiplying it
by the logarithmic area loss. The old band has its own denominator
proof including the cubic launch shift. Confinement pays for a
slower branch even on unresolved points: polynomial mean work
on sufficiently fine full and conditional grids, not a worst-case
direct bound. The [contract](scripts/contracts/SaddleBand.lean)
checks drift and the decision, transit error, thickened product
area and averaging. Physical transfer and the cost bounds of the
two algorithms are on paper.

## TB-151 · A clock on the rotation quotient

**Before formalization, 20 December 2026.** For a fixed rational launch
on a safe bounded signed ray, does polynomial constrained variation
growth give a polynomial date-bit algorithm? Try to derive a dyadic
estimate without presupposing the long physical map.

* [TB-98/R16g](research/R16g.md) needs high chart derivatives (J)
  and polylog tangent growth (T) for its direct implication.
  [R16v](research/R16v.md) still needs a static cut and cancellations;
  [TB-127/R16w §§2–3](research/R16w.md) drops (T) for one endpoint
  but (J) still controls dyadic time shear. [R16f §§1–3](research/R16f.md)
  completes a transverse metric with a virial row on the full carrier.
  On the rotation quotient that row loses the term `J dφ`.
  [R16b §§2–6](research/R16b.md) learns a physical translation on the
  section and integrates spin. [R16-close §§1–2](research/R16-close.md)
  instead uses regularization with a Diophantine primitive.
* [Blanes–Iserles §§2–3, (6),(16)](https://www.damtp.cam.ac.uk/user/na/NA_papers/NA2012_02.pdf)
  distinguish direct time scaling from Hamiltonian extension. Use
  direct scaling, pairing only energy-tangent variations.
  [Fayad, pp. 437–440](https://webusers.imj-prg.fr/~bassam.fayad/mixing.pdf)
  exhibits analytic positive time changes even with mixing; an
  orbit foliation does not specify its time dynamics.
  [Nozawa–Royo Prieto Thm 4.2](https://arxiv.org/pdf/1206.4965)
  uses an exact Riemannian foliation and a frame lift, not finite
  metric defects or an effective phase algorithm.
  [Santos §2, (3)–(6)](https://arxiv.org/html/2501.03517v2#S2)
  treats the spatial isosceles reduction. Use [R17d (1)](research/R17d.md)
  to test a vertical clock at fixed amplitude, without its finite
  normal-form horizon.
* [Doron-Arad–Mossel Thm 1 and physical rescaling](https://arxiv.org/abs/2612.22767)
  (local TeX `th:main`, `lm:physical-instances`, `cor:physical-scales`)
  give PSPACE-hard multiplicative distance for varying rational
  instances, even at a fixed date; the constructed mass ratio grows
  at least exponentially in formula length. TB-60 freezes masses,
  here the launch too. At [the pin](https://github.com/flyryan/three-body-lean/tree/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec)
  draft AJ (`docs/drafts/fixed_orbit.md`) uses a computable-real
  velocity; `SpaceNewtonSecLag.time_change` bounds a secant error
  at a monitored hit. [REBOUND gravity.c](https://github.com/hannorein/rebound/blob/main/src/gravity.c)
  evaluates accelerations and variations, not a verified binary
  endpoint. [R7](research/R7.md), [R18](research/R18.md) and
  [R20 §5](research/R20.md) charge particular representations.
  None of these comparisons decides growth alone.

**Decision.** On a compact analytic reduced Lagrangian carrier with
a positive circle clock, average the one-physical-step transverse
metric defect over one step, change speed and complete with the
closed clock differential. Derive (J) in this clock by the connection
estimate and fixed-energy pairing. Search rational polynomial circle
pairs, certify a reciprocal graph, integrate two prefixes and invert
elapsed time. Check cancellation, the physical vertical example and
readout independently. Test the distinction from physical (J) on a
small-divisor model; a gravitational realization would be separate.

**Result.** [R16x §§2–3](research/R16x.md) derives clock (T),(J)
from the short test: the derivative of a sliding metric integral is
the one-step difference times the speed. Pair on `ker dH`, not on
the whole retimed tangent space. On this class physical reduced (J)
is equivalent to polylog growth of one elapsed-time derivative
(§5); §7 has no such requirement. The explicit homogeneous Hamiltonian
in §6 violates it even with the two virial phase identities. This
separates the tests abstractly, not on a known Newtonian launch.
The vertical oscillator supplies the clock on nonplanar isosceles
surfaces; the transverse density and carrier do not follow from
bounded motion. [Lean](scripts/contracts/SectionClock.lean) checks the
sliding comparison, angular row, speed, time shear and noisy readout.
The geometry and bit algorithm are on paper. The fixed rational
growth-only question and the distinctions from AJ and worst-case
hardness stand.

## TB-159 · Degree on the same inverse-mesh cells

**Before implementation, 20 December 2026.** For one fixed centered
position component, must even a different real polynomial for each
cell and signed date have total launch degree `Ω(|T|/2^B)−O(1)`?

* [R20a-drift §5](research/R20a-drift.md#5-cost-of-keeping-every-join-on-the-same-shell)
  clears a rational kick shell and counts turns of a pair of outputs.
  [R17](research/R17.md) and the [temporal rank proof, Appendix B](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/appendix-b.tex)
  constrain shared linear representations; neither a common library nor
  a common date polynomial is required here. [R22a §4](research/R22a.md#4-longer-signed-physical-prediction)
  exploits similarity to reach individual grid launches. The [R16e](research/R16e.md)
  and [TB-156](research/R16e-cell-scale.md) upper bounds instead fit
  one closed cell at a time. Use the latter's `Prepared` on the same
  indices, retaining its explicit formal acceptance and cost assumptions.
* [PhaseDrift](ThreeBody/PhaseDrift.lean) scales forward solutions;
  [EndpointGuard](ThreeBody/EndpointGuard.lean) counts disjoint sign
  changes. The [pinned shape theorem](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/EscapeSimilarity.lean#L69)
  concerns configurations, not this time sweep. [SymPy polynomial tools](https://github.com/sympy/sympy/blob/master/sympy/polys/polytools.py)
  can check individual degrees; use Mathlib `MvPolynomial.le_totalDegree`
  and real polynomial root counting for arbitrary coefficients.

**Derivation and falsifiers.** Use spin to see motion and a finite net
of the reduced *orbit* to return to two levels with bounded gaps, even
without minimality. Group component, gap, accuracy and upper budgets
before depth. Bound total strip volume before selecting cells (positive
outer measure suffices). Restrict to `D_s=(s²q,v/s)` inside each cell,
clear `s^d` in the midpoint comparison and count disjoint crossings
in the time sweep for either sign. Reject a proof needing all late
launches ordinary, an intersection of unrelated positive fractions,
unpriced denominators or a shared decoder across dates. No numerical
experiments or single-query lower bound.

**Recheck.** [R16-cell-degree](research/R16-cell-degree.md) proves
`d+1 ≥ (r/96L)|T|/2^B` in Lean for arbitrary real coefficients and
both time signs. It uses a finite net of actual reduced orbit points;
no sampling nonresonance is needed for the crossing count. The shell
of R20a-drift is replaced by a strictly interior ordinary segment,
and the output is one centered position, not a clock pair. Unlike the
rank question, rebuilding the polynomial at each date is allowed.
`prepare_after` lets the cell and charged corner machine share the
same offset. [The independent contract](scripts/contracts/CellDegree.lean)
requires all three conclusions on one set of indices. Neither TB-156
paper assumption enters this result. At `|T|=O(2^B)` it gives no
growing degree lower bound.

## TB-164 · Is the critical level a Newtonian obstruction?

**Before implementation, 20 December 2026.** In [R17f](research/R17f.md)
the mechanical potential could vanish identically on the zero-split
plane. A nonzero coefficient in one gauge would not settle this.

* [Chenciner–Féjoz §3 and appendix](https://www.ceremade.dauphine.fr/~fejoz/Articles/flow.pdf)
  use TRIP/Maple and exhibit the vertical degeneracy, but the two
  shape modes at equal masses are unstable. [Marchesiello–Pucacco
  (11)–(26)](https://arxiv.org/html/1512.00707) give the Lie series
  and the usual quartic exchange for a symmetric two-mode model.
  Here that coefficient is zero. [Markeev 2026](https://pmm.ipmnet.ru/ru/Issues/2026/1/28)
  treats degree four and second order in eccentricity in the elliptic
  restricted problem (abstract only); the eccentricity here is a
  dynamical mode and all three masses are positive.
* Use the original reduced Hamiltonian of R17e, with a scalar finite
  field image of the two Lie exponentials. Test rank two of the
  quartic split and the sextic exchange row; a resonant quartic
  change adds a multiple of the former to the latter. At `t=−1/65`
  take the first prime above 1000 admitting the required roots,
  units and no accidental low resonances. Stop at that certificate;
  a zero minor is inconclusive, a failed quartic identity or Poisson
  check rejects the calculation. No numerical trajectories.
  The two exchange minors at that specialization are `15,88`.
  To distinguish a generic from an **every-interior-direction**
  result, include the opposite harmonic of the same jet. Test the
  full three-row determinant once; if zero retain only rank two.
* [Pinned Burrau software](foundation/three-body-lean/checks/burrau/spatial/README.md)
  uses finite variational enclosures for escape. [R17f's contract](scripts/contracts/ResonanceLayer.lean)
  assumes a differentiated cycle. Test actual **finite-time** growth
  instead: use a fixed higher jet, shoot between the two outgoing
  faces, and use an expanding cone to challenge the small-adjoint
  test of R17e. Include neutral variables, physical scaling and the
  number of bits in a rational launch. A model saddle alone would
  prove neither growth for the original field nor prediction hardness.
* **Center extension, before derivation.** The opposite wave gives
  determinant `948` modulo `1033`. With nonvanishing amplitude,
  separate the two critical values. [Buzzi–Carvalho–Gasull Thm 1.1
  and (8)–(9)](https://arxiv.org/abs/2008.02316) compute analytic
  periods near a nondegenerate center, including a Maple procedure.
  Try a fixed-circle integral in Morse coordinates for the period
  **and three drifts**, differentiating in Cartesian launch coordinates
  even at radius zero. R17f's transverse-section derivative fails
  there; a cost depending on inverse oscillation amplitude would
  defeat the extension.

**Conditional on the external exact jet and paper growth transfer.**
[R17g](research/R17g.md) uses the nonzero
image to prove a rational-function nonidentity, not to infer exact
zeros or real inequalities. The radial column vanishes separately
by vertical monodromy. With the R17f active-action floor, the long
prediction proof now excludes only an `O(e)` band at the saddle
energy for masses passing the rank test. The period and drift
integral stays regular at the center. Near the saddle, shooting
in a shrinking box and dyadic rounding give actual finite-time
growth. The [contract](scripts/contracts/SexticExchange.lean)
bounds variations even for an adjoint tested on a nearby seed.
This excludes a polynomial-size-in-horizon frame norm in the
examples, not a polynomial-bit predictor. The force jet is
[external exact arithmetic](research/r17g.py); the transfer to
positive masses, prediction extension and shooting are on paper.

## TB-156 · One inverse-mesh record for a closed cell

**Before implementation, 20 December 2026.** Can one checked record of
rational polynomials in normalized launch and local time serve all real
addresses through `2^(B−b₀)`, on a fixed positive fraction of cells?

* [R16e §§1–6](research/R16e.md) uses an ambient `H⁻³` ball at
  `H=2^⌊B/5⌋`. [R19b §§2–3](research/R19b.md) spends a fixed factor
  64 for training but also needs small *derivative variation* for its
  phase projection. [TB-158](research/R16-cell-scale.md) proves the
  longer pointwise machine bound; the first accepted records need not
  have compatible partitions. [BoxTransform](ThreeBody/BoxTransform.lean)
  instead interpolates the repaired node products before search.
* TB-109 concerns full formal acceptance at the earlier scale.
  TB-120's [corrected boundary](https://github.com/stefan-ernst/three-body/blob/4c7f1b30/ThreeBody/AnalyticResidual.lean)
  requires small **collected residuals**. The raw bound `1+BK` cannot
  pass `1/42`. This branch uses the main-tree `Build.Paid` on each
  collected family, not a dependency on the TB-109 development.
* [Glau–Mahlstedt](https://arxiv.org/abs/1611.08706) study tensor
  Chebyshev interpolation. Here the equispaced rational transform
  loses `72L` bits in coefficient norm. [TaylorModels.jl](https://github.com/JuliaIntervals/TaylorModels.jl/blob/master/src/valid_integ/validated_integ.jl)
  validates consecutive steps with interval remainders. The foundation
  [uniform prediction draft](foundation/three-body-lean/docs/drafts/uniform_prediction.md)
  fixes the time cap and includes collisions; [SpatialFormula at
  dcfa48c](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  supplies one ordinary clock and series, without this cost bound.

**Decision and falsifiers.** Continue the positive lift from the real
slice, so its offsets vanish exactly. Use `Control.restart` with that
complex point as zero-offset witness. Reserve `O(1/N)` for the physical
launch but only `O(1/N²)` for independent ambient perturbations, where
`N=2^d H`. This would fail for unrestricted complex offsets of first
order. Choose the offset before depth so the normalized radius exceeds
`2^128`. Test mixed tails including one source derivative, then cancel
the exact constant, linear, backward and diagonal terms **before**
absolute values. Reject a proof using only pointwise node errors,
unmatched setups or the old checker horizon. Price failed branches
and readout separately. The oracle gate would lose `8^(n/2)` against
constant variation; do not transfer it. No simulations. Keep the
mixed-to-collected and binary implementation boundaries explicit.

**Recheck.** [R16e-cell-scale](research/R16e-cell-scale.md) obtains
radius `2^129` with independent ambient derivative cost `O(N²)`,
so the cofactor kernel costs `O(N⁴²)` on the complex domain. The
weighted transform pays `72L` plus at most `4L` for summing node errors
before local powers. The new check uses the requested date bound twice;
the short-window check alone was insufficient. `Common` and ordinary
confinement hold unconditionally on the selected cells. `Transfer`
(including the initial and collected residual estimates) and `Bodies`
(binary single-attempt and readout implementations) have paper
arguments [reviewed against the gates and wires](research/R16e-cell-scale.md#5-contract-review).
The independent [contract](scripts/contracts/ClosedCells.lean)
retains them in the priced conclusion. This does not close TB-109,
the R19b phase-variation question or the fixed-real oscillation gate.

## TB-163 · Prediction inside the radial–vertical layer

**Before formalization, 20 December 2026.** Does a zero in R17e's
quartic gap test occur away from the action axes, and what replaces
the division by that gap?

* The [restricted fourth-order coefficients (1.7)–(1.8)](https://doi.org/10.1134/S156035472002001X)
  give opposite signs for the vertical and mixed terms. Transfer
  signs using **unweighted** mode amplitudes as in [R17e §4](research/R17e.md).
  [Chenciner–Féjoz §§3,8](https://www.ceremade.dauphine.fr/~fejoz/Articles/flow.pdf)
  explain the degeneracy on the homographic family. Their center
  calculation at equal masses is not a four-mode stable calculation.
* [Biasco–Chierchia Thm 3.1](https://arxiv.org/abs/2306.00875)
  give logarithmic action singularities in generic standard form.
  Do not presume regular action angles through a separatrix or even
  a nonconstant leading potential. Modify [Gallavotti §3](https://ipparco.roma1.infn.it/pagine/deposito/1980-1993/houches84.pdf)
  to retain the whole resonance module; price the angular substitution
  on the right. Try computing one period in **scaled slow time** on
  compact regular levels and differentiating the return including the
  three fast drifts. Check the physical clock for a hidden `1/e` cost.
* [TaylorFourier.jl `integrate!`](https://github.com/jmakazaga/Taylor-Fourier/blob/main/code/TaylorFourier.jl)
  uses sampled phases, one supplied frequency and floating arithmetic.
  [kickclock](cmd/kickclock/main.go) stops at inverse-square dates;
  [KickWindow](ThreeBody/KickWindow.lean) controls opposite products.
  The [pin](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  has no resonant cost bound. For arbitrary directions, including
  stationary slow points, adjoin action differences divided by `e`
  and use [RateRefinement](ThreeBody/RateRefinement.lean) with exact
  labelled primitives on `e³t` blocks. Test initial reachability,
  joins and guard bits, without orbit experiments.

**Result and review.** [R17f §§1–2](research/R17f.md) recompute the
mixed signs by vertical sidebands. The canonical coefficients themselves
can diverge at zero mass; multiplying by the third mass gives the
restricted limits. The cubic action correction varies on a fast
phase fiber, so even raw cancellation can give a regular energy.
At fixed positive masses the shorter construction covers all directions
through inverse-cubic time times any fixed logarithmic power. For the
longer bound require four active modes and the explicit energy margin
(1), not a supplied period. A logarithmically growing slow period
requires a larger Fourier table and a differentiated period in the
frame. Subtracting the oscillatory clock terms through degree two
keeps the physical primitive polynomial. The [contract](scripts/contracts/ResonanceLayer.lean)
checks scalar reductions and the lifted constraint. Transfer to positive
masses, cycle location, normalization and polynomial work including
checks and joins remain on paper. No uniform long-time bound at
critical energies or proof of a nonzero sextic harmonic follows.

## TB-162 · The radial and vertical resonance at a rotating triangle

**Before formalization, 20 December 2026.** Can we obtain an open
set of spatial launches for the force-derived representation in
[R17d](research/R17d.md), despite the exact radial/vertical 1:1?

* [Çiftçi et al. §§3–4, (24)–(28), (59)–(85)](https://arxiv.org/abs/1211.5752)
  reduce by rotations on the noncollinear chart. [Yu §5, (5.32)](https://arxiv.org/abs/1911.12269)
  treats the planar spectrum and Birkhoff form. The fourth oscillator
  matters here. [Chenciner–Féjoz §§3,8](https://www.ceremade.dauphine.fr/~fejoz/Articles/flow.pdf)
  use TRIP or Maple at equal masses (unstable planar directions).
  Their appendix gives periodic vertical variations for arbitrary
  masses. Use this identity, not the equal-mass coefficients.
* Compare the [spatial restricted Hamiltonian (1.1)–(1.4)](https://doi.org/10.1134/S156035472002001X).
  Test detuning at zero third mass, then continue the **vector field**
  in unweighted coordinates to positive mass. A singular limiting
  canonical normalization would invalidate this step.
* [Giorgilli et al. Thm 5.5](https://web.mat.upc.edu/amadeu.delshams/articles/GiorgilliDFGS87.pdf)
  control a resonant remainder; the resonant dynamics can still move.
  [Gallavotti §3 (3.7)–(3.16)](https://ipparco.roma1.infn.it/pagine/deposito/1980-1993/houches84.pdf)
  gives the Hamilton–Jacobi recursion. We need a finite cutoff and
  all phases at a specified launch, not convergence to an invariant
  torus. [Circular](ThreeBody/Circular.lean) and the
  [pin](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  give the exact circle and general series respectively, and
  [kickclock](cmd/kickclock/main.go) uses a different symmetry.
* **Decision.** Test quartic exchange against the full vertical
  monodromy. On a compact set of directions with nonzero quartic
  splitting, try to bound the Hamilton–Jacobi gradient multiplier
  by `O(e⁻²)` including slow labels. Check the differentiated map in
  scaled Cartesian variables by R17c. Charge inversion, orientation
  primitives and corrections below the normal-form error. Keep the
  planar mass invariant `65/4356` fixed on a rational conic so the
  fast divisor uses just four conjugates. Test the restricted
  splitting from the constant and second harmonic horizontal response.

**Result.** [R17e](research/R17e.md) uses the identity return on
both vertical axes to eliminate the quartic exchange term. The
restricted vertical shift `−9b/(48+27b)` per squared height amplitude
is nonzero, and the resonant difference persists at positive mass.
On open cones with four active modes and a nonzero quartic split,
the paper construction reaches `exp(a/√e)` along the stated mass
conic, `exp(a e^(−1/4))` for a dense set of fixed rational stable
triples. The finite Hamilton–Jacobi gradient estimate covers the
slow multiples. No all-time conjugacy or measure-theoretic selection
of a torus is needed. [Lean](ThreeBody/TriangleSpectrum.lean)
checks the algebra and scalar bounds; the analytic argument, mass
transfer and bit cost remain on paper. Uniformity at a vanishing
quartic split is open.

## TB-158 · Binary prediction at inverse-mesh time

**Before implementation, 20 December 2026.** Can the *same* first-hit
binary learner certify an entire positive fraction of each fine full
grid for all signed dates through `2^(B−b₀)`, for fixed `b₀`?

* [TB-73](research/R16-integration.md#version-8-closing-the-proof)
  proves the full machine theorem at `2^⌊B/5⌋`. [TB-119](ThreeBody/EndpointMachine.lean)
  transfers early block hits to an ordinary-domain machine; it doesn't
  give earlier hits. [TB-153](research/R16-cell-scale.md) gives a
  quadratic common-polynomial budget, a disk at every true restart and
  the actual enlarged-zone bound, but no `Uniform.Horizon` yet.
  [R16d](research/R16d.md) treats much longer dates by a normal form
  on paper. [R17](research/R17.md) prices a shared table representation,
  not a single binary query. See TB-1 review 1073, R16-cell-scale.
* [Bournez–Graça–Pouly](https://arxiv.org/abs/1601.05360) relate
  polynomial computation to polynomial **length**. No short arclength
  is given here. [TaylorIntegration.jl `jetcoeffs!`](https://github.com/PerezHz/TaylorIntegration.jl/blob/9f64c6a057096f74dff2df40d5aa94deeb6d3fc9/src/integrator/jetcoeffs.jl)
  computes finite coefficients from the current state. The [pin
  `dcfa48c`](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  gives a unique clock inverse and a disk tail for one launch, without
  uniform cost. Use Mathlib's `TM2OutputsInTime`, [BlockComplete](ThreeBody/BlockComplete.lean)
  and [paid_search](ThreeBody/PredictionCost.lean) for actual steps,
  centered input and cumulative lengths, including failed attempts.

**Decision and falsifiers.** Retain a half-box margin by reserving a
quarter box on the torus. Use identity patches at the mesh itself
with width one quarter of the independent disk for local estimates:
`2r + radius m d n ≤ 2^−(2n+m)` once `n≥3d+1`. These shrinking
patches only feed motion, variation and jets. Supply the polynomial
separately from the fixed-width chord construction. A hidden positive
constant width requirement in the local estimates would break this
argument. Check the inflated starts and all stencils against the same
setup and sign. Take `b₀≥d` so `n=d+B−b₀≤B`; select the offset,
confinement and threshold together by a countable cover of the
positive-volume KAM family. A depth-dependent offset, an uncovered
endpoint, or a threshold chosen after the date would fail the target.
Use a closed Cartesian contract and the optional KAM audit. No orbit
experiments.

**Result.** [Version 2](research/R16-cell-scale.md#4-from-disks-to-the-binary-machine)
closes `inverse_grid` and `full_inverse_grid`. The only fixed lower
width was for the common polynomial. Using the exact mesh centers
with zero tracking error gives the local estimates, including the
fourfold stencil and the second variation bound. Relative launch
coordinates give `m+n=B` with `b₀=m+d`. The original search exponents
`(9,2)` and TB-119's transfer suffice. The [closed contract](scripts/contracts/VerifiedGrid.lean)
specifies the centered input, all 18 Cartesian components, first-hit
cost and full grid independently. This extends the TB-73 bit bound;
it requires neither a polynomial length hypothesis nor a clock
inversion estimate. It does not establish the R16d regime or a
shared-rank bound on these rows.

## TB-161 · A launch jet instead of a nearby torus

**Before formalization, 20 December 2026.** Does the R17c test admit
cheap discovery for changing-shape launches that are given by an exact
symmetry, without any hypothesis that their dynamics lies on tori?

* [Santos (3)–(6)](https://arxiv.org/html/2501.03517v2),
  [R20a-window §1](research/R20a-window.md) and
  [KickWindow](ThreeBody/KickWindow.lean) give the reduction and real
  shell. [R20a-drift](research/R20a-drift.md) uses fixed orders and
  invariant curves to control actions, not arbitrary phase precision.
  [kickclock](cmd/kickclock/main.go) stops at `14/e²`. The
  [pinned formula](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  gives neither an elliptic spectrum nor this cost estimate.
* [Iooss–Lombardi Thms 1.1, 1.4](https://math.univ-cotedazur.fr/u/iooss/publis1/IoLo03.pdf)
  give reversible polynomial normal forms and exponentially small
  remainders. [Bounemoura–Fayad–Niederman Prop 3.5](https://webusers.imj-prg.fr/~bassam.fayad/BFN_Advances.pdf)
  uses a radius proportional to `1/(D Ψ(D))`. Their main stability
  result is about confinement; it does not price a phase forecast.
  [Computer-assisted Birkhoff estimates §§2.3, 4](https://doi.org/10.3934/jcd.2020017)
  optimize action drift. [R17c](research/R17c.md) checks an integral
  correction but uses a near-torus hypothesis for fast discovery.
* **Decision.** Remove quadratic terms first and bound the truncated
  conjugacy in coefficient norm at radius `c/D` using the cubic start.
  Construct two rates and a shear frame from jets of the force; use
  [RateRefinement](ThreeBody/RateRefinement.lean) on the exact reduced
  variables only. Test the order dependence, the inverse of a possibly
  noncanonical frame, and the third clock's small divisors. Charge
  coefficient heights and all precision below the defect floor.

**Result.** [R17d](research/R17d.md) derives a checked spectrum on
paper for every sufficiently small rational reduced launch at fixed
normalized rational masses with irrational `√(8−7μ)`, including equal
masses. The cubic-start prefix bound uses `D²ρ²` rather than `D²ρ`;
it supports `log H=O(1/e)` with a sufficiently small constant. The
two shape rates come directly from the force jet. The third is the
mean of a truncated clock, corrected within the interval. This is
phase prediction, distinct from the action stability results above.
[Lean](ThreeBody/KickSpectrum.lean) checks finite estimates; the
normalization, application and bit cost remain on paper. Section 7
states the transferable nonresonant criterion and leaves the spatial
resonance problem open.

## TB-160 · Refine a single coarse spectrum

**Before formalization, 20 December 2026.** Can an interval certificate
at one coarse accuracy pay for all subsequent precision, including
requests below the normal-form remainder?

* [Calvo–Makazaga–Murua §§1–2](https://doi.org/10.1007/s10915-025-02880-7)
  use polynomial amplitudes on Fourier modes, including multifrequency
  extensions. Their [Julia code](https://github.com/jmakazaga/Taylor-Fourier/blob/main/code/TaylorFourier.jl)
  uses period samples and power series arithmetic. The oscillatory
  splitting is given; uniformity in the fast frequency over a fixed
  interval is different from polynomial cost in the bits of the date.
  [Homotopy analysis, §3](https://arxiv.org/html/1006.4460v1) bounds
  a parameter expansion given decay of coefficients. Here one must
  derive a usable disk and price every coefficient.
* [R16d](research/R16d.md) and [R20b](research/R20b.md) already reach
  all precisions for state queries. [R17b](research/R17b.md) gives
  short-window **lists** only with precision-dependent proximity.
  Reuse [Bounemoura–Farré Thm 1](https://doi.org/10.1007/s00023-023-01302-4)
  only at horizon accuracy. The [pinned formula](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  uses a different clock. [MatchedRates](ThreeBody/MatchedRates.lean),
  [LockedClock](ThreeBody/LockedClock.lean) and
  [PlanetaryBlocks](ThreeBody/PlanetaryBlocks.lean) have the energy,
  Schwarz and Taylor estimates, not a constructive frequency closure.
* **Decision.** Fit a bounded integer dictionary before differencing,
  certify one adjoint integral operator and expand its **correction**,
  not time. Test the linear cancellation, growth of repeated sumsets,
  exact resonances and common denominators. Arbitrary rounding of
  individual rates could destroy the cost bound. No future spectral
  information can be an algorithm input.

**Result.** [R17c](research/R17c.md) removes precision from the
short-window distance bound on paper. Across the thirteen probes,
frequency drift of order the probe spacing permits one common box
of five generators: retain the cubic in the rate difference before
dividing by that spacing. The constant term of the binomial argument
is zero because the correction parameter multiplies the reciprocal
defect too. The new series uses the exact force on a verified interval;
it does not imply that the actual flow has a finite frequency basis.
[Lean](ThreeBody/RateRefinement.lean) and the [contract](scripts/contracts/Spectrum.lean)
cover the abstract correction, cubic estimate and sum count. As in
R16d, efficient discovery still has a horizon-dependent domain.
Enumeration on arbitrary compact ordinary intervals gives existence,
not a general speed bound in the date length.

## TB-147 · Recover matched frequency labels from launch

**Before implementation, 20 December 2026.** [R17a §5](research/R17a.md#5-scope-and-next-test)
matches one known line. Can we produce the labels for **all** components
at the actual rounded launch and check the resulting sum?

* [Candès–Demanet–Ying, §1 and Thm 3.1](https://arxiv.org/pdf/0809.0719)
  separate an oscillatory kernel after factoring out large phases.
  Their inputs include the phase. [NAFFlib](https://github.com/xsuite/nafflib/blob/main/nafflib/naff.py)
  uses sampled data and a windowed frequency search. Neither certifies
  an unsampled Newtonian interval. The [pin](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  gives a convergent formula, not such labels.
* [Bounemoura–Farré Thm 1, (3.1)–(3.3)](https://doi.org/10.1007/s00023-023-01302-4)
  give an analytic change and exponentially small remainder, not an
  exact invariant graph for each launch. [R16d](research/R16d.md)
  uses this for a bit-addressed approximation; [BlockCheck](ThreeBody/BlockCheck.lean)
  checks a two-time kernel. [R11 §§3–7](paper/cluster-window.typ)
  needs a ray promise for its gamma moments. [ClusterWindow](ThreeBody/ClusterWindow.lean)
  checks the moment comparison, not the existence of the model.
  [R9 §6](paper/pinned-torus.typ) and [PinnedTorus.verify](ThreeBody/PinnedTorus.lean)
  give an adjoint test. Summing absolute coefficients as on a common
  torus can lose cancellations between independently fitted rates.
* **Decision.** Try radius `κ q⁻ᵐ` with `q` proportional to horizon
  bits, launch bits and precision. First verify that all significant
  lines remain separated at this radius even after twelve tiny physical
  shifts. Use two **finite** moments per frequency cell, then check
  integrated squared derivatives of the defects on the actual interval.
  Division by tiny amplitudes, an uncontrolled derivative loss after
  differencing or unresolved near-equal rates would defeat the estimate.
  If `q` is too large for the action radius on R17a, price a separate
  full-window construction when the horizon is polynomial in precision.
  Multiple labels per launch are allowed; this is not a row permutation.

**Result.** [R17b](research/R17b.md) gives the launch-only construction
on paper at distance `O(s⁻ᵐ)` with a sufficiently small constant, `s`
including precision and horizon bits. The normal-form change in a
retained divisor is `O(κ q^(1−m))`, precisely the order affordable at
`τ=m−1`. A clipped ratio replaces elimination for one line per cell.
Difference quotients of the resulting sums need cancellation between
nearby rates: integrate squared derivatives of the defects before taking
bounds. [Lean](ThreeBody/MatchedRates.lean) checks local readout, this
energy implication and the signed factorization. The [contract](scripts/contracts/Spectrum.lean)
does not supply the physical construction or its bit bound. R16d
retains a larger precision range at long dates. On R17a the second
route covers the remaining precisions by paying for full-window moments.

## TB-149 · Arbitrary masses on a spatial lunar grid

**Before implementation, 20 December 2026.** Can a hierarchy replace
small masses in [R16c](research/R16c.md), retaining all signed dates
through `2^⌊B/5⌋` and all precisions on the same exact grid subset?

* [Zhao §§2.3–4, 6, Appendix C](https://arxiv.org/pdf/1308.5529)
  fixes masses arbitrarily. Theorem 6.1 supplies reduced four-tori,
  not inertial Diophantine five-vectors. Appendix C reports Maple 16.
  Its comparison of determinants of separate terms does not bound
  their mixed term `2bΦ″` for `Φ+aJ+bJ²`. Check one circulating
  patch instead of relying on that inference. [Féjoz, hierarchical
  theorem and final torsion proposition](http://www.scholarpedia.org/article/KAM_theory_for_the_three-body_problem)
  already describes positive volume and rank three at vertical
  momentum, with the small outer secular frequency. No novelty of
  hierarchical KAM existence is inferred.
* [Bravetti–Jackman–Sloan Prop. 1](https://arxiv.org/pdf/2206.09911),
  [R16w §1](research/R16w.md) and [R20a-drift §3](research/R20a-drift.md)
  suggest removing axial drift by the virial primitive; retain its
  periods. [R14c](research/R14c.md) avoids a fifth divisor for a
  fixed launch but needs distance rank. [R16d v2](research/R16d.md)
  uses a full Diophantine five-vector. Test the full slow Hessian
  including the outer prefactor (predicted normalized determinants
  `−68,32`). Average both slow angles together on a finite nonresonant
  patch, then use [Biasco–Chierchia §§3–5, Theorem 1](https://arxiv.org/pdf/1612.01903)
  with the actual determinant and domain losses. No long normal form
  is needed for this grid horizon.
* Pin `dcfa48c` has spatial Newtonian and tidal results, not this
  lunar action construction. [SpatialKAM](kam/Prediction.lean) and
  [TB-158](research/R16-cell-scale.md) give a closed machine theorem
  at a selected `(1,μ,μ)` and a longer horizon. The actual
  [binary compiler](ThreeBody/BlockComplete.lean), local jets and
  [chart polynomial](ThreeBody/ChartPromise.lean) already accept
  arbitrary masses. Generalize the centered input, cost and interval
  interfaces; aim to derive the machine conclusion from physical
  complex patch bounds and real tracking, with no learner assumption.
  The analytic family and patch derivation will remain paper inputs.

**Conditional on `Family m`.** [R16-lunar v1](research/R16-lunar.md) retains the axial
action on the vertical section. Inverting the mean circulating action
gives both determinants above, including the mixed term and the
`G₂⁻³` factor. The full canonical Hessian determinant is of order
`ε²⁴` for `L₂` of order `ε⁻¹`. Finite joint secular averaging and
Biasco–Chierchia then supply five-tori, so no additional rotation
condition or distance-rank test enters. The analytic family and
complex patches remain on paper. [Lunar.machine](ThreeBody/LunarGrid.lean)
checks the rest, including tracking from the reference, for one
engine independent of the masses. The [independent contract](scripts/contracts/LunarGrid.lean)
requires all signed dates and precisions on the same full-grid
fraction. Compared with TB-158 and [TB-156](research/R16e-cell-scale.md),
this exchanges horizon length and a closed physical proof for the
universal mass quantifier.

## TB-148 · Predicting through arbitrarily small binary gaps

**Before formalization, 20 December 2026.** Can the R16 construction
give all-date prediction on a positive spatial volume without a fixed
minimum distance? What would additionally certify the ordinary prefix?

* [Zhao, Theorem 1.1 and §§3, 4.2, 6–7](https://arxiv.org/pdf/1308.2484)
  ([published version](https://doi.org/10.1002/cpa.21539)) states
  positive-measure almost-collision motion. For the gap in the arXiv
  argument and the replacement see [TB-198](research/R16-close-T.md).
  The application requires:
  analytic Diophantine reduced four-tori, the axial extension (possibly
  resonant) and the KS circle **quotient**. Take unequal inner masses:
  Lemma 7.2 uses octupole dependence and Appendix A's odd mass factor
  vanishes at equality. Lemma 7.4 excludes exact hits a.e.; it does
  not bound the closest passage. On a transverse torus a normal
  radius `s` costs `O(s³)` in phase volume and `O(H/s)` samples.
  Independently check the physical measure by using the energy shell
  thickness in inner momentum and Lipschitz control of `r^(3/2)`.
* Pin `dcfa48c`: [SpaceHopf](foundation/three-body-lean/ThreeBody/SpaceHopf.lean),
  [SpaceOrbit](foundation/three-body-lean/ThreeBody/SpaceOrbit.lean)
  and [SpaceSection](foundation/three-body-lean/ThreeBody/SpaceSection.lean)
  prove the norm, fibre and section identities. The
  [interval implementation](foundation/three-body-lean/checks/src/spatial_regularized.py)
  uses a 17-coordinate KS chart and finite steps. Its time variable
  grows; remove the clock and integrate it as a prefix. The pin's
  [AT2](foundation/three-body-lean/docs/drafts/forecast_probability.md)
  and [arithmetic](foundation/three-body-lean/checks/src/flux_budget.py)
  concern small **system size**, allowing a tight binary. They do not
  give the required inner-gap tail.
* [R8](research/R8.md) prices explicit velocity bits for fixed rational
  data. [R16e §7](research/R16e.md#7-fixed-real-launches-with-dyadic-oracles)
  charges input uncertainty on separated physical tori. [R20i](research/R20i.md)
  checks the full ordinary segment for rational queries; its general
  cap depends on the date. Use [R16a §§2–6](research/R16a.md) on
  polynomial circle invariants, with the initial energy as a constant
  coordinate, and the [R16-eight](research/R16-eight.md) interval
  allowance. Check axial reconstruction, ambient variations, clock
  search and final division before claiming a promise result. Positive
  endpoints alone cannot certify absence of earlier collisions.
* For the separate cell scan, use the classical Hermite signature
  test. [Nathanson, Lemma 1 and Theorem 1](https://arxiv.org/pdf/1911.01745)
  gives the interpolation and power-sum argument for real-rootedness.
  Count signs instead, so repeated real zeros are detected as well.
  The test prices one address; it does not compress the all-address test.

**Conditional on [R16-close-T](research/R16-close-T.md) with unequal inner
masses.** [R16-close](research/R16-close.md) obtains a signed
physical hit tail `O(ρ^(5/2)+Hρ)` and one inverse-square floor in both
clocks on a positive-volume family. On paper the KS quotient gives a
bounded 25-variable polynomial system, with at most quadratic transport
growth including the energy probe. Clock prefix sums and one interval
division give polynomial prediction given a dyadic launch oracle and
ordinary-motion promise. Exact grid launches are TB-170. The separate
ordinary test pays a linear number of cells in `1+|T|`; eliminating that
factor is R16-close-V. [Lean](ThreeBody/BinaryClearance.lean) checks
the sampling, measure, two-clock and readout implications under their
explicit inputs. It does not prove Zhao's theorem, the Newtonian volume
inputs or the bit algorithm.

## TB-150 · From the figure eight to physical launch volume

**Before implementation, 20 December 2026.** Does a planar KAM island
at equal masses support the R16c grid and a single polynomial oracle
bound on a fixed positive-volume set for all signed rational dates?

* [Kapela–Simó §§3, 5.2–5.3](https://arxiv.org/pdf/1105.3235)
  reduce by translations and the planar angle. Use §5.2's local
  full-cycle fixed point, simple elliptic spectrum, finite nonresonance
  and invertible cubic twist. The three individual levels in §§5.2–3
  have zero ambient volume. The plot in §3 does not certify an interval.
  The authors' [CAPD instructions](https://ww2.ii.uj.edu.pl/~kapela/papers/KAM/README.html)
  and [archive](https://ww2.ii.uj.edu.pl/~kapela/papers/KAM/KAMstability.tar.gz)
  supply `EightProof`, the third positive section return (`data/eight.txt`),
  `normalFormComputation.h:checkTwistConditionEight` and
  `result/eight.tex`. The last gives real determinant part in
  `[-15.413,-15.332]`; use nonsingularity only. The code divides the
  resonant ratios by `2π`; (8)→(9) with ordinary conjugate variables
  would require `2πi`. A common nonzero factor, or nonzero rescaling
  of conjugate pairs, preserves rank. The archive's energy differs
  slightly from the preprint's; Newtonian scaling preserves the test.
  These are external results, inspected, not rerun. No proof program
  or approximate orbit is an input to prediction.
* [Ding–Shang §4, Theorem 4.1](https://arxiv.org/pdf/1805.03425)
  treats analytic generating functions, with a positive-measure
  conjugacy and map divisors (4.3). Use a large fixed iterate on a
  rescaled annulus so its twist is fixed, then continue the **finite**
  test in energy and momentum. Correct both roof and angle on each
  return torus; check multiple coverings, isotropy and measurability
  before extracting uniform bounds.
* [R14c](research/R14c.md) and [R16b §4](research/R16b.md)
  control a maximal slice, but assuming three visible distance
  frequencies would add an obligation. Use all rotations of the
  suspended torus instead. [R16c §§2–6](research/R16c.md) give the
  damped transfer and [R16e §7](research/R16e.md) charges uncertainty.
  Adapt the former to a planar polynomial field, including interval
  launch error in the Green test for oracle replies. The
  [binary target](ThreeBody/PredictionTarget.lean) and
  [checked planetary proof](kam/Prediction.lean) use spatial probes:
  setting vertical launch entries to zero does not justify their cost
  here. The [pinned spatial series](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  gives ordinary readout via a clock, without this date-length bound.

**Planar result conditional on Kapela–Simó/CAPD and Ding–Shang.**
[R16-eight](research/R16-eight.md) uses a fixed rescaled
iterate to get strict map-theorem slack on an open level rectangle,
then lifts each return torus to a Lagrangian four-torus. Joint density
of time and rotation suffices even if the time translation alone is
resonant. Compact classes retain a finite symmetry group and a divisor
bound to prevent degeneration to periodic motions. The paper proof
uses the 15-variable damped planar learner with launch uncertainty
charged directly in the Green test. The [contract](scripts/contracts/EightSuspension.lean)
checks the change of phases, nonperiodicity implication, scalar margin
and measure/grid transfer. The KAM input and its continuation, full
physical and analytic estimates, and prediction cost are paper steps.
This does not enlarge the proven spatial grid of TB-73.

## TB-153 · Inverse-mesh cells and the complex chord

**Before implementation, 20 December 2026.** Does a physical displacement
of order `1/L` suffice for the signed long maps and common polynomial
through `L` cells, despite independent reciprocal perturbations?

* [Figueras–Haro Prop. 2.9](https://arxiv.org/abs/2304.10205) reduces
  the linearization at an invariant torus to triangular form. It does
  not control the nonlinear offset row. [TB-73, versions 4–6](research/R16-integration.md)
  proves conservation as a germ, but uses only a derivative row and
  cubic initial width. [TB-98](ThreeBody/ReturnRows.lean) already
  continues the exact row for carrier charts; its [width induction](ThreeBody/ReturnWidth.lean)
  is for a different initial budget. Use the R16c `Atlas` and `Flag.step`
  at the current slide. [ReturnCenter](ThreeBody/ReturnCenter.lean)
  has the exact mass-center update on a real signed arc.
* [R16-P](research/R16-P.md) uses an ambient ball both to bound
  coefficients and to contain the accuracy disk. [PlanetaryBlocks.normal_tail](ThreeBody/PlanetaryBlocks.lean)
  only needs a scalar disk. [R16-learn §§1,8](research/R16-learn.md)
  requires independent starts, enlarged by `J+1`, and every subinterval;
  a result only for graph perturbations or the initial phase won't do.
* The [pin `dcfa48c`](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  gives a clock and disk tail for an individual orbit.
  [TaylorIntegration.jl stabilitymatrix!](https://github.com/PerezHz/TaylorIntegration.jl/blob/9f64c6a057096f74dff2df40d5aa94deeb6d3fc9/src/lyapunovspectrum.jl)
  propagates variational data by integration. Neither supplies a
  uniform signed restart disk or a degree and height guarantee.

**Derivation and falsifiers.** Continue the calibrated equality, then
sum `5C(ε/L)²` per step. Center the current complex layer and use a
real analytic phase readout, extended by identity, to track a real
phase. Do not assume the frame inverse is real. Subtract the two
quadratic Taylor remainders of the offset at chord parameters `λ`
and `1`. Keep separate tracking and restart budgets, the small
coefficient disk and the existing gluing costs. A required first-order
offset, loss of the uniform retraction margin, or failure on the
enlarged learner zones would break this route. No orbit experiments.

**Result.** [R16-cell-scale v1](research/R16-cell-scale.md) proves
the implication from the physical torus hypotheses in Lean. The real
tracking comparison is with a rephased, centered layer. The independent
radius is `2^−m/L²`; the coefficient disk is `2^−m/L³`; only the
accuracy line has parameter radius two. This extends the long-map
and polynomial estimates of TB-73, using its physical frame, for both
signs through `2^(B−b₀)` in physical time. The enlarged `J+1` zones
and launch stencils fit. The [contract](scripts/contracts/CellScale.lean)
checks Newtonian motion, the lifted restarts and one polynomial per
duration. The machine schedule, grid and all-real certificate at the
new horizon are separate questions. Neither the linear reduction nor
an individual variational integration supplies this uniform implication.

## TB-145 · Scalar nonlinear gates and generic mass ratios

**Before implementation, 20 December 2026.** Can first-order scalar
equations with arbitrary constant parameters, jointly with R27's
linear gates and regular implicit arguments, supply one component?
Can one move the masses in the proof but supply no mass derivatives?

* [Pogudin–Razmyslov §2 Prop. 1](https://arxiv.org/abs/1507.06675)
  gives the degree-five standard identity for special derivations of
  commutative differential algebras. The positive Witt algebra used in
  [R27 §9](research/R27.md) satisfies it too. We need the **whole**
  Hamiltonian section of R27 §6. Use the paired-commutator form in
  the terminal of the spaced word, not alternation of more Witt letters.
* [Singer Def. 1.3.2, Thm. 1.3.9, Cor. 1.3.21](https://arxiv.org/abs/0712.4124)
  gives the simple-ring test, PV quotients and dimension. [Simon
  Props. 4.3, 4.5](https://arxiv.org/abs/1304.0130) linearizes higher
  variations. [Casale–Weil Defs. 2–3, Thm. 1 and Appendix B](https://arxiv.org/abs/1504.08134)
  treats towers of extensions and a threefold criterion, rather than
  jointly implicit couplings at one launch. The new check is to keep
  **all parameter coordinates fixed** in a fundamental jet matrix
  and include a given particular solution without enlarging constants.
* [TaylorIntegration.jl](https://github.com/PerezHz/TaylorIntegration.jl)
  integrates given equations by Taylor methods. The [pinned formula](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  uses a coupled nonlinear recurrence and clock. [PaperLib PV](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/FieldTheory/DifferentialGalois/PicardVessiot.lean)
  proves existence via a maximal differential ideal in general matrix
  coordinates. We need a quotient imposing vertical substitution.
  Use Mathlib derivations and reuse the [R27 contract](scripts/contracts/ReturnIdentity.lean).

**Decision and falsifiers.** Back-transport by the Taylor series of
`∂u+R∂v`; telescope its time derivative before solving the implicit
rows. Truncate jointly in parameter and vertical displacement. Check
the scalar identity and its proposed nonzero Hamiltonian value in
Lean. Recenter with two extra frozen mass variables and restrict again
to launch directions. A moving parameter coordinate, a new constant
in the common PV field, a zero terminal, or a mass derivative needed
in the supplied field would break the argument. No numerical tests.

**Conditional on the physical return, transport and codimension arguments.**
[R28 §§3–5](research/R28.md#3-moving-the-argument-back)
uses a product of substitution groups over `ℂ((t))` before taking
the smaller PV field. Thus the particular transported jets share
constants with the fundamental matrices even for singular Laurent
germs. The coefficient of `∂z` can have pure parameter terms; only
the **joint** origin ideal is necessarily preserved. The
[Lean calculations](ThreeBody/ScalarGate.lean) and [contract](scripts/contracts/ScalarGate.lean)
check the moving-source sum, constant coordinates, bracket descent,
scalar cancellation and the nonzero Poisson word at all scales.
[§7](research/R28.md#7-vary-the-reference-masses-not-the-supplied-derivatives)
uses fixed mass coordinates in the reference holonomy to transfer
the obstruction to two independent ratios. The target variation
field still uses twelve directions.

On rechecking, Casale–Weil explicitly allow transcendence-degree-one
steps in a tower; their criterion uses a threefold, invariant curve
and variational group hypotheses. It does not put the jointly implicit
system here into such a tower. Simon's linearization alone would give
matrices of growing size, losing the uniform identity. The
[TaylorIntegration stability matrix](https://github.com/PerezHz/TaylorIntegration.jl/blob/9f64c6a057096f74dff2df40d5aa94deeb6d3fc9/src/lyapunovspectrum.jl)
propagates variations of supplied equations. Neither that calculation
nor the pin's coupled recurrence is excluded. The PV construction,
physical return and mass transfer remain paper proofs. No conclusion
for specified algebraic unequal triples or cost of evaluation.

## TB-146 · Two competing endpoint libraries

**Before implementation, 20 December 2026.** Can a second grouping
of the same launch and date labels defeat the [R17](research/R17.md)
linear-library obstruction?

* OpenAI, [Arithmetic tensor geometry](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf),
  Thms 5.8 and 8.3, gives a cost bound for **complex correlation**
  with a product of shared indices. It does not require dyadic entries
  in this form. Treat it as a paper input: the
  [family 382 scope](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/382.md)
  explicitly excludes general tensor bounds from its Comparator statements.
  [Feng §14](https://arxiv.org/html/2612.21913v1#S14) uses internal sites
  in a rectangle for two competing pairings of an equality table.
  Use that geometry, without assuming modular decoding commutes with
  Fourier transforms. Neither result provides a Newtonian table.
* [Burrus, ch. 10](https://repository.rice.edu/server/api/core/bitstreams/01e9e0a5-fa6f-453d-a1b5-8209fa0a565c/content)
  and [RustFFT](https://github.com/ejmahler/RustFFT/blob/master/src/algorithm/good_thomas_algorithm.rs)
  separate Fourier factors for coprime lengths. For two **equal** radix
  digits the mixed phase survives. Restrict one low digit to a fixed
  fraction rather than performing a joint change of basis.
  [Mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Fourier/ZMod.html)
  and [SharedCurves](ThreeBody/SharedCurves.lean) supply finite Fourier
  inversion and orthogonality. R17's projection budget is for one
  grouping; the [pin](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  constructs a series and clock inverse for a single launch.
* **Decision.** Tune a visible line by similarity in steps `1/(Ld²)`,
  split its number and the date into two base-`d` digits, and test the
  resulting two Fourier factors. Target `ρ²+σ²≥4` for asymptotic width
  exponents in `d`. First check that normalization and rounding leave
  enough **distinct** rows, then that filtering keeps coherent amplitude
  with bounded loss in RMS. A vanishing fraction, a joint operation
  across sites or phase cancellation would invalidate the transfer.
  The labelling is a proof witness, not a costed launch encoder.

**Result.** [R17a](research/R17a.md) obtains the disk exclusion on
paper. Normalizing one line costs one dimension of packing; distinct
Fourier bins restore it after rounding. A short offset average and
restriction to `1/32` of one digit suffice for constant correlation.
The equal-radix mixed phase is small there. Feng's rectangle argument
applies after a local Fourier change of basis, using Thm 8.3 rather
than a congruence assumption on the physical data. Lean checks the
[finite estimates](ThreeBody/PairedCurves.lean) conditional on the
line and the external price comparison. The matched pairing already
compresses the selected ideal line; recovering useful labels for the
whole signal from launch remains open.

## TB-144 · Burrau from a finite escape state

**Before implementation, 19 December 2026.** Can a single outgoing
spatial state give the binary distance at a prescribed time without a
fixed eccentricity cap or fitted period?

* [Szebehely–Peters (1967), Fig. 8 and Table II](https://articles.adsabs.harvard.edu/pdf/1967AJ.....72..876S)
  estimate a period near 0.9 by integration. The pinned
  [kernel ledger](foundation/three-body-lean/BurrauKernel.lean) proves
  escape but its [terminal box](foundation/three-body-lean/ThreeBody/SpaceNewtonBurrauTest.lean)
  allows errors `10⁻⁴`. The independent
  [integer program](foundation/three-body-lean/checks/burrau/README.md)
  retains a much tighter box before printing the exit test; charge
  its 3,895 steps separately. The [timed Kepler theorem](foundation/three-body-lean/docs/Kepler.md)
  gives eventual tracking, not explicit numerical phase data. Rechecked
  upstream `c275f75a` and the pin's frame and perturbation identities.
* [Chazy (1922), pp. 79–82](https://www.numdam.org/item/ASENS_1922_3_39__29_0.pdf#page=52)
  uses the disturbing potential and convergence of elements.
  [Luo–Katz–Dong, §§2–3](https://arxiv.org/pdf/1601.04345) expand the
  potential and study short-period corrections to averaging for hierarchical
  orbits, focusing on a test particle. Neither supplies a finite error
  radius for this unequal-mass launch and date.
* [Corrected tides](COST.md#corrected-tides-and-replay-tb-53-and-tb-54)
  and [keplercert](cmd/keplercert) still charge cubic frequency drift
  and restrict eccentricity. [R7-tide](research/R7-tide.md) resolves
  the leading phase on a circular equal-mass binary with radial departure
  at `R≥2²⁰`; [R7-spatial](research/R7-spatial.md) concerns two bound
  orbits. [R7](research/R7.md) and the pin's [long-step draft](foundation/three-body-lean/docs/drafts/fast_forecast.md)
  compress multiple turns. Here seek one correction and a scalar inverse.

**Decision and failure test.** Subtract the instantaneous tidal potential,
restore its inner Kepler average and integrate the oscillatory quadrupole
by parts in a rotating frame. An anomaly average missing the physical
time weight leaves a cubic frequency error. Bound remainders without
inverse angular momentum and bracket the mean equation instead of
dividing by `1−e`. Fix absolute dates 1,000 and 10,000; test full width
below 0.25 at each from one integer prefix. Stop after these two queries,
reporting failure too. No samples after 72, date selection or tuning.

**Conditioning check before formalization.** The pin's
[radial cosine bound](foundation/three-body-lean/ThreeBody/SpaceFlyoutRadialHolder.lean)
has cubic constant 28 at eccentricity one. [Mean inversion](foundation/three-body-lean/ThreeBody/SpatialKeplerMean.lean)
for ellipses charges the inverse minimum derivative in the angle.
For the radius only, differentiate the normalized radius to power
`3/2` with respect to anomaly. Its derivative is bounded by `3/√2`
times the mean derivative, including at zero. The radial limit at
periapsis tests sharpness. No change to the numerical protocol.

**Result and recheck.** [R7-burrau](research/R7-burrau.md) gives a
paper `O(R₀⁻⁴)` frequency allowance from a finite outgoing state
under the stated expansion bounds. The [integer and rational replay](research/r7_burrau.py)
starts at rest and encloses `r(1000)` in `[0.736547,0.749320]`;
the width test fails at 10,000. Both include the same external 3,895
steps through 72. The frequency error budget `8.23·10⁻⁶` exceeds
the computed correction `2.79·10⁻⁶`. [Lean](ThreeBody/BinaryMoment.lean) checks the fast
primitive, integrated work and phase reductions and a radius inequality
with cubic constant `9/2` for all eccentricities through one. The pin's
radial inequality already gives the exponent at one. The Kepler mean
and averaging method are classical. This check supplies neither a
resolved nonzero rate shift nor an arbitrary-date algorithm at fixed
clearance. The coefficient of elapsed time still dominates.

## TB-143 · Launch-dependent equations and nonlinear returns

**Before implementation, 19 December 2026.** For the exact masses
`(20/7,2/7,20/7)`, can the coefficients of every gate in
[R26 §7](research/R26.md#7-differentiating-a-formula-chosen-at-just-one-launch)
be arbitrary complex constants at one generic spatial launch?
R26's counterexample rules out just counting parameter derivatives.

* [Singer Thm. 1.3.9 and Cor. 1.3.21](https://arxiv.org/abs/0712.4124)
  give Picard–Vessiot quotients and dimension over algebraically closed
  constants. [Casale–Weil Appendix B](https://arxiv.org/abs/1504.08134)
  compares higher variational representations.
  [Casale Thm. 2.4, Lemmas 3.3, 3.8](https://doi.org/10.5802/aif.2501)
  transfers solvability or bounded dimension via Malgrange isotropy.
  We need identities on subspaces of bounded **codimension**, relative
  to all shorter jets. [Gordienko §1 and Thm. 3](https://arxiv.org/abs/1106.3608)
  discusses alternating identities of representations. Here the matrix
  sizes stay fixed over growing commutative rings; insert arbitrary
  additional adjoints between the alternating slots.
* [Grotta-Ragazzo–Liu–Salomão (5.6)–(5.7)](https://arxiv.org/abs/2503.03226)
  and [R20a-drift (3)](research/R20a-drift.md) supply the quartic
  normal form. `KickDrift.twist` uses the opposite section. Recheck
  the quartic via the cubic generator and take the **radial** return
  with Cartesian vertical coordinates. Combine with the pole loops of
  [R26 §§2–4](research/R26.md) and the [isosceles reduction](research/R20a-window.md).
  [R25 §2](research/R25.md) already supplies a twelve-row rank witness
  after rescaling; global branch recovery is unnecessary.
* [Aparicio-Monforte–Weil §§3–5](https://arxiv.org/abs/0912.3538)
  uses reduced systems and effective field operations for an abelianity
  test. [ore_algebra](https://github.com/mkauers/ore_algebra/blob/a9bce94221c11ae142a0e95e26baa8987783d246/src/ore_algebra/analytic/analytic_continuation.py)
  continues a supplied operator along a path. The [pin](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  gives a nonlinear recurrence with a clock inverse;
  [PaperLib PV](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/FieldTheory/DifferentialGalois/PicardVessiot.lean)
  gives faithful constant matrix representations. Mathlib supplies
  `Matrix.stdBasis` and `Module.Basis.ext_alternating`. No evaluation
  of a particular monodromy matrix is required.

**Decision and falsifiers.** Transport shifted gates back to fixed
arguments before bounding their groups. Test the alternating identity
on the odd symplectic jets forced by the radial twist and conjugated
pole loops. Recenter via a constant-field isomorphism and differentiate
only relations expanded in the displacement parameter, after clearing
denominators. Reduce a maximal-minor basis before testing positive Witt
words. A zero cubic resonance, nontrivial earlier monodromy, loss of
bounded codimension or a surviving alternating identity would break
this proof. Check the rank test and the noncancelling words in Lean.
No extrapolation from the symmetric orbit alone.

**Conditional on PV transport, physical section and recentering.** [R27](research/R27.md)
excludes the tunable class on paper for this one mass triple at
each algebraically generic spatial launch. Shifted gates over a
commutative jet ring give an alternating identity on a PV subalgebra
of uniformly bounded codimension. The radial return has a nonzero
cubic resonance. Its conjugated pole loops fix earlier data and
generate all odd area-preserving section jets in Zariski closure.
Recenter relations over a new constant field, losing at most twelve
conditions, without assuming inclusion of specialized PV groups.
After valuation reduction a descending chain of quotient spaces
replaces the proposed pivot count. The [Lean proof](ThreeBody/ReturnIdentity.lean)
and [contract](scripts/contracts/ReturnIdentity.lean) check the
quartic reduction independently of the cited coefficients, the
matrix identity, the separating words with higher errors and the
chain argument. The analytic and differential Galois implications
remain paper proofs. Neither arbitrary mass triples nor individual
rational launches follow, and there is no cost conclusion.

## TB-142 · Fixed linear equations at implicit arguments

**Before implementation, 19 December 2026.** Can even one centered
coordinate at a generic launch be obtained locally by a regular implicit
system of fixed rational linear ODE gates, given the full halfway state?

* [Kirby §3](https://arxiv.org/abs/0810.4285) uses nonsingular implicit
  exponential systems. Our gates allow arbitrary matrix systems and
  ordinary initial matrices. [Casale Def. 3.4 and Thm. 3.6](https://doi.org/10.5802/aif.2501)
  concern Liouvillian towers and [Casale–Weil Thm. 1](https://arxiv.org/abs/1504.08134)
  assumes a threefold with invariant forms. Neither test directly
  addresses this implicit class on the centered twelve-dimensional space.
* [Mitschi–Singer Thms. 3.5, 4.2](https://singer.math.ncsu.edu/papers/monodromy.pdf)
  put monodromy in a parameterized group over extended differential
  constants and prove Kolchin density under regular singular hypotheses.
  We need an ordinary Zariski calculation at **one** eccentricity,
  relative to *all* jets of other samples. [R4 §2](paper/clock-obstruction.typ)
  gives the transverse equation; its global clock test does not address
  local implicit systems. [R24 §6](research/R24.md) separates states,
  not their launch derivatives; [R25 §8](research/R25.md) recovers
  branches given scalar readings, without constructing the scalar.
* The [pinned series](foundation/three-body-lean/docs/Series.md)
  uses a nonlinear recurrence and clock inversion;
  [ore_algebra](https://github.com/mkauers/ore_algebra/blob/a9bce94221c11ae142a0e95e26baa8987783d246/src/ore_algebra/analytic/analytic_continuation.py)
  needs an operator, path and accuracy for continuation.
  [PaperLib PV](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/FieldTheory/DifferentialGalois/PicardVessiot.lean)
  represents differential automorphisms by constant matrices for one
  derivation. Mathlib's `Derivation.MapCoeffs` treats polynomial
  coefficients; we need a second derivation moving even the complex
  initial values. None supplies an evaluation cost for an implicit root.

**Decision and falsifier.** Prove growth by the two pole loops of
the Euler normal equation. A varying product trace should generate the
whole truncated parameter ring by brackets. Express the second row
using the undifferentiated normal equation to save one time derivative.
Descend any generic relation by Taylor linear algebra, then take the
lowest order of its collected coefficients on a launch line. Check
that shorter samples have trivial loop action and absorb those leading
terms. Conversely subtract the argument response from a gate derivative,
then solve the augmented Jacobian. A constant trace, loss of a normal
column, or failure of specialization would invalidate this route;
finite relative transcendence degree would refute the growth claim.
Check the bracket and differential algebra in Lean; use no numerical
monodromy or inference from cost of printing derivatives.

**Conditional on physical monodromy and transport of independence.**
[R26](research/R26.md) argues on paper for
at least `3(N+1)` transcendence degrees for launch order `N+1`
and time order **one**, relative to all orders at any finite list
of shorter rational rates. Equation (2) reduces higher time derivatives
before changing the parameter. Integer powers and an open product of
shears replace the parameterized density theorem. At a single generic
launch, arbitrary scalar constants give a constant matrix correction;
the augmented Jacobian then bounds the number of independent rows.
The rational system in §7 shows why varying the equation defeats that
bound. Regular fixed formats at zero cannot cover a Zariski dense
rational set. [Lean](ThreeBody/ImplicitGate.lean) and the
[contract](scripts/contracts/ImplicitGate.lean) check the jet bracket,
series specialization, correction and finite budget; physical realization,
analytic continuation, generic transfer and constructibility remain
paper arguments. Neither R25's readout nor a general runtime bound
is needed.

## TB-141 · One Cartesian time jet and its branches

**Before implementation, 19 December 2026.** For each fixed positive
mass triple, can a projected position through seven time derivatives
plus energy and spin give finite inversion? Does one more derivative
separate the positive-sheet branches?

* [Sedoglavic §§2.3–2.4](https://arxiv.org/abs/math/0010045)
  gives the differential-field argument and Jacobian test for local
  observability. [Hong–Ovchinnikov–Pogudin–Yap §3.4](https://arxiv.org/abs/1801.08112)
  reduces global identifiability to generic finite truncations for
  rational ODEs. [The software comparison §§2–3](https://arxiv.org/abs/2207.09745),
  including ObservabilityTest and STRIKE-GOLDD, and
  [StructuralIdentifiability.jl](https://github.com/SciML/StructuralIdentifiability.jl)
  distinguish local and global tests. Here the reciprocal graph
  constrains initial values; a randomized generic-mass rank test
  would not certify every mass ratio or positive real multiplicity.
* [R1](research/R1.md) uses mixed launch derivatives for labeled
  recovery; [R10](research/R10.md) concerns their output cost.
  [R22b](research/R22b.md) uses the free limit for a Jacobi-field
  minor. The [pin's congruence theorem](foundation/three-body-lean/docs/SameMotion.md)
  uses three distance records and allows changes of frame. Here we
  first need to force the distances to stay fixed as the projection
  varies. Use [R16b §1](research/R16b.md) for the missing Gram entry
  and [R24 §4](research/R24.md) with [Bruns–Julliard-Tosel](https://doi.org/10.1023/A:1008346516349)
  for constants of the generic field, not a classification of
  commuting vector fields. Compare [Morales-Ruiz–Simon §2](https://doi.org/10.3934/dcds.2009.24.1225)
  on variational equations and first integrals.
* Mathlib's [MapCoeffs](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Derivation/MapCoeffs.lean)
  handles differentiation across separable extensions. Use ordinary
  [ramification of discrete valuations](https://stacks.math.columbia.edu/tag/0EXQ)
  on an axis parameter curve and [regular functions on a proper
  curve](https://stacks.math.columbia.edu/tag/0BUG) for its logarithmic
  rates. These tools do not by themselves exclude moving collisions.

**Decision and falsifier.** Adapt the Story's free-flight witness to
zero axial spin, keeping full rank there by differentiating on that
invariant hypersurface. Reflect and perturb to test real nonuniqueness
at seven. For eight vary the projection in the generic correspondence.
Use Jacobi fields at the fixed copy to control the other body's
position at moving places. Exclude moving zeros and poles of lengths
by angular momentum and the virial identity, then use Gram rigidity
and the vector acceleration map. A surviving moving divisor breaks
the route; an extra dominant conjugate refutes the branch claim.
Check exact algebraic steps in Lean; no orbit or numerical rank
experiment.

**Result and second check.** [R25](research/R25.md) gives rank twelve
and an open set of genuine positive ambiguity at seven, then complex
degree one modulo equal hidden masses at eight, on paper. The finite
truncation agrees with the identifiability criterion; the branch
proof uses neither generic masses nor software output. For an
independent check of the use of Bruns in the virial step, reuse
[R22b's free-flight singularity comparison](research/R22b.md):
differentiate the three virial rows once, divide by the gravity
multiplier, and test each incident square-root singularity. A nonzero
common annihilator in the free limit would invalidate that shortcut.
The [contract](scripts/contracts/ScalarJet.lean) checks the physical
free-row kernel and orientation implications, not the moving-place
or generic degree arguments.

## TB-140 · Algebraic relations at synchronized dates

**Before implementation, 19 December 2026.** For each fixed positive
mass triple and a generic centered spatial launch, does the pair at
`t,2t` have *any* equation beyond the two separate orbit ideals?

* [Villarino, Definition 1](https://arxiv.org/abs/1212.6471) uses
  two independent arguments. [R16p](research/R16p.md) uses analytic
  halving with other geometry, and [R23](research/R23.md) varies
  endpoints for all durations. None requires algebraic duplication
  in the original coordinates. [Ax's differential theorem](https://doi.org/10.2307/1970774)
  ([statement](https://arxiv.org/abs/1603.04712), Thm 2.1) can test
  eccentric Kepler phases, but generic Newtonian coordinates have
  no supplied exponential presentation.
* Use the [Julliard-Tosel statement of Bruns](https://doi.org/10.1023/A:1008346516349),
  including **time**, for three bodies in dimension three. It controls
  algebraic integrals on full phase space. Poincaré's small-parameter
  obstruction ([Féjoz §9](https://www.ceremade.dauphine.fr/~fejoz/Articles/Fejoz_2014_nbp.pdf))
  and the variational Galois test in [Maciejewski–Przybylska–Combot
  §1](https://arxiv.org/abs/2502.01426) for planar levels concern
  other integrability hypotheses. Even Bruns alone gives no theorem
  on products at shared energy and angular momentum.
* [Jaoui–Moosa §6](https://arxiv.org/abs/2207.07515) gives the
  needed product criterion. The proof of Thm 6.2, Fact 6.4 and the
  argument of Thm 6.8 give a translation factor in the nonorthogonal
  case with no first integrals. [Eagles–Jimenez Cor. 3.8 and §5](https://arxiv.org/abs/2409.01863)
  give the scalar tests on affine space; the constrained fiber is
  not given as affine space. Check abelian targets separately by
  projecting to configurations and then to lengths. Test additive
  time by Bruns and exponential time by a valuation at spatial infinity.
  Still needed: pass from **independent** products to the same seed.
* [TB-124](#tb-124--selecting-orbit-equations-from-one-launch),
  [Binyamini Cor. 1](https://arxiv.org/abs/1406.1858) and
  [Post.py](https://github.com/micheleatunifi/postconditions/blob/cc6e9fff2ac5f607eec86ddbf59c07528dd38068/Post.py#L319-L355)
  give bounded-template methods (contact bound or check ideal
  stabilization). Use 42 variables and quotient by independent
  one-copy rows. Neither a software cap nor a finite rank proves
  all-degree absence. The [pin](foundation/three-body-lean/docs/SideRecord.md)
  compares distance histories at equal rates. Mathlib's
  [differential rings](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Derivation/DifferentialRing.lean)
  express a constants hypothesis; the product test needs an external proof.

**Decision and falsifier.** On the generic fiber use both launch and
time derivations. Freeze one sample by subtraction, then use absence
of new constants on the shorter independent product to separate the
frozen coefficients. Iterate; freeze the date last. A new rational
constant on a required product breaks this argument; a nonzero mixed
class for a generic seed refutes the conclusion. Check exact
implications in Lean, stopping at the algebraic inputs. No orbit
experiment or inference of evaluation cost.

**Result.** [R24](research/R24.md) gives `d=r=8` on paper for each
mass triple at launches algebraically generic over the masses. The
same tensor argument works for every finite list of distinct rational
rates, with the date separated last. It uses the **proof** of
Jaoui–Moosa Thm 6.2 to obtain a fundamental image, not the
no-fibrations hypothesis of Thm 6.8 on gravity. The valuation works
at fixed generic energy and spin. The [contract](scripts/contracts/Synchronized.lean)
checks independence of products conditional on the rational constants
tests. The finite-degree version reaches dense rational inputs for
rational masses; the all-degree generic theorem does not select one.

## TB-139 · Lambert vectors for spatial gravity

**Before implementation, 19 December 2026.** At each fixed positive
mass triple, can the endpoint momenta of *all* ordinary connecting
arcs annihilate a common change of triangle shape?

* [Albouy–Zhao §§1a, 2a](https://arxiv.org/html/1910.05391v1) require
  exactly this all-arc pairing (Def. 1.8). First variation gives
  fixed-time action invariance; changing time or energy needs the
  qualifications in Props. 1.10–14. Rotations are trivial (Def. 1.16).
  Their (2.2) uses a conserved eccentricity vector for **one** centre.
  [Darboux inversions §6 and discussion](https://arxiv.org/html/2201.00808v2)
  concern reparametrized arcs, with energy and domain caveats.
  [PyKEP's constructor](https://github.com/esa/pykep/blob/631c6ed33866e3df19f42b4609635349deafb6e0/src/lambert_problem.cpp)
  uses both ends, time, sense and revolution cap to solve a numerical
  Kepler problem. TB-1 does not supply the second end.
* The chord average and higher short-action expansion are established:
  [Makri–Miller](https://doi.org/10.1016/0009-2614(88)80058-7),
  [de Gosson §2.2](https://www.mdpi.com/1099-4300/20/11/869),
  [Gough, Thm 8](https://arxiv.org/pdf/2501.06979). Keep ends fixed
  as time shrinks. Derive convergence locally off collision and the
  vector force products directly; a scalar variance formula won't do.
* [R19 §1](research/R19.md), [R2](research/R2.md) and
  [LaunchVariation.endpoint](ThreeBody/LaunchVariation.lean) use a
  graph or a tangent; [R3](research/R3.md), TB-6 and
  [R16b](research/R16b.md) read one-time data. TB-4 tests two-time
  commutation, TB-124 cuts off polynomial *launch* ideal tests. The
  [pin](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  supplies a series and clock inverse from initial state. None of
  those implications determines the common two-end annihilator.

**Decision.** Compute the endpoint rows by the rescaled Dirichlet
equation and first variation. Midpoint reversal reduces the leading
minor to constant and first displacement jets. To avoid an exceptional
mass locus, take the algebraic limit of two nearly null complex edge
directions with unbounded mutual product. Their shared-body force
survives after mass scaling. The first missing implication is rank nine
of this limit; transfer requires a justified polynomial identity from
real triangles, not a claim of complex physical flights.

**Result.** [R23](research/R23.md) gives a paper obstruction for
**each** positive triple. The normalized diagonal minor of orders
0–8 is nonzero in the limit. On a unit arc of the scale the midpoint
Gram matrix has a real realization. Polynomial continuation in the
test directions and analytic continuation in scale therefore force
a nonzero real minor. The chord domain is connected. This is stronger
than the order-two failure of the six Kepler readings: *any* common
differentiable reduction of the short actions needs nine scalars.
The force product at a shared body, absent from the one-center problem,
survives in the limiting equations. [Lean](ThreeBody/Lambert.lean)
checks the implications and the [exact arithmetic](ThreeBody/LambertJet.lean);
the [contract](scripts/contracts/Lambert.lean) keeps the physical jets
and complex comparison as premises. This does not address the cost
of choosing or solving a fixed-time phase from launch.

## TB-136 · Fixed launch, two unknown frequencies

**Before implementation.** Can we solve for the frequencies *to all
orders* from two conjunction lengths, so the same nonconstant shape
can be read at every signed physical date?

* [Moulton 1906 §§2–4, (3)–(9),(21)](https://doi.org/10.1090/S0002-9947-1906-1500767-1)
  already treats three finite masses and convergent series for
  synodically periodic solutions. He fixes both mean angular motions
  from observations or assumptions. [Lyapunov 1896 §§1–2](https://arxiv.org/abs/2012.00534)
  establishes convergence for Hill's limiting lunar equations.
  [Hadjidemetriou 1979](https://doi.org/10.1017/S0074180900012432)
  describes continuing circular planetary orbits from small masses.
  Periodicity in a rotating frame is classical.
* [Shadowhusky's solver](https://github.com/Shadowhusky/three-body/blob/1ff679cc77bab43ce6cf255d43176a5af4c600b5/research/proof.py)
  verifies a supplied shooting box and rational rotation fraction by
  Arb integration. The [pin](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  gives an implicit clock, not this Fourier inverse. [R7-spatial](research/R7-spatial.md)
  has an integrated defect at fixed separation. Mathlib's Banach
  theorem and higher-order Schwarz lemma can turn a quadratic residual
  bound into a quantitative contraction without orbit data.

**Decision.** Use the [tagged launch convention](COST.md#contract-tb-10).
Fix actual lengths `1,2k²`, not periods. Recover the perpendicular
speeds as part of the construction; do not assume they are rational.
Exploit equal inner masses to exclude the resonant first harmonic.
Invert the remaining pairs with two derivatives gained and use the
means to determine the clocks. Prove an explicit disk, price exact
coefficient construction and replay, and test the leading force,
same-launch isolated shift, and signed much longer dates at fixed `k`.
Wrong slopes, inconsistent enclosures or loss of phase falsify the
readout. Stop there and at repository checks. No orbit fitting.

**Result.** [R7-lock](research/R7-lock.md) recovers the two clocks
from actual conjunction lengths on a tagged branch, with numerical
disk `2^−18` and polynomial bit cost for all dates and precisions
on paper. This quantifies an inverse problem on the classical family,
not a new existence claim for relative-periodic solutions.
[Lean](ThreeBody/LockedClock.lean) checks the paired response and
the contraction theorem. [Tests](cmd/tidalclock/lock_test.go) resolve
the velocity corrections at 800 bits and compare both signs of
`2^771,2^2048` at 68 bits with a separate binomial expansion and
decimal angle reduction. A first harmonic from independently varied
launch data would meet a zero determinant in this construction.

## TB-133 · Spatial clocks through secular change

**Before implementation.** Can an eccentric, mutually inclined pair
of ellipses change shape by a fixed amount while a launch-only formula
retains *absolute* Cartesian accuracy through growing numbers of
outer returns?

* [Zhao §§2.3, 3, Prop. 3.1](https://arxiv.org/abs/1308.5529) already
  eliminates the two rapid angles asynchronously to any fixed order.
  His Delaunay chart stays away from circular and horizontal ellipses.
  The near-identity estimate for the complete map is too coarse to
  insert the initial actions unchanged into both Kepler frequencies.
  [Avendaño Camacho et al. §3, Thm 5.2](https://doi.org/10.1088/1751-8113/46/39/395201)
  give an intrinsic primitive for periodic Hamiltonian actions. Use
  two such actions on the Cartesian pairs, without eliminating nodes.
* [Tremaine (5),(22),(64)](https://arxiv.org/abs/2304.01257) and
  [Luo, Katz and Dong §III](https://arxiv.org/abs/1601.04345)
  explain the nonlinear quadrupole correction and errors made by
  bare double averaging. [kozai](https://github.com/joe-antognini/kozai/blob/6a133e0/kozai/delaunay.py#L398)
  integrates secular elements without both mean anomalies. The pin's
  [ellipse solver](foundation/three-body-lean/ThreeBody/SpatialKeplerInverse.lean)
  proves inverse properties by choice. [R7-return](research/R7-return.md)
  keeps the launch correction but uses a planar spin identity.

**Decision.** Put `d=R^(−1/2)`. Recover the inner and outer launch
actions to leading orders `d⁶,d⁴` separately. Fold the resulting
frequency changes into one Cartesian slow Hamiltonian. Check whether
outer homogeneity cancels the double average in its phase coefficient.
Require normalized errors `O(d²)` inside and `O(d³)` outside on a
fixed slow interval, including the unequal-mass term and outer recoil.
Check the phase transfer in Lean. Test the lift at an exact inclined
launch with nonzero eccentricity derivative and against the circular
coplanar coefficients: a missing mean, wrong sign or loss of an
invariant falsifies the calculation. Stop after these and repository
checks. No integration of a comparison orbit or priority claim.

**Result.** [R7-spatial](research/R7-spatial.md) gives the action
shifts separately and absorbs both into a lifted quadrupole field.
Outer homogeneity leaves `−3A₀/P₀` in the explicit phase term
(`A₀` is the inner average at the actual outer launch). The slow
comparison keeps recoil and the outer position scale. The
[classical strip map](https://arxiv.org/abs/2103.12839) is used
only after removing both rapid clocks. The resulting polynomial
bit cost through `log log R` secular units is on paper; increasing
the series order alone does not remove the physical defect at fixed
`R`. [Lean](ThreeBody/SecularClock.lean) checks the transfer estimates.
[Exact tests](cmd/tidalclock/spatial_test.go) recover the coplanar
coefficients, the inclined eccentricity slope and conservation through
degree four. Signed finite readout passed; it is an estimate.

## TB-129 · Two physical clocks through repeated outer returns

**Before implementation.** Replace departure in [R7-tide](research/R7-tide.md)
by prograde coplanar circular Jacobi launch at the Kepler speeds.
Can we skip `Θ(R^(3/2))` outer returns through `R³` and still give
vanishing absolute error on all three bodies? This tests a mechanism
for eliminating accumulated spin error without assuming decay.

* [Georgakarakos §§2–3, (1)–(5),(24)–(26)](https://arxiv.org/pdf/1408.5462)
  treats the same initially circular geometry. The short-period
  eccentricities use fixed Kepler phases and the secular part uses
  averaging. In our normalization the outer short-period coefficient
  is `3/(16R²)`. [Borkovits et al. (19)–(35)](https://www.aanda.org/articles/aa/pdf/2003/06/aah4008.pdf)
  derive eclipse timing corrections, highlighting that near-zero
  eccentricity cannot simply be dropped from the clock. Neither
  comparison supplies uniform Cartesian error at our physical date.
* [kozai's Delaunay code](https://github.com/joe-antognini/kozai/blob/6a133e0/kozai/delaunay.py#L398)
  evolves secular variables. The pinned
  [reaction split](foundation/three-body-lean/ThreeBody/SpaceFlyoutCoulombReaction.lean)
  is an exact vector identity, but its flyout estimates use escape.
  [TidalClock](ThreeBody/TidalClock.lean) charges absolute residual
  spin variation times the horizon. That estimate alone loses the
  oscillatory cancellations needed here.

**Decision.** Work at the true longitudes. Integrate the finite
eccentricity modes with their nonzero unperturbed divisors, charging
the difference of the two instantaneous rates. Use exact total energy
and angular momentum to solve for the inner spin algebraically up to
quadratic eccentricity error. Subtract the derivative of radial
momentum and a bounded relative-angle primitive in both clocks.
Check the launch coefficient, outer phase, signed dates and rejection
at one exact rational scale; a missed correction or altered replay
accepted falsifies the implementation. Stop after these checks and
repository gates. No orbit samples. No priority claim.

**Result.** [R7-return](research/R7-return.md) uses the actual
longitudes in all six modes. The outer circular harmonic has the
`3/16` coefficient above; the inner rate contains a launch term
`9 cos(2Δ₀)/4` and a mean term `−1` in units of `R⁻³`. Two rotations
give `O(1/R)` joint absolute error through `R³` on paper, with
conservative `O(N⁴)` bit cost for `N` input bits. Unlike TB-126 the
outer orbit returns; unlike the secular codes the output includes
both phases. [Lean](ThreeBody/ReturningClock.lean) checks mode, spin
and clock reductions. Signed [formula and replay checks](cmd/tidalclock/main_test.go)
passed at `R=2^101`. The proof uses coplanarity and small eccentricity,
not general secular stability or a fixed launch at unbounded dates.

## TB-137 · A fixed kick beyond the first phase correction

**Before implementation, 18 December 2026.** Can we keep the
[three clocks](research/R20a-kick.md) or the [whole-shell rows](research/R20a-window.md)
for one fixed rational kick at arbitrarily late dates?

* [Grotta-Ragazzo–Liu–Salomão §5 (5.1),(5.6)–(5.7)](https://arxiv.org/pdf/2503.03226)
  gives the quartic Hamiltonian and a nonzero twist, and produces
  periodic orbits on each small level. Neither that result nor
  the reduction of [Santos (3)–(6)](https://arxiv.org/pdf/2501.03517)
  places this rational launch on a torus. Use the ordinary Moser
  invariant curve theorem as stated in [Dolgopyat Prop 3.3](https://math.umd.edu/~dmitry/BBNotes.pdf),
  on an iterate with order-one twist. Compare the small-twist
  form in Prop 3.2 and [Huang et al. §6](https://arxiv.org/pdf/1606.08938).
  We need one barrier in a specified annulus on **each** small energy,
  not positive measure in the full phase space.
* [Kick.1](cmd/kickclock/main.go) rejects dates beyond `14/e²`.
  The [pinned virial identity](foundation/three-body-lean/ThreeBody/SpatialVirial.lean)
  includes a time change. Here physical time and the canonical
  action primitive matter. The [local KAM work](kam/SpatialKAM/)
  uses different planetary data. [R20 §5](research/R20.md#5-a-width-obstruction-even-with-linear-growth)
  counts switches by **varying scale**. Its [Lean count](ThreeBody/EndpointRelation.lean)
  can be used at fixed scale if a phase gap is proved on the actual
  shell, even without a monotone frequency map.

**Plan.** Trap the kick's radial action at `O(e⁴)` using a disk
return map, including times between iterates. Subtract bounded
derivatives from the physical angular speed using homogeneity.
Compare the quartic drift with that of a planar start at identical
energy and spin. Check both time signs, possible cancellation of
the quartic term, the disk interior and the distinction between a
single launch and all allowed joins. No numerical experiment.

**Refinement before the all-order transfer.** The generating
functions of Grotta-Ragazzo et al. §2 work at each fixed order
here. [Effective stability Thms 2.1–2.2](https://arxiv.org/pdf/2601.18268)
prices finite times and an action correction. We can instead try
two separating curves on the same energy, above and below the
actual radial action at spacing `h^k` (`h=e²/42`, fixed `k≥3`).
[Kick.forced_law](ThreeBody/KickNormal.lean) gives the nonzero
leading free radial displacement needed to keep these annuli away
from the origin. Check the accumulated loss over `O(h^−k)`
returns and pull the bounded canonical primitive back into the
decoder. The desired error is `O_k(h^k(1+|T|))`, not a convergent
infinite normalization or arbitrary precision at fixed kick.

**Local version.** The concurrent [TB-135](research/R20a-split.md)
`SplitNormal.cubic` coefficients agree with both first derivatives
of the quartic loss under `x=R/2, y=J/42`. That comparison separates
axial clocks at comparable amplitudes on inverse-square times.
Try the same fixed-position arc here with `|s|≤h^l` on either side
of this kick. Convexity selects an endpoint and differentiation of
the finite normal-form clock at constant energy tests whether
`k=2l+3` suffices to force horizontal winding even that locally.
This uses no derivative of a limiting rotation number.

**Result.** [R20a-drift](research/R20a-drift.md) uses two curves
of the iterate. Uniform confinement of both actions is enough for
each fixed order. It yields a positive `251ε⁴/144256` correction
to clockwise drift, a wrong direction at some integer date in
every sufficiently long block, and degree growth even on the
local arc. [Basu Thm 2.27](https://arxiv.org/pdf/1409.1534)
extends the last argument to thin relations of fixed dimension.
[Lean](ThreeBody/KickDrift.lean) checks the transfer estimates
and sign count; the canonical charts, invariant curves, physical
application and bit work are on paper. Unlike [TB-136](research/R7-lock.md),
the velocities are prescribed rationals. The barriers furnish
neither a phase solution through that point nor bounds uniform
in normalization order.

## TB-132 · Arbitrary precision on the inverse-square kick window

**Before implementation, 18 December 2026.** Complement TB-131:
at `|T|e²≤14` can one get all `p` bits even below any fixed
normal-form error? Require one procedure from the rational launch
and date; include all constrained starts when joining two blocks.

* [Santos (3)–(6)](https://arxiv.org/pdf/2501.03517) gives the
  isosceles reduction. [Grotta-Ragazzo–Liu–Salomão §5](https://arxiv.org/pdf/2503.03226)
  treats the elliptic equilibrium through quartic Hamiltonian order.
  A fixed normal form alone cannot price unbounded output precision.
* [Amini et al. Thms 3.1, 3.4](https://arxiv.org/pdf/2207.07755)
  give geometric finite-section convergence with a restricted time
  or dissipativity. [Boreale–Collodi §3](https://arxiv.org/pdf/2606.24473)
  track degree increments of polynomial fields. Here the two
  oscillators are neutral, the reduced field analytic, and absolute
  estimates on its quadratic part lose the inverse-square scale.
  [Taylor–Fourier (8)–(14)](https://arxiv.org/pdf/2406.03124)
  compares a periodic time expansion with averaging. Our two linear
  frequencies are incommensurable. No periodic mesh is given.
* [TaylorSeries.jl `pow!`](https://github.com/JuliaDiff/TaylorSeries.jl/blob/master/src/arithmetic/power.jl)
  supplies the usual nonzero-constant power recurrence, not a
  long-time disk. The pin's [SpatialAxisExpansion](foundation/three-body-lean/ThreeBody/SpatialAxisExpansion.lean)
  treats pair expansion; [PlanetaryBlocks.normal_tail](ThreeBody/PlanetaryBlocks.lean)
  needs a complex bound. [TB-125](research/R20a-ellipse.md) keeps
  the triangle shape fixed. [TB-127](research/R16w.md) uses an
  additional high-order hypothesis or a different planetary grid.

**Decision.** Prove a uniform complex disk in scaled starts by
opposite-mode cancellation in the reversible cubic normal form.
Use it to bound all powers of the original finite jet matrix, with
a linear orientation sector. Round after each square. Check the
product drift, the angle integral, the exact energy domain, arbitrary
joins and intermediate word lengths: losing any one would invalidate
this route. No numerical experiment is needed.

**Result and review.** [R20a-window](research/R20a-window.md)
gives polynomial bit cost on paper for all `p`, both signs,
`0<|ε|≤1/4`, `|T|ε²≤14`. The symmetry, spin, center and energy
equations keep all valid intermediate states in the same real
domain. The proof gets the same clockwise rate `1−ε²/14` as
[TB-131](research/R20a-kick.md), but uses neither that approximation nor a computed normal
form as data. The essential extra step over the finite-section
comparisons is a complex start disk through this entire window.
An arbitrary complex pair need not be conjugate: bound its product
**before** its amplitudes, and subtract `2u'` in the orientation
rate before estimating its integral. A real energy bound alone
would not suffice. Matrix overflow constants may depend badly on
time for exact low-jet identification; only the disk bounds enter
the precision estimate. Substituting a generic exponential matrix
norm estimate here would lose polynomial cost.

[Lean](ThreeBody/KickWindow.lean) checks these reductions including
the coefficient implication and rounded ladder. Six residuals
per level close enlarged joins, with changing polynomial features.
The complex normalization, physical table construction and bit
counts remain paper proofs. This does not treat a fixed nonzero
kick at unbounded dates or remove the need for an invariant
reduction in general motion.

## TB-135 · Two actions at fixed energy

**Before implementation, 18 December 2026.** In the massive isosceles
system of TB-131, allow *both* reduced oscillators to have arbitrary
small initial phases and comparable amplitudes. Does a launch-only
answer still have `O(e²)` joint error through `14/e²` when `e` is the
largest initial displacement or speed? Can a join use the actual
actions at its own starting state, rather than a frozen common split?

* [Grotta-Ragazzo–Liu–Salomão §5 (5.1),(5.6)](https://arxiv.org/pdf/2503.03226)
  already give the whole reduced quartic Hamiltonian, including the
  mixed derivative. [Bambusi, Theorem 2.4](https://users.mat.unimi.it/users/bambusi/pedagogical.pdf)
  gives finite normalization and near-identity changes. Here `1,√6`
  are nonresonant; long action stability at sufficiently small radius
  is expected. [Caracciolo–Locatelli](https://doi.org/10.3934/jcd.2020017)
  give computer-assisted Lie-series bounds for stability in other
  Hamiltonians. We need explicit full-state error including the
  unreduced longitude, rational inputs and costs for arbitrary joins.
* [KickClock](ThreeBody/KickClock.lean) and [Kick.1](cmd/kickclock/)
  treat radial displacement of order `e²`; their axial action estimate
  from energy fails at comparable amplitudes. [R16w](research/R16w.md)
  compensates shear for variations, not an action-varying binary
  relation. The [pinned axis estimates](foundation/three-body-lean/ThreeBody/SpatialAxisExpansion.lean)
  concern separation, not two oscillatory actions.

**Decision.** Solve the quadratic and cubic polynomial identities in
physical variables. Use skew rotation to bound squared-norm drift
before integrating the shear. Test a separate angular primitive against
energy through cubic order. Require quartic rate residuals, a closed
box and a doubling budget charging the changed midpoint frequencies.
Check identities exactly and check the signed decoder on equal-energy
splits, arbitrary phases, replay and domain rejection only. A surviving
cubic angular drift or an order-`e` joint error would defeat the method.

**Concurrent comparison.** [TB-132 §§1–2,6](research/R20a-window.md)
already admits different splits on a whole energy shell. It uses
opposite modes to prove complex width, then growing jet matrices
for arbitrary precision. Here we can reuse its exact real energy
and shell. We seek explicit start-dependent frequencies, a three-row
shear bound and cubic-bit executable evaluation at the stated error.

**Result.** [R20a-split](research/R20a-split.md) matches the two
reduced frequency rows of (5.6). Equal-energy launches already give
axial unit rotations separated by more than `3/2`. A cubic energy
truncation and radial boundary term recover physical longitude.
[Lean](ThreeBody/SplitClock.lean) checks transport and the change
of angle at a join. Three rotations give `O(e²)` joint error at
`O(N³)` bit cost on paper. The [signed checks](cmd/kickclock/split_test.go)
include arbitrary displacements and the two energy splits. The
coordinate count is fixed, the optional row test degrees grow.

## TB-131 · Shape change on the inverse-square kick time

**Before implementation, 18 December 2026.** Keep TB-122's masses
and clockwise launch. Give the middle body relative axial speed `e`,
compensated for zero momentum. Can one resolve the resulting angular
shift, vertical oscillation and joint state through `|T| e² ≤ 14`
using only the launch and date? Can arbitrary constrained joins share
the same clocks?

* [Santos §2 (3)–(6), §§6–7](https://arxiv.org/html/2501.03517v2)
  gives the invariant system and linear frequencies `1,√6` at mass
  ratio ten. That paper varies the Euler eccentricity for parametric
  stability; our small parameter is a velocity normal to a circular
  launch. [Grotta-Ragazzo–Liu–Salomão §5, (5.1)–(5.6)](https://arxiv.org/pdf/2503.03226)
  compute the quartic normal form near this minimum to obtain Hopf
  links. Nonresonant finite-order normalization is expected here.
  Neither periodic-orbit existence nor a formal frequency coefficient
  supplies a uniform physical error for this prescribed launch and
  the unreduced rotation. No priority claim for the normal form.
* [Pinned isosceles estimates](foundation/three-body-lean/ThreeBody/SpatialAxisExpansion.lean)
  control separation and expansion for a different system. The
  [ellipse proof](ThreeBody/EndpointEllipseCell.lean) has exact Kepler
  phase and fixed gap ratios. [TidalClock](ThreeBody/TidalClock.lean)
  uses cancellation on departure. Its [integer rotation](cmd/tidalclock/arithmetic.go)
  and [ellipse replay](cmd/ellipse/phase.go) price large arguments;
  neither supplies a clock on repeated shape oscillations.

**Decision.** Scale radial displacement by `e²`, height by `e`, remove
quadratic vertical forcing first, then solve the two oscillator and
azimuth homological equations. Use energy to freeze the surviving
vertical action up to `O(e²)`. Require pointwise rate defects `O(e⁴)`
and additive budgets through doubling, including arbitrary middle
states. Check polynomial cancellations exactly; for software check
launch, both signs, the one-radian shift and domain rejection, stopping
there. A residual at order `e²`, unbounded radial scale or joint error
comparable with the kick would defeat this argument.

**Result.** Both reduced shifts agree with (5.6) after action and
time normalization; see [R20a-kick §3](research/R20a-kick.md#3-two-more-cancellations-close-the-box).
We obtain these and the physical rotation shift in `e²`,
the radial forced response and a uniform
joint `O(e²)` bound. Energy fixes the action to the needed order on
the entire guarded set. In contrast with [TB-129](research/R7-return.md)
there is no large separation, and the third mass crosses the outer
plane. In contrast with the periodic-orbit results, the initial
velocity is prescribed, and the final angle is in the original frame.
[Lean](ThreeBody/KickClock.lean) checks cancellation, accumulation
from local estimates and rounded joins. The Newtonian estimates,
continuation, physical decoding and [arithmetic](cmd/kickclock/) are
paper proofs. The join rule uses circular residual tests directly;
the outer hull enlargement of TB-125 is a different question.

## TB-125 · Four features on an eccentric Euler ellipse

**Before implementation, 18 December 2026.** TB-108 review 6985 asks
for compact features at growing dates. [The symmetric reduction, §2
eq. (1)](https://arxiv.org/html/2501.03517v2#S2) gives the effective
central mass `m_middle+m_outer/4`. [Zhou–Long](https://arxiv.org/abs/1510.06822)
study linear stability of elliptic Euler orbits. Here the three masses
stay positive; the launch is exact and every join is on its invariant
ellipse. The pin's [Kepler inverse](foundation/three-body-lean/ThreeBody/SpatialKeplerInverse.lean)
proves a continuous inverse with the correct derivative by classical
choice. [REBOUND](https://github.com/hannorein/rebound/blob/fbc838abcb9cec8bdea27c828631697b03f90ac0/src/tools.c)
uses floating Newton steps in `reb_M_to_E`. [keplercert](cmd/keplercert/README.md)
replays a scalar distance bound; [EulerCircle](foundation/EulerCircle.lean)
uses an affine decoder. [R21](research/R21.md) precludes exact linear
evolution with polynomial readout of all squared distances here.

**Decision.** Use two real polynomial approximations of mean phase
at each end, and invert nonlinearly. Prove the actual `6·4+1` outer
test, join arbitrary enlarged links and budget the readout via inverse
chord distance. Generate a separate rational rotation ladder and
check a final scalar fixed-point residual. Verify the discrete
identities on both signs and zero and reject a corrupted ladder or
inverse; stop there. This tests the general constrained phase criterion
at a varying radius and speed, without assuming stability off the leaf.

**Result.** [R20a-ellipse](research/R20a-ellipse.md) uses four real
polynomial features at every depth. Lean checks signed Newtonian
motion and the actual trial given algebraic coverage and truthful
decisions. Direct readout from local rounding bounds and a scalar
residual bypasses both assumptions. The paper verifies coverage,
integer error budgets and costs and gives an isolated-pair comparison:
removing the middle mass changes a bounded ellipse to escape. The
Go checker replays rational rotations and one residual for the full
state. Increasing eccentricity needs a different inversion budget;
changing shape remains open. No binary cost theorem for the generic
masked trainer follows from the specialized replay. Unlike the
departing third body in [R7-tide](research/R7-tide.md), this comparison
uses the same recurrent launch at arbitrarily large dates and precision,
at the cost of exact symmetry.

## TB-121 · Simultaneous margins for endpoint rules

**Before implementation, 18 December 2026.** Does a short arbitrary
passing record force the separations of [R20a §14](research/R20a.md#14-r20a-h--discovering-inequalities-from-rule-failures)?
[Atserias–Müller §1](https://arxiv.org/abs/1904.02991) motivate
measuring search against the shortest proof; their hardness result
is for Resolution. [Awerbuch–Kleinberg Prop. 2.5](https://www.cs.cornell.edu/courses/cs683/2007sp/papers/OLSP.pdf)
uses optimization over a fixed compact set. [Kafle–Gallagher §3](https://arxiv.org/abs/1412.1154)
use widening thresholds, and [Eldarica](https://github.com/uuverifiers/eldarica/blob/9c3addbebf8f7f201f7bf6d65d77e43d97122201/src/main/scala/lazabs/refine/RefineTemplate.scala#L38-L60)
refines spurious paths with interpolants. They do not price a uniform
buffer for all positive rules of a dyadic ladder.

[Maghenem–Ghanbarpour Theorem 2](https://arxiv.org/abs/2208.11364)
construct a differentiable barrier under robust safety and separation
of the closures; [Fantuzzi–Goluskin Theorem 2.1](https://arxiv.org/abs/1907.10997)
use finite-time auxiliary functions with continuation assumptions.
The pin's [survival neighborhood](foundation/three-body-lean/docs/drafts/condition_distance.md)
concerns physical starts. Here even two **unreachable** successive
links must compose. [EndpointRobust](ThreeBody/EndpointRobust.lean)
gives a ball after every admitted cell, whereas [Hull.witness](ThreeBody/EndpointHullPower.lean)
needs a gap in polynomial values on all targets.

**Decision.** First isolate the metric question. Thicken domains
existentially and require links universally for nearby old starts
and nearby valid ends. Spend a decreasing reserve with each join.
Use a fixed refinement of the old cell to handle equality in room
or safety at a new dyadic radius. Test separately whether a metric
buffer of polynomial *bit length* pays an inverse-polynomial *value*
gap. These are different requirements even in one dimension.

**Result.** [Joint metric buffers](research/R20a-buffer.md) work at
linear bit cost. Quadratic separation and first acceptance follow with
exponential inverse gap. The Chebyshev comparison there rules out
generic amplification from metric room alone, not alternative ladders.

## TB-126 · A resolved tidal phase from finite separation

**Before derivation.** Reviews TB-108/6985 and TB-1/6983 ask for a
physical gain at growing dates. At tensor index one the literal §17
grid has `42+2^42` features. Its conditional decision bound leaves
construction, exact decisions, arithmetic and temporary storage open.
Can we skip revolutions with a provably *wrong* isolated binary answer?

* [Heggie §2](https://arxiv.org/abs/astro-ph/0512504) uses first-order
  quadrupole energy exchange in an adiabatic encounter from infinity.
  Our initial section is at finite separation on the outgoing leg;
  a boundary term can survive even on a circular osculating orbit.
  [Luo, Katz and Dong §§3–4](https://arxiv.org/abs/1601.04345)
  retain short-period effects for hierarchical systems with a bound
  outer orbit. [kozai](https://github.com/joe-antognini/kozai/blob/6a133e0/kozai/delaunay.py)
  integrates secular elements. We need all Cartesian components at a
  given physical date, including an absolute bound on the distant body.
* The pinned [corrected energy](foundation/three-body-lean/docs/PairEnergy.md)
  and [phase theorem](foundation/three-body-lean/docs/Kepler.md)
  give asymptotic rates, not the launch values of the limiting
  frequency and velocity. [AA](foundation/three-body-lean/docs/drafts/fast_forecast.md)
  treats multirevolution steps; [R7](research/R7.md#separating-a-fast-binary)
  uses a compressed turn history. [TB-51](foundation/Survivor.lean)
  bounds the discrepancy from the launch ellipse. Its error grows
  like time divided by separation squared. [TB-53](foundation/CorrectedTide.lean)
  and [TB-54](cmd/keplercert/README.md) already achieve
  `O((1+t)/R³)` at fixed box bounds for the inner distance. This
  does not shrink at `R³` and a circular radius loses the phase.

**Decision.** At separation `R` start with a unit circular relative
clock and an outward third body. Target times through `R³` and an
error tending to zero. Extract the initial oscillatory torque term
and the mean outer quadrupole impulse using derivatives of quadratic
moments. Use radial momentum to remove first-order radial oscillations
from the angle. Both the retained spin and the outer velocity need
errors smaller than `R⁻³`; a mere bound of that order fails the test.
Use direct formulas and explicit remainder inequalities, with no
orbit sampling. This tests the physical clock for one escaping
cluster, not recurrence of all bodies. No priority claim.

For equal inner masses write `h` for projected specific momentum,
`p` for inverse cube monopole separation, `a,b` for projections of
the inner radius and its quarter turn on the departure direction.
Then `h' ≈ 3pab`, `(a²−b²)' ≈ 4ab`, `(ab)' ≈ −(a²−b²)`. Differentiate
`h−3(p(a²−b²)+p'ab)/4` before taking absolute values. Use the
[existing comparison lemma](ThreeBody/PowerStability.lean) twice.
For the outer impulse use the derivative of `a Jx + b x` to remove
the fast part of `a x`. Check the phase and transverse impulse on
one exact oblique launch at `R³`; a wrong sign, an out-of-bound
value or acceptance of changed data falsifies the implementation.
Stop after these checks and the repository gates.

**Result.** [R7-tide](research/R7-tide.md) retains the boundary term
and the averaged outer impulse. At `t=R³` the phase discrepancy from
isolation tends to `36/25` radians on an oblique family and the full
state error tends to zero. Unlike TB-53 this resolves phase and controls
the distant position, under narrower mass and launch conditions. Unlike
R7 it does not encode turns; it also does not give arbitrary precision
for one fixed launch. [Lean](ThreeBody/TidalClock.lean) checks the
scalar reduction. The Newtonian and arithmetic estimates are on paper.
The [replay tests](cmd/tidalclock/main_test.go) passed for the formula
at `2⁶⁰`, including its transverse impulse, time reversal and rejection.

## TB-124 · Selecting orbit equations from one launch

**18 December 2026.** Can we price the equations for the relative
checker without pricing every intermediate subspace in [R20a §16](research/R20a.md#16-one-equation-space-for-all-nonzero-dates)?

* [Boreale Thm 1 and §5.1](https://arxiv.org/abs/1708.05377) already
  recover all valid instances of a polynomial template given the
  vanishing ideal of the initial variety, and the least invariant
  ideal containing them. [Post.py](https://github.com/micheleatunifi/postconditions/blob/cc6e9fff2ac5f607eec86ddbf59c07528dd38068/Post.py#L319-L355)
  tests both vector space and ideal stabilization, with a warning
  path at the iteration cap. [Simmons–Platzer Thms 48, 96 and §5.2](https://arxiv.org/abs/2301.10935)
  characterize and compute the largest invariant inside prescribed
  equations. The invariant-core operation is established work.
* [Binyamini Cor. 1](https://arxiv.org/abs/1406.1858) and
  [Lemmas 5, 20–21](https://arxiv.org/abs/1510.00120) give a local
  cutoff, the derivative matrix and minor estimates. No constructible
  orbits assumption is needed for this local use. Compare the
  [launch ideal](paper/launch-rows.typ#L83-L104) and
  [first nonzero coefficient](paper/restart-tube.typ#L255-L281).
  Crucially [Novikov–Yakovenko Thm 4 and §2.4](https://doi.org/10.5802/aif.1683)
  also bound **ideal** stabilization for one seed and, via Hermann,
  degrees in a polynomial combination. Both are polynomial in degree
  at fixed dimension. Singly bounding contact would not give that
  combination.
* The pin's [five derivatives](foundation/three-body-lean/docs/SideRecord.md)
  compare two physical motions. Here we need equality with zero for
  arbitrary lifted polynomials. Locally [Relative.restrict](ThreeBody/EndpointEquations.lean#L203-L249)
  and [check_iff](ThreeBody/EndpointRelative.lean#L28-L71) separate
  narrowing the test from propagation of the narrower set.

**Decision.** Compute a rational kernel at the algebraic launch.
Double a common budget for derivatives and polynomial multipliers,
checking each basis row independently. Use the resulting invariant
core in the proof, so the three-slot checker need only see the
low-degree basis. Compare with the original caps by inclusion, not
equality. See [R20a-jet](research/R20a-jet.md) for the paper bit bound
and the remaining problem of finding short relative inequalities.

## TB-123 · Finite linear dynamics for one launch

**18 December 2026.** [TB-7](#tb-7--a-universal-linear-position-predictor)
varies the launch. [TB-122](research/R20a-circle.md) actually uses a
single rotation. Can one choose a different linear system for each
launch and still read all three squared distances polynomially?

* [Belyaev Thms 2.1–2.2, Remark 4.1 and §7](https://doi.org/10.2298/TAM160126010B)
  studies entire solutions of a relative system and discusses passage
  to classical coordinates. This is a close precedent for the position
  consequence. Entire **squared lengths** alone do not give entire
  relative vectors or inverse distances by taking square roots.
  [Moeckel Thm 1 and the opening calculation](https://www-users.cse.umn.edu/~rmoeckel/research/Saari3BP7.pdf)
  characterize constant inertia. [Yu–Zhang Thm 2 and the remark after its proof](https://arxiv.org/abs/1306.1047)
  treat one common sinusoidal frequency in the positions, including
  a trigonometric-polynomial potential. Here even constancy of the
  potential must be derived. [Luo](https://arxiv.org/abs/2304.01004)
  extracts Fourier coefficients after numerical propagation.
* [Brunton et al. §3](https://arxiv.org/abs/1510.03007) and
  [Sankaranarayanan Thm 2.5](https://arxiv.org/abs/1204.4347) explain
  invariant observables and closure within a template. Equilibrium
  counting is [not a general obstruction](https://arxiv.org/abs/2306.15126).
  [CLUE Algorithm 1](https://arxiv.org/abs/2004.11961) and
  [implementation](https://github.com/clue-developers/CLUE/blob/0576e9b8477bc511e3fea29a3c296c5d30b688aa/clue/clue.py#L2661-L2695)
  retain prescribed linear measurements under reduction; the reduced
  field can still be nonlinear. [PyKoopman](https://github.com/dynamicslab/pykoopman/blob/8872d149d96539de5527eda291a7fbbdb3729c4b/src/pykoopman/koopman.py#L225-L302)
  predicts with a fitted model and inverse observable map. A general
  inverse need not be polynomial.
* [Mourrain Thm 3.1](https://arxiv.org/abs/1609.05720) characterizes
  finite Hankel rank by polynomial-exponential series.
  [Pan–Duraisamy Thm 1](https://arxiv.org/abs/1902.05198) instead use
  a uniformly sampled periodic signal. [PronyMethod.jl](https://github.com/IlianPihlajamaa/PronyMethod.jl/blob/2a132488dffee18f9db43313f8881a6725b8510e/src/Prony.jl#L46-L96)
  builds a prediction matrix from samples. The [pinned side test](foundation/three-body-lean/docs/SideRecord.md)
  determines histories among Newtonian solutions, without giving a
  linear recurrence for the derivatives.

**Decision.** Use Lagrange–Jacobi, a rescaling of separated groups
and a polynomial identity eliminating square-root signs. Combine with
the local contact bound above to exhibit finite rank witnesses from
the launch. [R21](research/R21.md) gives the paper argument and a
precision-dependent obstruction. It does not exclude R16's variable
matrices or nonlinear decoding.

## TB-116 · Arbitrary affine probes after fixing the date

**Before implementation, 18 December 2026.** Can an executable
derivative query have exactly the ordinary signed domain, even
for two arbitrary rational perturbations of the physical state?
[R19g](research/R19g.md) checks derivative tickets but the witness
changes the time interval with precision. The complete direct
[five-integer guard](ThreeBody/ClippedState.lean) covers states
and uses real tests. The newly merged [R20f](research/R20f.md)
instead gives an executable rational state search. Its
`Plan.guarded` bounds every implicit polynomial start and
`Budget.advance` compares with an exact cell, but neither conclusion
by itself bounds the derivative of the terminal physical map.

As in TB-113, [Wilczak–Zgliczyński (27)](https://arxiv.org/pdf/0704.0720)
and [CAPD's Hessian call](https://github.com/CAPDGroup/CAPD/blob/99f53fd7a6fb9087c9f83f7e1ce15c2fbcc138bb/capdDynSys/include/capd/poincare/TimeMap.hpp#L185-L197)
propagate jets; the [pinned local flow](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/UniformFlow.lean#L17-L25)
provides continuity on a short interval. We need a radius computed
from the launch and a successful test, not a propagated jet or an
unspecified neighbourhood.

**Decision.** Use R20f at the center. Transfer its guard to exact
mesh starts, apply Schwarz on unit balls there and pay a geometric
loss per cell. Bound the complex reciprocal lift of an affine plane
on a smaller explicit ball. Identify every real point by prefix
continuation. Use R19g's Cauchy bound to choose a rational rectangle
and four higher-precision R20f calls. Prove termination on the full
ordinary domain and the physical error, without pricing this fallback
as a solution of R19f's polynomial width problem.

**Result and recheck.** [R19h](research/R19h.md) proves the exact
domain, fixed-patch accuracy for all precisions and convergence in
Lean. The guard yields `3/2` spare room at each exact start; using
a half-unit ball rather than a unit ball leaves room for the
short-map analyticity test. The executable rational program uses
neither a Hessian jet nor the semantic tests of R19g. The four
value searches terminate by R20f, after ordinary existence for
their shifted launches is proved. No unproved coverage or search
theorem enters the implication. The loss `(8R)^N` and R20f's
expanded polynomials keep the efficiency question open. R20g's
scalar list lower bound does not settle Newtonian bit complexity.
The subsequent [R20h](research/R20h.md) bounds serialized table
length for each fixed launch and date. R19h uses R20f directly;
the four shifted launches vary with precision. A table-size
transfer would require a common bound for that family.
`EndpointStencil.sample_bits` checks one part of the comparison:
the four calls request at most `b₀+4p` bits for a fixed center
plan and pair of directions, by scaling the area and the tolerance.

## TB-113 · From signed endpoint tests to an actual mixed derivative

**Before implementation, 18 December 2026.** Does an accepted
endpoint record, with real chord and sample tests, imply the
existence and accuracy of a mixed *Newtonian* derivative? The
question concerns soundness. It should not take smoothness of the
terminal map, bounds for its variations, or a trajectory as input.

* [Wilczak–Zgliczyński (27)](https://arxiv.org/pdf/0704.0720) and
  [CAPD TimeMap](https://github.com/CAPDGroup/CAPD/blob/99f53fd7a6fb9087c9f83f7e1ce15c2fbcc138bb/capdDynSys/include/capd/poincare/TimeMap.hpp#L185-L197)
  propagate jets on successive steps. [Pinned `flow_family`](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/UniformFlow.lean#L17-L25)
  supplies a continuous local endpoint. Neither gives this implication
  from two-point tests. TB-108 builds physical value records under
  explicit learner hypotheses. Its tests do not bound variations.
* [PredictionStep](ThreeBody/PredictionStep.lean) gives the actual
  signed one-cell map, [PredictionDrift](ThreeBody/PredictionDrift.lean)
  its general complex quadratic estimate. [EndpointBuffer](ThreeBody/EndpointBuffer.lean)
  assumes smoothness and composition bounds. [EndpointArea](ThreeBody/EndpointArea.lean)
  assumes mixed variation and sample errors. The missing proof is
  precisely the derivation of these estimates and identification of
  the map on an open patch, not just at four rational points.

**Plan.** Use two real chords for the real and imaginary parts of
a complex direction. Reset the linear term and use the quadratic
tail to pass an analytic ball through each doubling. Apply Cauchy
and [Mathlib Schwarz](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Schwarz.lean#L189-L208)
to the chart composition. Use the exact-law lemma and the prefix
argument to connect it to signed physical motion. Include a
nonconstant passing family and an independent statement check.

**Result and recheck.** [R19g](research/R19g.md) proves the
implication and compiles a nonconstant local family to finite data.
Unlike a propagated jet, the two derivatives in the independent
[contract](scripts/contracts/ProbeArea.lean) come from the unique
physical map on an open rectangle. No `flow_family` regularity upgrade
or learner hypotheses are assumed. The chart language uses guarded
radicals and the law has rational coefficients. Acceptance is semantic,
not an implemented real decision procedure. The nonzero local witness
uses chart acceleration and its interval may depend on precision.
R19f's width-to-search and bit estimates remain paper results.

## TB-110 · Second derivatives from a thin endpoint fit

**Before implementation, 18 December 2026.** Can [R19e §6](research/R19e.md)
pay for the probe area from [R20c §1](research/R20c.md)'s value
and residual fits, without assuming second-response fits?

* [Wilczak–Zgliczyński §6.1, (27)](https://arxiv.org/pdf/0704.0720)
  compose higher variations across integration steps; [CAPD](https://github.com/CAPDGroup/CAPD/blob/99f53fd7a6fb9087c9f83f7e1ce15c2fbcc138bb/capdDynSys/include/capd/poincare/TimeMap.hpp#L185-L197)
  moves a Hessian. [Pinned BJ](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/polynomial_collapse.md)
  bounds time-cell fits. None of these costs uses only a ladder
  of real value relations. [EndpointConstraint.corners](ThreeBody/EndpointConstraint.lean)
  divides by a square, [EndpointBuffer.first_jet](ThreeBody/EndpointBuffer.lean)
  by a length. With value noise `dη` the distinction matters.
* [R16g §§2–3](research/R16g.md) and [ReturnSource](ThreeBody/ReturnSource.lean)
  control exact complex itineraries by suffix defects given
  all-duration tangent control and a high-order test with
  horizon-polynomial response bounds. [R16h §4](research/R16h.md)
  uses uniform state fits across queries in the paired case.
  R20c's first-response bounds can instead be `2^poly(n)`, and
  its rational correction is a discrete map with singular derivative.
  No inverse of that derivative is available. [R16-P](research/R16-P.md)
  prices the two-radius expansion once an ambient tube is known.

**Plan.** Use a long tangent and a short transverse increment on
one ladder, enclosing the whole rectangle rather than assuming the
unknown carrier is testable. Separately use analytic approximants of
the dyadic maps, linearized about real cuts, and transport their
defects from the source. Check if a real mesh tangent bound suffices
to recover a fixed reserve for both normal directions; derive that
bound from state width when it holds across queries. Distinguish
this from the open single-ladder implication and from TB-107's
question about omitting first-response width.

**Result and recheck.** [R19f §2](research/R19f.md#2-more-area-on-one-ladder)
encloses a rectangle of sides `r,r²` in a tube of thickness
`O(r²)` when one direction is tangent. The noise is divided by
`r³`, leaving a positive power of the tube radius after paying
for the normal remainder. The ambient reset still uses short
chords. This is an endpoint calculation, unlike stepwise jet
propagation in (27). For two transverse directions, §§3–4 use
R16g's source telescope with a cutoff-independent bound on the
Taylor polynomials, then R19e's fixed reserve. This requires
polynomial-in-`n` real tangent growth at **all mesh lengths**,
implied by uniform state width across rational dates, not given
by multiplying the individual ladder bounds. It retains the
dyadic residual fits even when there is no paired reduction.
The scalar guard of [R20d](research/R20d.md) controls distance
without resolving the direction of a normal perturbation. Its
size estimate alone cannot be substituted for the four narrow
endpoint enclosures here; see the rotating example in its §1.
[Lean](ThreeBody/EndpointArea.lean) covers mixed area, pairing
and normal propagation with given subproduct bounds. The complex
extension, physical application and cost analysis are on paper.

## TB-115 · Expanded endpoint lists cannot have a polynomial term bound

**Question before implementation, 18 December 2026.** Can the
symbolic endpoint search of [R20f](research/R20f.md) satisfy a
uniform polynomial bound on expanded polynomial size or bit work?

* [R20f](research/R20f.md) and [EndpointSquare](../ThreeBody/EndpointSquare.lean)
  define the executable semidecision by repeated flat substitution
  `replace` and additive even-power guards. They prove exact-domain
  termination and physical correctness in Lean but explicitly leave
  compression open.
* [R20e](research/R20e.md) and [R20a](research/R20a.md) obtain
  compression from analytic carriers/tubes; [R16e](research/R16e.md)
  gives cell-wide intervals. Those descriptions are not inputs to
  R20f's list arithmetic.
* [R5](research/R5.md) and [R17](research/R17.md) bound different
  queries/representations and do not directly bound R20f's expanded
  `Map`.
* The elementary composition degree fact is classical; the decision
  here is to isolate the exact consequence for the actual Lean
  representation before attempting a circuit/analytic replacement.

**Decision and result.** Use the scalar quadratic map `x ↦ x + x²`
inside the same `Map`/`Poly` representation. Prove in Lean that
`EndpointSquare.build` has at least `2^(2^(2^j))` syntactic terms
after `j+1` squarings, and its safety observable with exponent `e`
has at least `2^(e * 2^(2^j - 1))` terms. For any univariate polynomial over `ℚ` of degree at least two, any
expression tree computing its `N`-fold composition has at least `N`
nodes, and the additive guard polynomial of degree `e * d^j` also
needs at least `j` nodes (`circuit_size_ge_iterate`,
`guardPol_natDegree_succ`, `circuit_size_ge_guard`). A separate
shared-register DAG circuit induction (`runGates_degree`) gives the
same gate lower bounds without double-counting shared gates
(`dag_circuit_size_ge_iterate`, `dag_circuit_size_ge_guard`). This
rules out uniform polynomial list-size and symbolic circuit
compression for the scalar map and its guard, but not launch-specific
evaluation, analytic compression, or the Newtonian endpoint search
itself. The degree-two threshold is sharp in node count: affine maps
have a fixed five-node expression for every iterate (coefficient bit
lengths are not charged in that count). Exact rational readout at
`1/2` also needs at least `N-2` numerator bits after `N` iterations
(`iterRat_num_ge`), so exact rational evaluation cannot be polynomial
in the squaring depth either. [Lean](ThreeBody/EndpointCompression.lean) ·
[R20g](research/R20g.md).

## TB-58 · Signed prediction across repeated returns

**Lean target, 18 December 2026.** Drop the lattice bound in
[R14a](research/R14a.md) for two frequencies and polynomial real
variational growth. Require one launch-only machine and a polynomial
bit bound per fixed launch. This item remains open.

* [Gelfreich–Vieiro Thm 2.10 and Cor. 2.11](https://arxiv.org/pdf/1711.01983)
  interpolate near-identity maps on a neighbourhood. A small displacement
  along the section does not bound the off-torus derivative. The
  [pinned size integral](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/intrinsic_length.md)
  charges elapsed time on compact orbits.
* [Costin–Costin Props. 2.1–2.2](https://arxiv.org/pdf/math/0608413)
  address asymptotic recurrence solutions under root hypotheses.
  [Bostan–Gaudry–Schost pp. 1777–78](https://mathexp.eu/bostan/publications/BoGaSc07.pdf)
  count exact base-ring operations on a square-root scale.
  [FLINT 3.3.1](https://github.com/flintlib/flint/blob/v3.3.1/src/acb_hypgeom/pfq_sum_bs.c)
  uses binary splitting with unit leaves. We require absolute errors
  and all contiguous subproducts, at polynomial cost in the digit length.
* [ReturnBoxes](ThreeBody/ReturnBoxes.lean) and
  [IntervalReset](ThreeBody/IntervalReset.lean) give local estimates.
  [BlockArc](ThreeBody/BlockArc.lean) gives signed physical soundness
  with a kernel bound; [the machine contracts](scripts/contracts/Machine.lean)
  distinguish checking from construction. Neither supplies the required
  constructor. Formalize the two-copy cover and the passage from
  discrete bounds to a signed physical answer. Keep sampling, construction
  and cost obligations explicit. Only checked Lean proofs count here.
* For the sampling step, [ReturnSampling.disk and norming](ThreeBody/ReturnSampling.lean)
  already implement the three-lines and Schwarz estimates for one
  holomorphic function. Use a cosine parametrization of short intervals
  and apply them to ordered words acting on real unit vectors. Require
  a bound on a complex extension of **one** step only. The new
  [endpoint search](ThreeBody/EndpointSearch.lean) proves termination
  on ordinary dates but does not give the requested polynomial time.
* For the final digit at zero or sufficiently small drift,
  [Higham–Knight §2](https://eprints.maths.manchester.ac.uk/345/1/0616025.pdf)
  analyse repeated multiplication and explicitly exclude binary powering.
  [FLINT `arb_mat_pow_ui`](https://github.com/flintlib/flint/blob/v3.3.1/src/arb_mat/pow_ui.c)
  squares for one exponent. Neither is an all-subword acceptance test.
  Use the existing [dyadic rounding](ThreeBody/BlockRun.lean) and
  [grid bounds](ThreeBody/BlockBits.lean) to guard a table of squares,
  prove success from bounded exact powers, and transfer the resulting
  bound to small detuning. This leaves general variable strings open.
* Check whether vanishing total drift alone could justify this last
  replacement. [Borichev, pp. 2–3](https://arxiv.org/pdf/math/0304199)
  writes the iterated shear as a sum over a rotation and builds slow
  growth for one map. [PredictionShear](ThreeBody/PredictionShear.lean)
  bounds the sliding direction. Neither compares two **adjacent**
  runs as the rotation varies. Test that implication in Lean with a
  fixed sine shear and increments between `1/d²` and `2/d²`. The
  scope is a uniform matrix lemma, not a Newtonian lower bound.

**Recheck.** [ReturnPower](ThreeBody/ReturnPower.lean) verifies binary
squaring, all-run error transfer and the total wire size of the tested
tables. [ReturnShear](ThreeBody/ReturnShear.lean) proves that every
constant step fails the transfer gate in the stated example. Extending
the check to arbitrary digits must retain the phase variation or use
additional dynamics. [R20h](research/R20h.md) bounds table sizes for a
fixed date; it supplies neither the missing uniform bound nor TM2 time.

## TB-105 · Local probe domains from a coarse endpoint proof

**Before implementation, 18 December 2026.** Can [R19d](research/R19d.md)
use [R20b](research/R20b.md) without isolating the entire launch
constraint? Require real tests, precise costs for arbitrary requested
accuracy, and a distinction between tangent upper and inverse bounds.

* [Wilczak–Zgliczyński §§4–5](https://arxiv.org/pdf/0704.0720)
  propagate higher variations by step enclosures and composition.
  [CAPD TimeMap](https://github.com/CAPDGroup/CAPD/blob/99f53fd7a6fb9087c9f83f7e1ce15c2fbcc138bb/capdDynSys/include/capd/poincare/TimeMap.hpp#L185-L197)
  moves a second-order jet. [Pinned BJ](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/polynomial_collapse.md)
  fits functions on time cells. None of those steps supplies room
  for chord tests on discovered endpoint domains.
* [R20a §§2–4](research/R20a.md) proves margin around hidden sets
  and learns values by a determinant table. [EndpointDomain](ThreeBody/EndpointDomain.lean)
  checks nesting and admitted middles, **not** their interior.
  [EndpointLeaf](ThreeBody/EndpointLeaf.lean) allows restriction
  after learning. [R19d §2](ThreeBody/EndpointConstraint.lean)
  resets on entire chart boxes. A singleton or a patch seam defeats
  the direct inference. [R16f §4](research/R16f.md) controls a
  damped ambient flow; the constraint kernel need not integrate to
  a regular leaf. Its residual hypothesis is one-sided.
* [Basu Thm 2.27](https://arxiv.org/pdf/1409.1534) bounds both
  degrees and bit heights after elimination in fixed dimension.
  [Viterbo Thm 2.17](https://www.imo.universite-paris-saclay.fr/~claude.viterbo/Cours-M2-2021/Quanti-chapters.pdf)
  and R19d give completion by a finite menu, but compactness alone
  does not price a shrinking least gain.

**Plan.** Keep a coarse ambient domain list. Dilate it by two radii
per level decreasing toward the top. Refit independently to high
precision. Require both children of the larger neighborhood to
start in the smaller one, so curvature on the former suffices to
reset on the latter. Use either regular exact charts or a separately
checked auxiliary field. Bound menu margins by elimination, then
shrink the phase chart. Use R20b's original tube hypotheses and
rational laws; TB-103 and TB-104 are separate changes to those inputs.

**New input during the work.** [R20c §§1–4](research/R20c.md)
and [EndpointLadder](ThreeBody/EndpointLadder.lean) now project each
short step by a rational correction before doubling. The map fixes
the exact zeros; the derivative of the correction is identity on the
kernel there. Its first-order fit is on a tube of radius proportional
to `d`, to error `dη`. That does not support fixed-domain refits to
arbitrary precision. Test the same collars with chord length a small
multiple of `d`, shrinking `η` separately for a **first** jet. The
action-drift application in §5 does supply arbitrary-order precision
on fixed domains. Keep its quantifiers separate.

**Result and recheck.** [R19e](research/R19e.md) obtains a buffer
at radius `ρ/[8(4L)^m]` from the original ambient discovery reserve
`ρ`, before leaf restriction. No new fine separators are needed.
An auxiliary check gives the kernel response even at a singular
zero. Regular local charts allow physical probes throughout. R20b's
rational-law tube and the drifting R20c grid allow second derivatives
and, with a lower tangent gain, phases on shrinking patches. At
R16f rank equality the inverse estimate follows from the tangent
and dual blocks. On R20c's invariant-carrier width alone the ratio
argument pays for **one** derivative. It does not pay for the area
in a mixed difference. [Lean](ThreeBody/EndpointBuffer.lean) checks
the two-collar inequalities and induction given differentiability
and chain-rule bounds; specialization, search and costs are on paper.

**Recheck after TB-104.** [R20b v2 §6](research/R20b.md#6-exact-constraints-and-a-fixed-launch)
now supplies the missing power-basis cost and single-root guards for
the damped field. For the auxiliary interface the jet itself needs
the field, unlike the physical-only base of `EndpointAlgebraic.sound`.
Use the same divided Lie coefficients before evaluating at a start
and specialize at the same isolated root in the collar tests.

## TB-102 · Admissible probes and a physical phase on a constraint

**Before implementation, 18 December 2026.** Can [R19c](research/R19c.md)
avoid its 18 independent launch shifts on an exact invariant manifold,
even when the restricted form vanishes? Require a phase giving **all**
physical coordinates on the manifold, with no promise about Newtonian
derivatives normal to it.

* [R20 §§3–4](research/R20.md) learns uniform *values* on an
  isolated analytic translation by fitting on the constraint.
  [R10](research/R10.md) has an exponentially large transverse
  derivative on such a circle. [R12](research/R12.md) controls
  constrained variations under a rank test but does not complete a
  physical phase. [Pinned SpatialRun](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialRun.lean#L18-L32)
  propagates four regularization identities, not derivatives of
  arbitrary invariant leaves. [CAPD TimeMap](https://github.com/CAPDGroup/CAPD/blob/99f53fd7a6fb9087c9f83f7e1ce15c2fbcc138bb/capdDynSys/include/capd/poincare/TimeMap.hpp#L191-L239)
  carries higher jets by integration.
* [Viterbo Thms 2.14, 2.17](https://www.imo.universite-paris-saclay.fr/~claude.viterbo/Cours-M2-2021/Quanti-chapters.pdf)
  gives Witt extension even for a degenerate restricted form.
  [Weinstein](https://doi.org/10.4310/jdg/1214435995) concerns
  isotropic neighborhoods and symplectic normal bundles. Neither
  supplies a finite choice with certified conditioning from noisy
  intrinsic jets. [R2](research/R2.md) supplies the action on the
  graph. [Glau–Mahlstedt Thm 2.1](https://arxiv.org/pdf/1611.08706)
  estimates tensor interpolation in value. Need simultaneous
  two-derivative control and rational synthesis.

**Plan.** At every doubling bound the next curvature by the chain
rule in local graph coordinates, then reset the first derivative
bound by a noisy chord test. Construct the scalar on a projected
leaf by the action plus a linear normal term and a free quadratic.
Use Witt extension only to prove some finite quadratic choice
works. Certify and fit the scalar with real jet tests and the
[R20a dictionary](ThreeBody/EndpointDomain.lean). Price the chart,
preprocessing and readout separately from the ambient flow.

**Result and recheck.** [R19d](research/R19d.md) uses only intrinsic
chords. The reset keeps the next curvature scale at `3M²` times
the old one; the third derivative fits its square. The R20 §4
application requires an isolated **valid** manifold and uniform
diameters on it at every level. For each fixed such analytic
translation the cost is polynomial in date length and precision.
Witt applies even to limits of the tangent frames, giving uniform
conditioning by compactness without any ambient limit. The finite
Hessian menu and exact primitive give a symplectic extension, not
the transverse differential in R10. Smaller complex ellipses control
two derivatives; the R20a dictionary fits derivative rows directly.
[Lean](ThreeBody/EndpointConstraint.lean) checks the chord, curvature,
mixed difference, completion and selection reductions. The geometric
and cost theorems are on paper. [R16g](research/R16g.md) uses higher
real derivatives on a possibly nonalgebraic closure; neither its
width result nor [R20b §6](research/R20b.md#6-exact-constraints-and-a-fixed-launch)
by itself certifies the buffered charts used here.

## TB-100 · Endpoint derivatives from real pairs

**Before implementation, 18 December 2026.** Can the newly available
[R20a](research/R20a.md) real endpoint proofs replace [R19b](research/R19b.md)'s
complex history check for the whole phase, not just its state readout?

* R20a §§1–4 and [Pass.prefix](ThreeBody/EndpointDomain.lean)
  control the ordinary chain from one start. The construction works
  on sets with no known interior radius. Try a centered launch box
  at the top and local two-copy secants on dyadic relations. §5 gives
  a gain on a wider tube than the accuracy radius. Real decision
  stays fixed-dimensional ([Basu Thm 2.27](https://arxiv.org/pdf/1409.1534)).
* [Wilczak–Zgliczyński §1, (2)–(4)](https://arxiv.org/pdf/0704.0720)
  integrate variational equations with derivative enclosures;
  [CAPD TimeMap](https://github.com/CAPDGroup/CAPD/blob/99f53fd7a6fb9087c9f83f7e1ce15c2fbcc138bb/capdDynSys/include/capd/poincare/TimeMap.hpp#L113-L239)
  transports jets. [Shadrin §1](https://arxiv.org/pdf/1210.7708)
  bounds intermediate derivatives given a higher derivative bound.
  Neither that hypothesis nor a long variational enclosure is
  supplied here. [Pinned BJ §§2–3](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/polynomial_collapse.md)
  uses derivative and disk bounds for cell trials, not this transfer.
  [LaunchVariation.wronskian](ThreeBody/LaunchVariation.lean#L126-L139)
  preserves the mass pairing, hence controls inverse by forward norm.

**Plan.** Bound true finite differences at every prefix by following
the bits of its length in the proof only. In variation of constants
the unknown inverse fundamental matrix has norm linear in the
unknown forward norm. Bootstrap the latter from bounded real probes
and a quadratic force remainder. Certify the phase and Hessian by
real tests against the resulting derivative intervals. Recheck R20a
normal and width margins, the unknown-domain issue, and all bit losses.

**Result and recheck.** [R19c](research/R19c.md) obtains the R19b
phase on the same spatial grid without any time arrays. Its Jacobian
test uses 18 real secants. In the inverse variational frame only
the quadratic force remainder survives; symplecticity closes the
bound without Shadrin's higher-derivative input or CAPD's variational
integration. The real gain needed for the pairs is **not** implied
at the required scale by the abstract R20a promise; its §5 planetary
tube proves it. Only tiny shifts vary the center velocity. Extra
variables in the real tests are fixed in number. The [Lean file](ThreeBody/EndpointProbe.lean)
checks prefix descent and the short-cell bound given graph comparison,
and the inverse-frame estimate. Synthesis, Newtonian specialization,
analytic margins and bit work are paper proofs. [R16f](research/R16f.md)
gives a shared approximation under different hypotheses, not the
probe-domain discovery needed beyond these cells.

## TB-119 · One binary search for both regimes

Can one machine inherit every early block success and still answer every
ordinary spatial query? [Van der Hoeven–Schost §5](https://www.texmacs.org/joris/mmeval/mmeval.html)
counts base-field operations on tensor grids; their introduction expressly
excludes index manipulation. TB-117 pays for the rational tables but not
their construction. The pinned [SpatialForecast](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialForecast.lean)
relates event membership and position certificates given formula data.
[Mathlib](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Computability/TuringMachine/Computable.lean)
counts `step` calls of a finite stack machine. Our `BlockComplete` implements
the verified learner in that model but its termination bound needs a
finite-horizon promise. `PredictionTarget.Paid` supplies successful
indices on the R16c grid; this gives no general coverage theorem.

Decision: pair a tensor plan with a unary resource cap in the scheduler
index. Saturate a scalar majorant before creating a table. Implement the
Taylor, interpolation, guard and output programs with `Scope.Has` and
`Link`, charging all failed rounds. Try the ordinary block index in the
same round. Derive a polynomial in input length plus either success
index, and use compactness only to pay for the tensor branch at fixed
dates. This does not give a small cap as physical time grows.

Converse check: `Engine.restart` spends a step per rejection. In
Mathlib's deterministic semantics a terminal configuration cannot
precede a longer successful prefix. Hence a return in `t` steps has
a hit by index `t`. With the chosen preflight, a tensor hit needs
`|T| ≤ 2^n ≤ cap ≤ index`. This would force an early block success
for any sub-`|T|` run of this scheduler; it is specific to the schedule.
The concurrent TB-108 `Mesh.first` uses exact real sign decisions
and does not provide a binary time bound for those decisions.

Result: [R20i](research/R20i.md) pays for the arithmetic, indexing,
control flow and output in the finite-stack model. Unlike the field
operation and serialization bounds, `Machine.universal` relates
the physical endpoint to a timed run. `PredictionTarget.full_grid`
uses TB-73's Lean theorem, including its charge for all attempted
certificates, to transfer the R16c date range to that same machine.
`tensor_only` isolates the table program. The lower bound on its
schedule explains why fixed-date polynomial time alone cannot give
the growing-date result.

After integrating TB-98, `ReturnCell.Geometry.promised` supplies
`Uniform.Promised 9 2` for the given launch and direction with one
height before all dates and precisions. `Guarantees.recurrent`
specializes the same machine to these hypotheses. TB-98's separate
inertial program also handles geometry given only after centering;
our direct specialization assumes geometry on the supplied query.

## TB-117 · Exact endpoint tables at fixed dates

**Before implementation, 18 December 2026.** Can the same signed
endpoint and power checks be stored in polynomially many bits in
precision on each fixed ordinary input, including unsuccessful trials?

* [Van der Hoeven and Schost, §§1–3](https://www.texmacs.org/joris/mmeval/mmeval.html)
  give multipoint evaluation and interpolation on subsets of tensor
  grids, counting base-field operations. [Interpolations.jl](https://github.com/JuliaMath/Interpolations.jl/blob/master/src/Interpolations.jl)
  implements separable weighted indexing. Neither operation counts
  nor spline reconstruction certify exact signed rational table sizes.
* Mathlib `Lagrange.eq_interpolate`, [BoxInterpolation](ThreeBody/BoxInterpolation.lean)
  and [BlockCompose](ThreeBody/BlockCompose.lean) provide the univariate
  identity, a tensor coefficient example and degree accounting.
  [BlockTaylorBits](ThreeBody/BlockTaylorBits.lean) prices a formal jet
  on a common grid. Pinned `dcfa48c` `SpatialForecast` concerns
  regularized position certificates. [R20f](research/R20f.md) proves
  continuation but expands lists; concurrent TB-115 exhibits the
  generic list obstruction on a quadratic map, not a Newtonian lower bound.

**Decision.** Materialize the two maps on negative integer tensor nodes
independent of the launch. Use formal Taylor tables at the leaf, exact
Lagrange reconstruction twice per doubling, squaring the degree budget.
Prove equality for every rational argument. Enumerate order *offsets*
from the requested precision: compactness fixes one successful index
for all precisions. Bound binary table lengths by polynomials depending
on that index. This targets representation size, not uniform bit time.
For the comparison with TB-115 count terms retaining a given reciprocal
letter in the literal Newtonian `diffWord`: differentiating that letter
reintroduces it in each of twelve signed products. This counts syntax
before cancellations, not monomials in a collected polynomial.

**Recheck.** [R20h](research/R20h.md) proves exact resampling, signed
physical search and a polynomial in precision for the sum of serialized
tables through a common stop on every fixed ordinary query. `smaller`
compares those bits to the actual R20f Newtonian reciprocal leaf. The
tensor identity is standard; the field-operation estimates above are
not used to infer a bit bound. The proof prices the specific rational
wire directly. Uniform cost in the date and binary execution time
remain open.

## TB-114 · Signed polynomial search without a covering rate

**Before implementation, 18 December 2026.** Can the scalar-guard
idea give an executable endpoint search with termination on the
entire ordinary rational domain, proved through readout in Lean?

* [Li et al. §§3.5–6](https://arxiv.org/pdf/2206.09955) and
  [ASK_1D](https://github.com/Navarro33/Adaptive-Spectral-Koopman-Method/blob/0a1695cebb34bab474c88ac5ccee8b4eda36a9cd/1D/funcs/ASK_1D.m#L47-L80)
  use intermediate checkpoint states to decide when to reconstruct
  the spectral operator. They do not prove a Newtonian continuation
  test. The [R19](research/R19.md) occupation approach uses a global
  cutoff. [R20e](research/R20e.md) requires quantitative coverage
  for its efficient atlas construction.
* At `dcfa48c`, [SpatialForecast](foundation/three-body-lean/ThreeBody/SpatialForecast.lean)
  proves position certificates via clock inversion on a regularized
  domain. [ClippedComplete](ThreeBody/ClippedComplete.lean) prices
  separation at nodes. [TB-108](ThreeBody/EndpointDiscovery.lean)
  proves conditional discovery. [CellLift](ThreeBody/CellLift.lean)
  supplies signed Lie tails, [BlockLaunch](ThreeBody/BlockLaunch.lean)
  executable radical bounds and [EndpointDomain](ThreeBody/EndpointDomain.lean)
  actual continuation from local relations. None of those interfaces
  supplies the following global rational polynomial program.

**Decision.** Square a finite divided Lie polynomial by expanded
substitution and accumulate even powers of all input coordinates
under the same substitutions. Evaluate just the resulting map and
one scalar at a rational launch. Bound the sensitivity of the
whole short sum independently of truncation order by a geometric
majorant. For completeness fix box and depth using compactness,
then increase order. For soundness use the scalar to confine all
implicit starts and use a growing error tube for continuation.
Prove the rational search and both implications in Lean. No
polynomial size bound is expected for expanded substitution.

**Result and recheck.** [R20f](research/R20f.md) proves both
directions and the common physical limit in [Lean](ThreeBody/EndpointSearch.lean).
There is one additive even-power polynomial per lifted coordinate.
They control all starts without evaluating intermediate states.
Unlike the checkpoint comparison, the short Jacobian estimate
is only used to price the error; the physical proof establishes
continuation. Unlike [R16j](research/R16j.md), the search requires
no covering rate or response bound. The independent contract
requires an actual first accepted trial and all requested precisions.
No running-time estimate follows from counting substitutions.

## TB-112 · Recovering a carrier from a pinned graph

**Before implementation, 18 December 2026.** Can the static tubes
in [R20d §2](research/R20d.md) be recovered from the launch without
a program for the analytic embedding?

* [Haro–Sandin Vidal Thm 3.4](https://arxiv.org/pdf/2403.18566)
  corrects a graph over a specified rotation with a bounded inverse
  for the hyperbolic linearized problem. [Figueras–Haro Prop 2.9](https://arxiv.org/pdf/2304.10205)
  triangularizes along an ergodic parametrization. [KAM-dev G1](https://github.com/scottnarmstrong/KAM-dev/blob/b6af80d73f92877f6320683c2a85987b5d765b6b/KAM/Frozen/Theorems/AposterioriKam.lean)
  fixes a Diophantine frequency and assumes a primary embedding and
  torsion bounds. Here neither a base map nor a frequency or inverse
  linear solve is given. [ChaosTools local growth](https://github.com/JuliaDynamics/ChaosTools.jl/blob/f8c0eef7e13ba611e6e3398d1110892727f9ca39/src/chaosdetection/lyapunovs/local_growth_rates.jl)
  evolves perturbations at supplied points; it does not give a
  uniform norm or a carrier reconstruction.
* [R14d](research/R14d.md) corrects time expansions on an interval.
  [R16g §2](research/R16g.md) and [ReturnSampling](ThreeBody/ReturnSampling.lean)
  control analytic functions from a net, not the embedding itself.
  Concurrent TB-98 (R16i, local draft `ab5f84d3`)
  derives translation from mesh filling and state regularity; it does
  not give bit access to the conjugacy. TB-108 formalizes the R20a
  learner, TB-110 studies second derivatives of the endpoint.
* At `dcfa48c` [SpatialForecast.predict](foundation/three-body-lean/ThreeBody/SpatialForecast.lean)
  gives finite clock witnesses. [BJ](foundation/three-body-lean/docs/drafts/polynomial_collapse.md)
  prices rounded ellipsoids. [Basu Thm 2.27](https://arxiv.org/pdf/1409.1534)
  gives polynomial bit work with a fixed number of real *indices*,
  not for directly quantifying a growing coefficient vector.

**Decision.** Refine a fixed coarse rational atlas by linear cuts.
Compare all nearby pairs of old graph points across a single short
flow (including time zero); project out the old target tangent.
Pin the new graph at launch and linearize the exact constraints.
Prove a quadratic defect for the new graph error on the true normal
quotient. Use the orbit only to prove stability of that defect and
then use analytic norming in the interiors. Price the finite seed
by enumeration for fixed launches; distinguish a correct branch
from the independently checked physical output.

**Result and recheck.** [R20e](research/R20e.md) obtains the
static tube generator with `o(1/s)` coverage by paths whose
length plus one times maximum normal suffix gain is `≤2^(θs)`,
`θ<1`. The graph fit goes from `s` bits to `⌊λs⌋` for any fixed
rational `1<λ<2−θ`. A zero-time row moves the worst error to an
interior chart, where R16g's relative estimate applies. No
hyperbolic solve, computed rotation or long list of visits enters
the cuts. Uniform R20d energy gives the growth budget under
superpolynomial-in-log-time filling, including continuous filling.
The endpoint verifier, not the linearized graph solve, authorizes
output from enumerated seeds. [Lean](ThreeBody/EndpointAtlas.lean)
checks the projection, suffix and refinement estimates; the analytic
and search theorems are on paper. Qualitative density alone remains
outside the proof.

## TB-107 · Bounding distance instead of fitting the response

**Before implementation, 18 December 2026.** [R20c](research/R20c.md)
uses fits to the residual derivative. Does a real norm bound buy
these fits, or can the state be certified by another argument?

* [R14d §10](paper/interval-reset.typ) rules out a complex strip
  for a rotating analytic Hamiltonian pair. Check a **real** level
  set obstruction using the range of the integrated angle, also
  for narrow endpoint relations. [Basu Thm 2.27](https://arxiv.org/pdf/1409.1534)
  bounds sign complexity after eliminating fixed-dimensional witnesses.
  That example is not Newtonian.
* [Bochi–Navas Thm 1.1](https://arxiv.org/pdf/1301.5464) gives
  almost isometric continuous metrics for uniform two-sided
  subexponential growth. It supplies neither a polynomial description
  at tolerance inverse in the date nor a search on an unknown carrier.
  [R14 §6](paper/date-metric.typ) uses separating cuts on a trial
  torus. Pinned [BJ](foundation/three-body-lean/docs/drafts/polynomial_collapse.md)
  at `dcfa48c` prices rational rounding of ellipsoids.
* [JuliaReach TMJets](https://github.com/JuliaReach/ReachabilityAnalysis.jl/blob/00760867ac82bbf3aa448e34b9d2e5f4c998aa4c/src/Algorithms/TMJets/TMJets21a/post.jl#L29-L50)
  calls validated integration on the supplied set. Pinned
  [SpatialFamilyCases.replay](foundation/three-body-lean/ThreeBody/SpatialFamilyCases.lean)
  folds a list of panels. [EndpointLeaf](ThreeBody/EndpointLeaf.lean)
  permits a different kind of test: bound a scalar at the two ends
  of a short physical cell, then double the inequality with the
  endpoint relation. TB-98 is testing derivatives on paired quotients;
  TB-104 addresses algebraic laws and TB-105 recovers tangent probes.

**Decision.** On a compact analytic carrier use R20c state width
alone for fitting values. Enclose *all* near starts in a common
thin tube, filtering their endpoints by one scalar with a small
per-cell loss. Try to synthesize it by linear cuts given only static
tube approximations; derive its existence from a metric on the
normal quotient. Price separately certificate size, finding a
certificate, and what is missing under a real norm bound alone.

**Before the state construction.** Use the same separating cuts
for the state coefficients as for the scalar. Compare with every
old middle within a small radius of the old fit, inside the static
tube. The old coefficients are frozen, so the new inequalities
are linear. [R16h §§2–4](research/R16h.md) now controls the paired
quotient before testing the residual. Use a discounted sum there
and rescale a metric on the residual to accommodate coupling.
The [R20b v2](research/R20b.md) law extension is independent of
this change; use rational laws here.

**Result.** [R20d](research/R20d.md) proves exponential real sign
complexity on R14d's abstract rotation. Even an arbitrarily narrow
input fibre family exhibits the obstruction if the required error
is smaller than half its radius. This does not decide the Newtonian
case. The positive direction uses a scalar on the normal quotient
and a state fit with **larger** error than the input thickness.
It gives short physical certificates under a metric hypothesis
including rotating residuals. The separating-cut search needs
efficient static tube descriptions, unlike R20c; the existence
of short certificates does not. [R19e](research/R19e.md)'s finer
probe accuracy does not follow from these bands. [Lean](ThreeBody/EndpointGuard.lean)
checks the scalar and state composition, secant reduction and
real root count; analytic transfer and complexity are on paper.
Growth alone still does not give a proved scalar budget for a
general Newtonian residual.

## TB-103 · Only the doubling dates

**Before implementation, 18 December 2026.** [R20b](research/R20b.md)
learns only dyadic durations but still uses every mesh date as a
possible separation witness. Can both the hypotheses and proof use
only the doubling ladder, apart from the one physical cell?

* [Wilczak–Zgliczyński (2–4)](https://arxiv.org/pdf/0704.0720)
  enclose derivatives of the flow through variational systems.
  [CAPD `TimeMap`](https://github.com/CAPDGroup/CAPD/blob/99f53fd7a6fb9087c9f83f7e1ce15c2fbcc138bb/capdDynSys/include/capd/poincare/TimeMap.hpp#L110-L145)
  transports first jets via `moveSet`. At `dcfa48c`,
  [SpatialRibbonVariation](foundation/three-body-lean/ThreeBody/SpatialRibbonVariation.lean)
  folds through given pieces; [SpatialForecast.predict](foundation/three-body-lean/ThreeBody/SpatialForecast.lean)
  proves finite clock certificates, not a short derivative search.
* [R16a §§4–5](research/R16a.md) uses all-duration transport,
  higher normal jets and a remainder on perturbed starts.
  [PredictionDrift.quadratic_tail](ThreeBody/PredictionDrift.lean)
  uses a complex ball for the long map. TB-98 is testing real
  derivatives for the common-map premise, TB-102 admissible probes
  for a phase. Here the target is an endpoint construction given
  only approximability of **on-carrier** dyadic data, not the
  derivative of a chosen interpolation or phase.
* [Bounemoura–Farré Thm 1](https://arxiv.org/pdf/2105.01297)
  supplies the near-identity transformation and small remainder in
  [R16d](research/R16d.md), not an invariant graph through the
  rational input. A nonzero fixed remainder cannot be charged to
  the requested error. Use the shrinking radius of the inverse
  transformation explicitly.

**Decision.** On an invariant carrier double a two-point linearization
bound on shrinking real balls. Pay for the product of gains by
precision, making even the largest domain thin enough to truncate
at first order. For the drifting graph instead bound the change of
the transformed action by doubling one-cell estimates; use the
action rows themselves as local separators. Check both against
[R20a §§2–4](research/R20a.md), including the precision needed by
the recursive label calls.

**Before adding the constrained case.** [R16g §§1–3](research/R16g.md)
(`bd0114e`) tests the projected response at doubling times but uses
all real durations for the tangent bound and recovers full ambient
maps via damping. Here use its §2 strip estimate for differences of
successive value fits. [Hairer §§1–2](https://www.unige.ch/~hairer/preprints/symproj.pdf)
projects a numerical step onto a manifold; [SciPy `projections`](https://github.com/scipy/scipy/blob/579a5d4bb2fb0761dbf551a34861991e7be450d6/scipy/optimize/_trustregion_constr/projections.py#L250-L286)
computes a null-space projection by factorization with a rank tolerance.
Use a rational correction before the short proposal map, weighting
independent row choices by Gram determinants. Only its differential
on the carrier is a projection. [EndpointLeaf](ThreeBody/EndpointLeaf.lean)
allows the original physical test to be restricted exactly. TB-102's
chord reset estimates intrinsic derivatives from pairs of tested
outputs; this correction instead removes the need for off-constraint
derivatives in the discovery premise.

**Result.** [R20c §§1–4](research/R20c.md) uses a real secant
induction on the query ladder. The precision loss from narrowing
the domains cancels in the ratio between the target label error
and the bottom buffer. The rational correction fixes zeros but
need not land on the zero set elsewhere. Only the residual response
inside the kernel beyond the tangent needs separate width. In
contrast to [R19d](research/R19d.md), these derivatives are proof
data, not certified outputs. [§5](research/R20c.md#5-a-drifting-graph-at-arbitrary-accuracy)
retains R16d's grid quantifiers by doubling the exact action and angle
estimates and fitting the exact endpoints. The perturbation is not
an output error. [Lean](ThreeBody/EndpointLadder.lean) checks the
new reductions; analytic width and complexity are on paper. It is
open whether a real size bound can replace residual width. These
conclusions use neither the off-ladder estimates in R16g nor the
arbitrary-date separators in R20b.

## TB-104 · One real embedding for endpoint constraints

**Before implementation, 18 December 2026.** [R20b v1 §6](https://github.com/stefan-ernst/three-body/blob/be43b28c4a9a3b98a7740f864ca2aa7e226117a4/research/R20b.md)
only supplies the fixed-launch endpoint proof for **rational** lists
with the required proposal tube. Can the same search use the actual
real algebraic `g` of [R16f §1](research/R16f.md) and [R16g §1](research/R16g.md)?
The issue is neither the grid nor the separate block argument.

* [R16a §§3,6](research/R16a.md) already uses a fixed number field,
  checked cofactors and dovetailing for damped blocks. The rational
  [leaf law](ThreeBody/EndpointLeaf.lean) and [two-end signs](ThreeBody/EndpointRelation.lean)
  do not by themselves encode a chosen embedding. At the pin,
  [SpatialForecast lines 53–72](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialForecast.lean#L53-L72)
  certifies positions via clock brackets, without this doubling test
  or a polynomial discovery bound.
* [Mathlib's primitive element theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PrimitiveElement.lean#L208)
  applies to finite separable extensions. [SymPy 1.14 `primitive_element(ex=True)`](https://github.com/sympy/sympy/blob/sympy-1.14.0/sympy/polys/numberfields/subfield.py)
  takes known generators and returns power representations. Neither
  selects the intended real zero from a polynomial alone.
* [Basu Thm 2.27, p.16](https://arxiv.org/pdf/1409.1534) bounds ring
  operations and, over the integers, intermediate bit sizes for fixed
  variable blocks. We must exhibit bounded blocks and polynomial input
  heights, including label rounding, rather than assume unit-cost reals.

**Decision.** Keep rational ambient tables. Bind one isolated root for
the whole test; restrict every domain and both ends of every link by
the same specialized law. Reuse physical cell continuation and scalar
zero propagation. Price the proposal in a fixed power basis and charge
all failed guesses. Check an irrational energy on a rational launch;
no claim that its orbit meets the tube hypotheses.

**Result.** [R20b v2 §6](research/R20b.md#6-exact-constraints-and-a-fixed-launch)
and [R16g v2 §6](research/R16g.md#6-prediction-and-limits) keep the
original list, so the normal derivative is unchanged. The integer
elimination step uses at most three lifted states and one shared
scalar, with isolation checked separately. Power-basis matrix norms
bound heights before specialization; a fixed successful description
has a fixed share of bit steps. These are paper bounds.
[EndpointAlgebraic](ThreeBody/EndpointAlgebraic.lean) checks guarded
specialization, the sum-of-squares cofactor estimate, signed soundness
and the value `−2−√2/2` for the unit right triangle at rest.
`lake build` and `lake env lean Play.lean` passed; the new declarations
printed there use only `propext`, `Classical.choice`, `Quot.sound`.

## TB-101 · Separation after frequency drift

**Before implementation, 18 December 2026.** Can we dispense with
transported normal coordinates in [R20a §5](research/R20a.md) when
the reference graph itself need not be invariant?

* [Fantuzzi–Goluskin (2.5), Thm 2.1](https://arxiv.org/pdf/1907.10997)
  use the future peak on a compact existence region to obtain sharp
  auxiliary function bounds. They do not bound polynomial degree
  for discovering local doubling domains. [JuliaReach TMJets21a](https://github.com/JuliaReach/ReachabilityAnalysis.jl/blob/00760867ac82bbf3aa448e34b9d2e5f4c998aa4c/src/Algorithms/TMJets/TMJets21a/post.jl)
  calls validated integration and builds a flowpipe from steps.
  At `dcfa48c`, [SpatialFormula.at_time](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  uses an inverse clock; the [BJ search](foundation/three-body-lean/docs/drafts/polynomial_collapse.md)
  separates known convex constraints, not unknown future peaks.
* [Bounemoura–Farré Thm 1 (3.1–3)](https://arxiv.org/pdf/2105.01297)
  gives exponentially small remainder and a near-identity map at
  shrinking action radius near a Diophantine Lagrangian torus.
  [KAM-dev G1](https://github.com/scottnarmstrong/KAM-dev/blob/b6af80d73f92877f6320683c2a85987b5d765b6b/KAM/Frozen/Theorems/AposterioriKam.lean)
  requires the approximate embedding, twist and fixed Diophantine
  frequency. [R16d v2](research/R16d.md) instead freezes the new
  action; [Recenter](ThreeBody/Recenter.lean) checks drift reductions.
  Its state search still uses time arrays.
* [Chart.common](ThreeBody/ChartCommon.lean) gives simultaneous
  approximants on a whole shrinking neighbourhood, stronger than
  width just on true starts. `Chart.Atlas` only asks that local
  maps fix nearby graph points. For a distance test we must also
  verify the real image lies in the graph. [R20a §2](research/R20a.md)
  needs a separator against every excess point, not just a good
  orbit fit.

**Decision.** Localize the retraction defect by polynomial factors
centred at arbitrary test points. Take its maximum over all future
mesh dates in a block as a proof witness. A violation should cost
one polynomial pullback at one date, even when the time is not
dyadic. Test date zero first to justify the longer pullbacks. Prove
the half-block inclusion with perturbed middles and transfer R16d's
physical tubes, counting precision and keeping the graph hidden.

**Integration with TB-98, before changing the checker.**
[R16f §§4–5](research/R16f.md) at `6e0dc11` gives a shrinking chart
for the *damped* lifted field of [R16a §3](research/R16a.md).
The physical and damped dynamics agree only on an exact zero set.
R20a's ordinary base test admits near-jet points off that set.
Use the [R20 zero-propagation argument](ThreeBody/EndpointRelation.lean)
within just one physical cell, so a second verifier can test only
the exact leaf at that cell's endpoint. Learn in all 21 variables,
using damping only to obtain labels and bounds. This extension is
conditional on R16f's geometric tests, not on real growth alone.

**Result.** [R20b](research/R20b.md) obtains all three R20a margins
on paper. A polynomial concentrated at an arbitrary test center
turns a local retraction error into a global departure test. Its
pullback at one bad date separates the point. Neither the test
centers nor the dates are enumerated. The required tube is supplied
by R16d after frequency drift, and conditionally by R16f for a fixed
launch including its residual case. [Lean](ThreeBody/EndpointPeak.lean)
checks localization, half inheritance and separation given pullback
fits; [the leaf verifier](ThreeBody/EndpointLeaf.lean) checks ordinary
soundness with exact constraints. Unlike [R19c](research/R19c.md)
this gives no transverse derivative bound from a thin leaf. Whether
the departure tests need non-dyadic tube estimates remains open.

## TB-108 · From local fits to signed verifier acceptance

**Before implementation, 18 December 2026.** [R20a §§2–4](research/R20a.md)
needs a downward construction as well as the upward implication from
`Pass` to motion. [BlockBasis](ThreeBody/BlockBasis.lean) bounds rational
exchanges and [EndpointDomain](ThreeBody/EndpointDomain.lean) proves
separate metric inequalities. Neither assembles rational sign formulas.
[R16-learn](research/R16-learn.md) labels interval data, not these sets.
[Basu Thm 2.27](https://arxiv.org/pdf/1409.1534) prices elimination with
fixed variable blocks; it neither selects fits nor formalizes the bit
algorithm in Lean. The [pinned BJ draft](foundation/three-body-lean/docs/drafts/polynomial_collapse.md)
separates univariate inequalities for convex trials. [CORA's reduction](https://github.com/TUMcps/CORA/blob/904a4442e68b1dc149a34e917dd63a7d3fb49a3a/contSet/%40polyZonotope/reduce.m)
takes a supplied polynomial zonotope; an outer approximation alone need
not stay within the next hidden set.

First contract: for any depth, assume fitting covers each eligible mask
with error ≤ `r₀/8` on **every** applicable piece, and fresh enclosure
of a temporary set inside `Uⱼ` contains that set and lies in `Cⱼ`.
Under the cell and gain margins, derive `EndpointDomain.Pass` for the
constructed data and hence the joint signed-time physical guarantee.
Induct down from the rational launch, then check both halves up using
the real cell expansion. Keep the two operations explicit parameters;
their implementation from separators and rounded labels, and the cost
of all trials, are separate proof obligations.

For the outer tables, [BlockAccuracy](ThreeBody/BlockAccuracy.lean)
reconstructs **rational** rows and its recursive model uses a given
aligned mesh. Here the inputs to the final polynomials can be irrational.
Use the cached dual identity over the reals, a bounded loop with a
rounded violation selector, and separate estimates for dummy rows and
surviving samples. The two-unit pivot threshold buys a three-unit
bound on the exact real set. Keep selection and recursive label error
as premises; an exchange count is not a bit bound. For the label
premise, adapt [BlockRun](ThreeBody/BlockRun.lean)'s split potential
to separate tables per patch and height. Round the 18 outputs, use
exact hit weights, and feed the actual rounded left output to the
right call. Fresh tables per outer root cost a polynomial factor but
avoid any need to assume agreement across calls.

**Result.** [The formal reduction](research/R20a.md#6-scope) now
constructs a passing record under the selector, approximation, label
model and geometry premises. Unlike the earlier rational reconstruction,
the exchange proof covers all real inputs in the masks. The two-sided
local theorem uses explicit boxes instead of the exchange interface.
Neither the fixed-variable elimination theorem nor the pin discharges
the remaining selector, short-step implementation or bit-cost premises.

**Next reduction, before implementation.** Compare
[BlockLaunch](ThreeBody/BlockLaunch.lean) (integer square root),
[BlockTaylor](ThreeBody/BlockTaylor.lean) (rational series at a rational
lift) and [CellBound](ThreeBody/CellBound.lean) (one term on a real
box). The [pinned trajectory comparison](foundation/three-body-lean/ThreeBody/EscapeControl.lean)
starts with two flow pieces and a Lipschitz bound. Here the three
reciprocals of one physical start can be irrational. Keep the physical
coordinates exact and approximate the reciprocals **from below** so
that the rounded lift still has room for the cell proof. Sum the
termwise input errors, tail and dyadic chop, then use the resulting
rational leaf in the learner with the numerical budgets of §2.

For selection use only a Boolean test for intersection with a closed
subbox and optional strict weight violation on the two sources in §4.
Subdivide in all 18 coordinates and retain a positive test, not an
assumed rational witness. Use the actual rational dual sums for the
subdivision depth. [BlockSolveBits](ThreeBody/BlockSolveBits.lean)
prices a different aligned-grid cache; the bit sizes of these adaptive
tests still need proof. Classical truth of the test gives a mathematical
construction, distinct from the effective elimination in Basu 2.27.

**Finite completeness.** [R20a §4](research/R20a.md#4-propose-down-check-up)
only needs the orbit as a proof witness. Unlike the pinned
[`spatial_series`](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
or the cell confinement implication in [PredictionCells](ThreeBody/PredictionCells.lean),
we need actual passing endpoint records. Apply `Room.smooth` on a compact
thickening of the signed trace (Mathlib `IsCompact.exists_cthickening_subset_open`,
`LocallyLipschitzOn.exists_lipschitzOnWith_of_compact`). Thicken all starts
through cell time `2^m−2^j` with decreasing widths. A finite rational
cube cover supplies constant fits; small diameter keeps every patch
meeting the outer set inside the next carrier. This may require
orbit-scale work and gives no polynomial bound.

**Counting adaptive tests.** Before assuming an aligned mesh as in
`BlockSolveBits.det_bits`, bound each dual entry by row exchange
against a unit vector and the permutation bound on a determinant.
The determinant floor from `Table.Valid` suffices regardless of sample
denominators. Then count Boolean questions by binary decision depth
(including all children of a failed subdivision), separately from
arithmetic, storage, and the cost of answering any one question.

**Result v2.** [The construction](ThreeBody/EndpointConstruction.lean)
derives the selector, labels and fitted sign record from the geometric
promise. [Finite completeness](ThreeBody/EndpointComplete.lean) finds
some tuple of eight natural numbers and one rational for **each**
ordinary signed rational query, with classical truth for intersection.
The concurrent
[R20f](research/R20f.md) search is executable but uses repeated
polynomial substitution, not the exchange construction. The new
[query bound](ThreeBody/EndpointQueryBound.lean) does not assume
successful discovery. Bit lengths of the constructed signs, storage,
implementation of real tests and timed failed trials remain separate
from the count. [R20h](research/R20h.md) bounds serialized tensor
tables at a fixed date, not these adaptive sign records. Basu's paper
theorem does not itself supply Lean code.

For the §2 feature convention, [BlockPromise](ThreeBody/BlockPromise.lean)
enumerates a 21-variable tensor box; enlarging to that box here could
change the separator threshold. Keep the exact 18-variable total-degree
index set. Use `CellLie.eval_lip` on monomials of mass `K₀⁻ᵈ`, then
expand finite support to carry the polynomial height into `Height`.

**Record size, before implementation.** [BlockSolveBits](ThreeBody/BlockSolveBits.lean)
prices a fixed dyadic grid. [R20h](research/R20h.md) serializes exact
interpolation on fixed tensor nodes. R20a instead needs the expanded
sign formulas after adaptive rational bisections. Basu 2.27 takes their
sizes as inputs; the pinned trajectory comparison supplies no such
budget. Bound dyadic subdivision *relative* to each rational tile,
clear the denominators of the current rows together and recover the
dual anew by determinants. Use cell room, doubling and output chopping
to bound the labels on eligible samples. Count the signs, including
seam copies, with the self-delimiting [binary wires](ThreeBody/BlockWire.lean).
This concerns the accepted record under the promise, not the working
memory or bit time of the search.

**Through failures.** [BlockSchedule](ThreeBody/BlockSchedule.lean) counts
attempts. TB-119's [Machine.paid](ThreeBody/EndpointScheduler.lean) requires bounded binary
machine runs for the body of each attempt. Here a failed trial may lack
even the room needed to bound its labels. Before retaining a record,
test its length against the public cap, logging an empty slot on
overflow. Prove that the promised mesh survives this test. Count every
slot and payload through the first success of this modified search.
This leaves the cost of *producing* the slots explicit.

**Result v3.** [Storage.polynomial](ThreeBody/EndpointRecordPoly.lean)
prices the serialized singleton-launch record uniformly in the public
budgets under §2. [Mesh.capped_success](ThreeBody/EndpointRecordLog.lean)
preserves completeness and charges the retained slots, including all
failures. The bound is on a decodable mathematical representation. It
does not provide the binary body runs needed by [R20i](research/R20i.md)
or a Lean implementation of Basu's real decisions. See
[R20a §6](research/R20a.md#6-scope) for the exact quantities.

**Adaptive requests, before implementation.** Rechecked
[Basu Thm 2.27](https://arxiv.org/pdf/1409.1534): the algorithm prices
ring operations for bounded degree, sign count and variable blocks;
the intermediate integer size statement is for integer coefficients.
Our inputs are rational. The [pinned BJ draft](foundation/three-body-lean/docs/drafts/polynomial_collapse.md)
uses cellwise univariate tests. Mathlib's model theory and the
[R16 binary checker](ThreeBody/BlockMachine.lean) do not supply the
needed quantitative real solver. The v3 bound on a final record alone
does not price temporary bands, intermediate dual weights or queries
on children not chosen by bisection.

Compile requests to one existential block of two 21-coordinate states,
including strict violations and the whole temporary union. Use the
v3 rational wire. Cap the request length *before* calling a bit oracle.
Compare the capped construction with truthful queries at every pivot,
every child and every level under the geometric promise. Charge the
bounded calls by a supplied cost function, including false trials.
Leave rational-to-integer conversion, real decision and local arithmetic
outside the solver-independent bound.

**Result v4.** [Request.compile](ThreeBody/EndpointRequest.lean)
turns the intersection problem into a fixed existential formula.
[Request.same](ThreeBody/EndpointRequestBound.lean) transfers the
whole record from unrestricted truth to a bounded solver. The
[interaction theorem](ThreeBody/EndpointRequestSearch.lean) prices
the two binary interfaces separately and includes failed slots.
`Rate` and `CheckRate` are assumptions about supplied charges, not
proofs of a solver, checker or implementation time. The comparison
with Basu still requires integer coefficient conversion and an
effective real procedure. The acceptance oracle consumes a query
and record; it has not been reduced to the intersection oracle.

**Single sign interface, before implementation.** Can both v4 services
be derived from one decision operation on Boolean combinations of
integer signs in three 21-coordinate states? [R20a §1](research/R20a.md#1-the-local-test)
suggests checking for a violating triple. [Basu Thm 2.27](https://arxiv.org/pdf/1409.1534)
applies to one fixed block, with intermediate bit bounds for integer
inputs. Neither the pinned [BJ cell tests](foundation/three-body-lean/docs/drafts/polynomial_collapse.md)
nor [R16-learn](research/R16-learn.md)'s scalar checker decides these
multivariate formulas. [EndpointPolynomial](ThreeBody/EndpointPolynomial.lean)
has a rational word jet, but its uncollected weight only bounds the
coefficient mass; a sufficient test would not give `Checker` equivalence.
Use Mathlib's `MvPolynomial` coefficient map, support under injections
and derivation rules to transport the collected field, its exact mass
and divided Lie recurrence. Pin the physical start on the positive
reciprocal graph and use apartness to ensure existence. Clear each
atom by a positive product of denominators, preserving weak and strict
tests, and complement existential violation for verification. Target
all records, without a geometric promise. Separate the reduction from
the missing implementation and complexity of compilation and decision.

**Result v5.** [Signs.violation_iff](ThreeBody/EndpointSignCheck.lean)
proves exact rejection, including the rational small-step test and
every doubling implication, as one existential integer-sign formula.
[Signs.exists_iff](ThreeBody/EndpointSignSearch.lean) needs a single
correct bit oracle for these and discovery questions. The inputs have
the fixed block and integer coefficients in Basu's comparison.
[Denominator clearing](ThreeBody/EndpointInteger.lean) preserves signs
and support and gives a per-atom height and wire bound. It remains to
derive the two full expansion rates (including the divided jet), implement
real decision, and charge compilation time and temporary space.

**Expansion rates, before implementation.** Can the v5 `Rates`
assumptions be derived solely from a polynomial price in the *integer*
oracle input length? [Basu Thm 2.27](https://arxiv.org/pdf/1409.1534)
bounds ring operations and integer heights given the expanded formulas;
it does not bound their expansion from a query and record.
[R20 §1](research/R20.md#1-the-finite-test) proposes `d! b^d` for
the jet. [CellBound](ThreeBody/CellBound.lean) supplies degree and
mass on the successful small-step gate. The pinned foundation's
[common denominator](foundation/three-body-lean/ThreeBody/SpaceFlyoutStepsScale.lean)
is a real orbit scale, not a grid of rational coefficients.
Use [R16-learn](research/R16-learn.md)'s divisibility arithmetic and
Mathlib `mkDerivation_monomial` to propagate one denominator per order,
then sum on the final grid. Extract degree, heights and counts from the
original self-delimiting wires. Bound collisions under noninjective
renaming when two slots coincide. Combine the atom bounds with the
postfix connectives and count every repeated stage. Target one polynomial
before the input, including gate failures. This prices the messages
only; it does not implement polynomial-time arithmetic or elimination.

**Result v6.** [EndpointJetGrid](ThreeBody/EndpointJetGrid.lean)
proves the `d! b^d` grid and quadratic coefficient height after the
small-step gate. [Signs.expansion](ThreeBody/EndpointSignCost.lean)
bounds both complete integer input lengths by one polynomial, including
the failing gate and repeated real variables. `Signs.communication`
prices all determining bits for a prefix independently of correctness.
The fixed block, unary exponents and integer coefficients now meet the
size comparison with Basu. Polynomial solver price in that length
implies the v5 rates. Neither the real algorithm nor the work of
building the polynomial-size messages is thereby formalized.

**First acceptance in the original wire length, before implementation
(TB-108 comment 6885).** Can a polynomial in `L = query.len q` bound
even the number of sequential mesh slots on all ordinary queries?

* [Basu Thm 2.27](https://arxiv.org/pdf/1409.1534#page=16) counts
  ring operations and integer bit sizes. Recover sign occurrences,
  degree and integer heights directly from the postfix wire. With
  one fixed block and no parameters this prices both truth values
  externally. No Lean program follows from that comparison.
* [Doron-Arad–Mossel v1](https://arxiv.org/pdf/2612.22767v1),
  Def. 1, Thm 1, Lemmas 1.3, F.2 and Cor. F.3 give varying rational
  launches. In particular (487) bounds **all** separations from above
  by `6·10^9/(16 H^3)` even at launch; (490)–(491) give a dyadic
  distance threshold with polynomial-size exponent. Check the actual
  mesh against the initial separation, independently of hardness.
* [R16-learn §§6–7](research/R16-learn.md) bounds a different search
  by budget **values** and proves operand bounds even on failures.
  [R20i](ThreeBody/EndpointMachine.lean) gives timed output under
  `Uniform.Promised`, or a launch/date-dependent precision polynomial.
  Neither bounds the mesh counter. Mathlib `decode_prod_val`,
  `decode_sigma_val`, `Rat.instEncodable` and `Nat.unpair_left_le`
  let us check even noncanonical indices, not just re-encoded tuples.
* [Pinned ScaleGravity](foundation/three-body-lean/ThreeBody/ScaleGravity.lean)
  resizes a fixed-mass solution with a time change. Instead rescale
  positions and speeds by `s=2^(-n)` and masses by `s^3` to keep
  physical time fixed. Use [Spatial.scaled](ThreeBody/SpatialNewton.lean)
  and Newton's equation to transport any signed ordinary arc. Prove
  linear query length but exponential necessary index and retained
  history length: `launch`, `nest`, `room` force every accepted `R`
  above the reciprocal launch gap. This tests the concrete schedule,
  not the difficulty of the motion or a lower bound on all algorithms.
* Positive comparison: [BlockOneScale](ThreeBody/BlockOneScale.lean)
  prices a prescribed scale; [BlockOutput](ThreeBody/BlockOutput.lean)
  sums trial wires under a tail promise. Combine `Uniform.scheduled`
  at **any one** admissible scale `t ≤ W(L)` with `Short.total` and
  [Trial.implementation](ThreeBody/BlockComplete.lean) for a single
  first index, bounding TM2 steps and all candidate wires in `L`.
  Fix the growth exponent and polynomial before the query. This uses
  the R16 block algorithm; the mesh does not inherit its time bound.
* For an actual timing consequence, extract the counter argument of
  [EndpointScheduler.terminal](ThreeBody/EndpointScheduler.lean).
  Require the reject transition only at slots where **no** choice of
  tests can pass. It can include arbitrary work or timeouts. A terminal
  execution must have at least reached a potentially passing index.
  This implication needs no solver price or existence of an implementation.

**Result v7.** [R20a §7](research/R20a.md#7-what-the-first-acceptance-costs)
gives the wire-to-Basu comparison, including negative decisions, and
the separate first-acceptance bounds. `Mesh.slow` proves a TM2 lower
bound for literal sequential trials, independent of solver cost. The
rescaling works for any ordinary base query. In F.2, (487) already
forces exponential radius; `distance_gap` verifies the polynomial
precision needed for the external reduction using `Spatial.change_bound`.
`Binary.launch_cost` bounds the implemented block search and cumulative
wires in the actual query length at one admissible scale. The R20a
implementation and clock remain open. A different schedule could
avoid this particular obstruction; no general upper bound follows.

**Shortest passing record, before implementation (TB-108 comment
6893).** [Atserias–Müller §1](https://arxiv.org/pdf/1904.02991)
measure search against input plus shortest refutation. Their hardness
theorem concerns Resolution, not `EndpointDomain.Pass`. The pinned
[SpatialForecast.certificate_iff](foundation/three-body-lean/ThreeBody/SpatialForecast.lean)
gives existence for a different expansion, not a comparison with
the minimum over these wires. v7 controls the mesh counter but did
not show that any competing record is short. Test the proposed
unit-mass launch with gaps `2⁻ⁿ`, `p=n`, `R=2^(n+1)`, order `2n+7`
and positive date `1/(C·2ⁿ·R⁶)`. Instead of a fresh summation of
[CellBound](ThreeBody/CellBound.lean), combine the already proved
[lift_drift](ThreeBody/EndpointLocal.lean) with the true step's
Taylor tail and the verifier's *second* independent tolerance.
Use `box_iff`, `Storage.boxed` and `record_len` on a one-stage
lifted domain and link. Minimize over **all** passing records; use
the resulting upper bound on the minimum in the sequential lower
bound. Leave the unrestricted search question separate.

**Result v8.** [R20a-s](research/R20a.md#8-r20a-s--shortest-passing-record)
proves the proposed fixed-mass separation against the actual shortest
passing wire. `ShortStage.pass` uses two certified Taylor tolerances
and the lift drift, so no sharpened geometric-series lemma is needed.
`ShortStage.linear` includes both boxes, date, order and answer.
`separation_cost` compares the unrestricted minimum with the literal
counter and every halted sequential TM2 execution. It does not transfer
the Resolution theorem or decide the general search problem.

**One-stage recovery, before implementation (TB-108, R20a-s).**
Can we derive a passing record directly from `q` whenever *any* record
with `top = 0` passes? This is the base case of every doubling ladder.
[Kawamura–Müller–Rösnick–Ziegler Thm 3.3(a)](https://arxiv.org/pdf/1211.4974#page=24)
evaluates an analytic name in time polynomial in precision, `K` and
`log A`; the name and parameters are not a raw launch. The pinned
[SpaceMeterData](foundation/three-body-lean/ThreeBody/SpaceMeterData.lean)
controls a physical clock and `SpatialForecast` provides different
certificates. Neither selects this verifier's rational `R`.
Here [gate_iff](ThreeBody/EndpointSignCheck.lean) and launch room force
`A(1+x)^5 ≤ 1` with `A = 20 |T| Cell.scale(m)` and `x` the lift norm.
Both `A` and `u=x²` are rational. Split the slack as `a-bx` and use
`a²-b²u`: at equality recover `x` exactly; otherwise use
[radical_error](ThreeBody/BlockLaunch.lean) and the common denominator
of [field_grid](ThreeBody/EndpointJetGrid.lean) to budget upward
rounding. Pin the physical singleton and box the rational
[Taylor leaf](ThreeBody/EndpointTaylor.lean). Target an exact domain
test and linear record size, separately from machine cost.

For a runnable plan, compare the collected `Signs.scale` to the
uncollected weight used by [TB-119](ThreeBody/EndpointGuardRun.lean).
`EndpointPolynomial.scale_le` has only the sufficient direction.
For positive masses choose a unit-box corner per coordinate attaining
the full absolute sum. This would prove that replacing the collected
scale preserves even a tight test, with no support enumeration.

**Result v9.** [One-stage recovery](research/R20a.md#9-direct-recovery-for-one-stage)
proves that the weak safety inequality at the minimum real launch
radius is necessary and sufficient. `EndpointPolynomial.sharp`
verifies the exact weight on positive masses. `OneStage.run` computes
the packet on `q` alone; `verified` gives acceptance and linear size
after expansion. `first_cell` applies at arbitrary depth and precision.
Unlike the analytic-name theorem no name is supplied; this local
result relies on the verifier's fifth-power condition. Higher-level
coverage and an end-to-end binary clock remain separate.

**One-stage time, before implementation (TB-108, R20a-s v10).**
Can one fixed machine return the v9 data or reject within a single
polynomial in `query.len`, uniformly in the launch? The analytic
name result above does not price constructing the Taylor data. The
pinned `SpatialForecast.certificate_iff` gives attainability, not this
clock. Mathlib `TM2OutputsInTime` counts steps through the final
configuration. [TB-119](ThreeBody/EndpointLeafRun.lean) runs jets on
integer tensor sites; [TB-70](ThreeBody/BlockTaylorBits.lean) supplies
the factorial denominator for arbitrary rational starts given a common
grid. Generalize the bounded loop to encoded seeds. Multiply all input
denominators (fixed dimension); derive a polynomial for every prefix.
Run only after the exact scalar gate, which forces `|T| ≤ 1`.
Charge the rational readout, binary serialization and a halting
negative reply through `Scope.Has`, `Link` and the same TM2 semantics.
Distinguish the compact packet from the expanded sign wire.

For the full `recordWire`, `polyWire` uses the collected support's
`Finset.toList`. For each affine sign test its constant coefficient
for zero and use the correct one of two fixed exponent lists. Their
order and the coordinate bijections are input-independent. Charge
both lists and the conditional through `Scope.Has.ifThen`; emit the
two actual rows, not a padded substitute.

For workspace, Mathlib's [TM2.stepAux](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/TuringMachine/StackTuringMachine.lean#L159-L171)
can push multiple times before a jump. Bound growth by induction on
the statement, maximize over labels and apply the deterministic
halt-prefix lemma in `EndpointScheduler` to every reachable configuration.
Use `Engine` so the **entire** stack alphabet is binary.

**Result v10.** [Clock.resources](ThreeBody/EndpointOneTime.lean)
bounds TM2 steps and all reachable stack lengths on every query.
`reply_eq` identifies the exact expanded wire or negative bit. Unlike
the analytic-name and integer-site results, this includes generating
the rational seed and the whole certificate from the raw spatial query.
The [independent contract](scripts/contracts/Discovery.lean) links
the output to signed motion. No elimination assumption is used. The
one-stage criterion excludes the fixed-date shrinking-clearance
family; neither multistage coverage nor unrestricted search time
follows. See [R20a §10](research/R20a.md#10-one-stage-time-and-space).

**Exact-flow robustness, before implementation (TB-108, R20a-s v11).**
For an arbitrary passing ladder, how much uncertainty in the exact
signed cell endpoint must the same domains and relations already cover?
[Liu, §IV, Def. 24, Prop. 25 and Thm. 31](https://www.math.uwaterloo.ca/~j49liu/papers/2022/liu2022converse.pdf)
uses additive discrete disturbances, invariant safety and converse
barriers with extra hypotheses. Here perturbations stay on the positive
reciprocal graph, relations depend on dyadic level and the terminal
test concerns one launch at one date. [JuliaReach TMJets21a](https://github.com/JuliaReach/ReachabilityAnalysis.jl/blob/master/src/Algorithms/TMJets/TMJets21a/post.jl)
builds a flowpipe by validated integration. The pinned
[SpatialRibbonUniform](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialRibbonUniform.lean)
covers perturbed initial data in a fixed family. Neither prices a
change of the base predicate of a shared doubling certificate.

Decision: keep the factor `1/4` in [Small.tail](ThreeBody/CellBound.lean).
Every passing base test must admit all valid states within
`3R·2⁻ᵈ/4` of the exact endpoint. Conversely, that inclusion should
imply the polynomial base test at any strictly higher order. Compare
the two minima on the actual record wire and propagate the perturbed
relation by the existing middle and double implications. This is a
semantic comparison, not an exact-flow subroutine.

**Result v11.** [R20a §11](research/R20a.md#11-what-a-short-record-must-tolerate)
proves both transfers, the one-bit comparison and monotonicity in
order. For every `s`-bit passing record, valid perturbations of
size `2⁻ˢ` at every cell preserve room and terminal accuracy. The
same radius is necessary about every admitted dyadic midpoint.
This specializes to finite, graph-constrained relations; it uses no
converse barrier theorem or supplied flowpipe. No synthesis of short
signs from disturbed reachability alone has been proved.

**Learning all levels together, before implementation (TB-108, v12).**
Fix depth, radius, order and a finite dictionary of rational weak
signs in the two lifted states. Can one recover the least domains
and links compatible with any passing positive DNF over these signs,
without knowing rows, midpoints, the answer or a sign sample?

* [Flanagan–Leino §2](https://cormacflanagan.com/papers/fme01.pdf)
  and [Boogie Houdini](https://github.com/boogie-org/boogie/blob/master/Source/Houdini/Houdini.cs)
  delete refuted conjuncts. [Horn-ICE §3](https://madhu.cs.illinois.edu/HornICELearning-OOPSLA18.pdf)
  learns trees from Horn samples. [Eldarica's predicate abstraction](https://github.com/uuverifiers/eldarica/commit/12472f346e6ea9bf0933a048312b72f70d303658)
  includes disjunctions of conjunctions and multiple premises. We need
  exact completeness in the **positive** language of `Pass`, using
  only existential decision bits, including on zero sets.
* [Basu–Pollack–Roy, (3.3), Thm 5.1](https://arxiv.org/pdf/math/0603256)
  bound realizable ternary signs including zeros. Use the explicit
  sum (3.3) with `i=0`, ambient dimension 42, degree at least one;
  collapsing zero with positive only decreases the count. This
  external bound concerns pair patterns, not the 63-variable tests
  priced separately by Basu Thm 2.27 above. No corresponding sign
  count was located in the pinned Mathlib. The pinned spatial
  ribbon proof above and R16-learn do not supply this saturation.

Decision: start with empty tables. Use launch, nest, middle, base
and double as positive rules. For a missing conclusion, refine the
existential question one dictionary bit at a time, then add just
the true signs as a row. Every positive DNF containing the required
point contains this row. Charge a distinct realized pair pattern
at its target level and kind. Room and output can then be checked
on the least tables. Keep vocabulary generation, answer selection,
the real solver and machine costs distinct from table recovery.

**Exact answer selection, before implementation (TB-108).**
The least-table theorem leaves one closed interval per output
coordinate, possibly a singleton. Given only a height bound `b`
on some passing answer, test each proposed value for upper and lower
violations using the pinned top relation. A failed test cuts the
remaining interval in half. [Wang–Pan, Problem 1.2a and §5](http://comet.lehman.cuny.edu/vpan/pdf/40863.pdf)
and Schrijver, *Theory of Linear and Integer Programming*, Cor. 6.3a
recover a bounded-denominator rational near a given rational. Here
the nearby rational itself must be learned. [CPython Fraction](https://github.com/python/cpython/blob/3.13/Lib/fractions.py)
uses convergents and semiconvergents for closest approximation.
Pinned Mathlib `Real.exists_rat_eq_convergent` proves Legendre's
strict criterion, without an index bound. No such selector located
in the pinned three-body foundation. Decision: bisect to strictly
less than `1/(2·2^(2b))`, use ordinary convergents of the signed
dyadic midpoint, and bound their indices by the two-step Euclidean
decrease. Test candidates exactly; no interior slack is assumed.

**Eliminating the radius, before implementation (TB-108).** Use
the same directional search, with one whole dictionary trial as
a comparison. Global acceptance need not be monotone in radius.
Instead compare with *each* hidden `b`-bit solution at this depth.
For any safe radius between its radius and `2^b`, the same tables
should pass at order `2b+1` by the §11 quarter bound. Thus failure
of a complete trial at such a safe radius certifies a strict lower
cut, whereas failure of the rational safety bound certifies a strict
upper cut. This is the extra implication required to use the exact
rational selection theorem above. Use no real search over radii,
and charge rejected dictionary trials as well as successful ones.

**Result v12.** [R20a §12](research/R20a.md#12-r20a-v--recovering-a-proof-from-its-vocabulary)
proves recovery from an ungrouped vocabulary, including the radius
and exact output cuts and a prefix interaction bound. The positive
rule argument is a specialization of predicate abstraction, not a
claim of a new generic Horn learner. The polynomial bound on pair
patterns is external (Basu–Pollack–Roy (3.3), not just a fixed-degree
asymptotic). The scan does not pay for producing the vocabulary,
testing oversized lists or local compilation. The exact decisions
and full machine price remain separate. R20a-v isolates the missing
query-only generator.

**Removing the external sign count, before implementation (TB-108,
v13).** What bounds the number of distinct sublists retained by
weak signs in 42 variables, in the actual sparse input length?
[Alon, §2, proof of Thm 2.2](https://www.tau.ac.il/~nogaa/PDFS/Publications2/The%20number%20of%20polytopes,%20configurations,%20and%20real%20matroids.pdf)
selects finite representatives and shifts signs away from zero,
then uses a Milnor bound for ternary patterns. Basu–Pollack–Roy
(3.3) above counts components, which we do not need.
[McKenna's Lean MilnorThom](https://github.com/mysticflounder/lean-formalizations/blob/main/lean/LeanFormalizations/PachDeZeeuw/MilnorThom.lean)
states a connected-component input; its plane Bézout companion
does not cover 42 variables. The pinned foundation's
[SpaceRarityBezout](foundation/three-body-lean/ThreeBody/SpaceRarityBezout.lean)
checks univariate identities. Pinned Mathlib supplies finite span
dimension and extrema; our `CellLie.chain` and `lie_degree` apply
to constant coordinate fields.

Decision: use one positive shift for all weak signs on finitely
many representatives. Maximize a common polynomial on each closed
sign region in a box. A ball factor times the squared product,
minus a small sum of higher even pure powers, forces positive
interior maxima. The critical equations then express each high
coordinate power as a lower-total-degree polynomial. Reduce
monomials by total degree and interpolate on the finite set of
chosen maxima to bound its cardinality. This should replace the
external pattern estimate in the prefix bound without a theorem
on components, general Bézout, or an elimination implementation.

**Applying the count (v13).** The v12 saturation budget depends on
realized patterns, never on the length of the hidden DNF. Its radius
argument uses the expanded record length only to bound the order and
the rational heights. Use those bounds directly, and include depth
and vocabulary length. This is the same positive abstraction and
Legendre selection compared above. Check both implications for a
fixed list sequence: a witness with these fields bounded suffices,
even with arbitrarily many rows, and a successful prefix yields such
a witness over one of its lists. Price the first successful prefix
using `Patterns.uniform`, without assuming any generator is fast.

**Result v13.** [R20a §13](research/R20a.md#13-a-polynomial-bound-through-first-acceptance)
proves `#patterns ≤ (3+2∑deg)^h` in Lean, by a finite representative
shift, interior extrema, pure-power reduction and interpolation.
This is a weaker target than the Basu–Pollack–Roy component count
and makes no claim about topology or optimal constants. Unary
exponents charge the entire degree sum on the list wire. For any
fixed list sequence and correct answers, a cover at numerical and
list budget `k` gives first success by `k+2(k+1)(3+2k)^42+1`;
any success at `n` gives a cover at `3n+2`. The witness can have
unboundedly many rows. The decision interaction now needs no
external pattern theorem. Elimination and local machine costs are
still separate from this implication.

**Generating signs by simultaneous exchange, before implementation
(TB-108, v14).** Can the query itself generate rational inequalities
on pairs of lifted states, without any list of candidate inequalities,
endpoint fits or witness coordinates? Target a sufficient geometric
condition at arbitrary depth: each address has a hidden set of
required conclusions. Even after enlarging each set to its bounded
polynomial hull, all rule conclusions must still land in the required
sets, and room and readout must hold on the enlarged sets.

* [Awerbuch–Kleinberg, Prop. 2.5 and Lemma 2.6](https://doi.org/10.1016/j.jcss.2007.04.016)
  find approximate barycentric spanners for a fixed compact spanning
  set with a linear optimization oracle. [R16-learn §2](research/R16-learn.md#2-recursive-learner-and-replay)
  and R20a §3 use dyadic dummy bases and determinant growth. Here
  the set of missing conclusions changes after every replacement;
  even a previously covered conclusion can become uncovered again.
* [Kafle–Gallagher §3](https://arxiv.org/pdf/1412.1154) use convex
  polyhedra and widening for Horn clauses. [Adjé–Magron](https://arxiv.org/pdf/1409.3941)
  synthesize polynomial templates with SOS certificates for loop
  invariants. [Eldarica](https://github.com/uuverifiers/eldarica/tree/12472f346e6ea9bf0933a048312b72f70d303658)
  uses interpolation-based refinement. The missing step here is a
  bound on *all* changes of domain and relation predicates with
  only yes/no decisions in the same 63 real coordinates.
* Pinned Mathlib has `Matrix.det_updateRow_sum`; local
  `BlockBasis.Table.valid_replace`, `Features.dual_bound` and
  `EndpointDomain.enclosure` supply the pivot, precision and hull
  estimates. The pinned foundation's spatial series and inverse
  clock do not supply a selector of pair predicates.

Decision: bisect **feature values** keeping a common feasible
conclusion. A rounded feature row need not be the feature vector
of any point. Maintain a rational basis at each address. Use its
dual to generate polynomial signs. Sum the determinant exchange
budgets, without assuming monotone enclosures. Check the geometric
implication through `Pass`, including exact answer selection and the
rejection test. This is a conditional route to R20a-v; the new
margin is not assumed to follow from a short passing record.

**Power step before implementation.** Compare R20a §3 and
`EndpointDomain.power_guard` (one already represented power),
`EndpointPeak.bump_cost` (one explicit polynomial), `Chart.mass_pow`
and Mathlib's `totalDegree_pow` and `one_add_mul_le_pow`. For any
real polynomial of degree `D` and coefficient mass at most `2^H` on
normalized pairs, try power `k = N·1024·(D+N+1)`, `N ≥ 1`. The
factor `(1+1/N)^k` must pay the new feature count **after** powering,
with degree `kD` and height `kH`. Aim to need just one such separating
polynomial per excluded pair, with no uniform list or selector.

**Result v14.** [R20a §14](research/R20a.md#14-r20a-h--discovering-inequalities-from-rule-failures)
proves this transfer, including the effect of the power on the
feature count. `Hull.witness` and `Hull.first_acceptance` give a
query-only search under pointwise separation with fixed polynomial
decision, tape and expanded output bounds. Unlike the fixed-set
spanner, this uses no optimization oracle and tolerates changes in
both directions in every predicate. Unlike widening or SOS synthesis,
the sufficient condition is a bound on each individual exclusion
and closure from allowed premises into smaller targets. The affine
instance works at every depth on a signed interval about launch.
The implication from shortest length to these geometric budgets
remains open, as do real elimination and local binary time and space.

**Review 6941 before implementation (TB-108, v15).** Can an exact
rational launch with a closed elementary answer force *every* local
domain record to have order linear in physical time?
[Moeckel](https://www-users.cse.umn.edu/~rmoeckel/research/Block5.pdf)
studies instability of collinear relative equilibria and invariant
manifolds. [Pinned AA](foundation/three-body-lean/docs/drafts/fast_forecast.md#an-input-precision-obstruction)
uses indistinguishable real inputs; [AF](foundation/three-body-lean/docs/drafts/linear_precision.md)
also discusses a clock change. The [TB-48 proof](foundation/EulerPrecision.lean)
gives two actual solutions, integer dates, a whole-turn choice, and
separation at precision 88. Its transcript theorem does not apply to
exact rational data. [R20 §4](research/R20.md#4-a-launch-only-short-class)
instead keeps polynomial identities that restrict all accepted states.

Decision: test the **same** exact rational Euler launch. On the
record's own first step use `EulerTail.approach` one step after the
reference phase. Use `BlockArc.trace_deriv` on each physical motion
from its own start, then `PredictionTarget.step_eq` on every cell,
before assuming membership. Apply `Pass.disturbed` once with the
circle and once with only the first endpoint replaced. The existing
`Spatial.change_bound` (factor four) suffices both for bounding
reciprocal errors and for ruling out one common final answer.
Connect the pinned solution via `Bridge` and the joint `WindowLocal`
source staging, with no new numerical solver.

**Result v15.** [§15](research/R20a.md#15-a-direct-rotation-with-no-short-domain-record)
confirms the switch at every depth. `Precision.direct` proves the unique
rotation and strict violation of its unit first gap by the alternative.
`required_order` gives existence and `d,s>3N` on the single rational
launch; `expensive` uses the actual query wire. This is stronger than
the sequential counter obstruction in its quantification over records,
but uses growing dates and only refutes polynomial size in `L`, not
time in `L+s`. AA's real input theorem alone would not imply it.
The signed [leaf test](ThreeBody/EndpointLeaf.lean) changes the base
rule, so the obstruction need not transfer to it.

**Before implementation (TB-108, R20a-i).** [Sankaranarayanan,
§4, Def. 4.1 and Lemma 4.5](https://home.cs.colorado.edu/~srirams/papers/hscc10a.pdf)
uses bounded multipliers and finite descending chains. In the displayed
refinement `p ∈ I, Lp ∈ I`, the derivative must remain in the same
space. [Boreale, Theorem 1](https://arxiv.org/abs/1708.05377) obtains
all invariant template instances with ideal stabilization; the
[Sage implementation](https://github.com/micheleatunifi/postconditions/blob/master/Post.py#L319-L354)
checks ideal inclusion after linear stabilization, warning if the
iteration cap intervenes. [Pegasus, §4.4](https://doi.org/10.1007/s10703-020-00355-z)
contrasts first integrals with nonlinear simultaneous scalar Darboux
and cofactor search. The foundation supplies exact solutions but no
such generator for the lifted Newtonian equations.

Decision: use two bounds. Keep degree `D` on the generator side,
but test the Lie derivative in the span of products of the current
space with polynomials of degree `B`. Start in the rational kernel
of evaluation at the actual (possibly irrational) lifted launch.
Prove a finite rank cutoff, maximality for bounded cofactor systems,
and propagation on signed cells by the existing sum-of-squares and
Gronwall proofs. Then restrict every relative table to the stronger
equations without changing the record. The target is a mathematical
reduction. Rank descent alone does not bound coefficient heights.

**Result v16.** [§16](research/R20a.md#16-one-equation-space-for-all-nonzero-dates)
proves the cutoff and equivalence for every table with any finite
rational cofactor presentation within the two caps. `Equations.all_dates`
uses one basis at unit step across both signs, every depth and
precision; `uniform` also handles zero. The guarded violation question
still uses three states. This does not claim Boreale's completeness
for arbitrary invariant template instances. The exact kernel, basis
construction, bit bounds and relative inequality search still need
an algorithmic proof.

**Before implementation (TB-108, relative inequalities).** Can the
§14 learner work assuming separation only on a hidden invariant set?
[Platzer and Tan, dC](https://arxiv.org/abs/1802.01226) allow a proved
invariant to strengthen the evolution domain; see also [KeYmaera X
differential tactics](https://github.com/LS-Lab/KeYmaeraX-release/blob/master/keymaerax-core/src/main/scala/org/keymaerax/btactics/DifferentialTactics.scala).
This does not give the learner its missing rule samples or a stopping
bound. [R16-learn §14](research/R16-learn.md#14-the-launch-only-machine)
uses a different scalar checker; the pinned foundation has no relative
sign learner. [Basu 2.27](https://arxiv.org/pdf/1409.1534) still applies
to the expanded integer signs in one fixed block, not to producing them.

Decision: restrict **every** existential question to the §16 zero set
in all slots. Its inclusion in the hidden set should suffice through
the join, adaptive feature cuts, answer recovery and final check.
Pull the decision tree back along this oracle transformation. Scan
degree bounds, capping the actual encoded guard separately so that a
failed trial cannot inflate the interaction bound. Keep guard selection
noncomputable and its size explicit pending a rational basis algorithm.

**Refinement before implementation.** Can the guard itself have a
polynomial wire bound when the *hidden* generators have short rational
coefficients? Mathlib's `Submodule.exists_fun_fin_finrank_span_eq`
(`LinearAlgebra/Dimension/StrongRankCondition.lean`) selects independent
rows from a spanning set without changing their heights. Compare the
[bounded multiplier refinement](https://home.cs.colorado.edu/~srirams/papers/hscc10a.pdf)
above: closing the short span under differentiation is not guaranteed.
The pinned spatial dimension arguments do not supply such a closure.
Use the full §16 invariant only for soundness. Between its zero set
and the hidden one, insert the zeros of **all short members** of the
full space. Apply `Relative.restrict` towards the full invariant after
training. Price only the short subbasis with §6's sign bounds. Selecting
it by abstract linear algebra gives no binary construction bound.

**Result v17.** [§17](research/R20a.md#17-learning-inequalities-on-a-hidden-invariant-set)
proves the two inclusions and polynomial decision interaction through
first acceptance, including the masks at failed guesses. It suffices
to bound generator heights; no cofactor height or row-count premise.
The differential-cut comparison applies to the full space, not
necessarily to the intermediate training set. Basu still concerns
the expanded questions. Selecting short rows, intermediate bit costs,
real decisions and deriving the relative geometric promise remain open.

**Before implementation (TB-108, review 6970).** [R20a-jet §§2,4–5](research/R20a-jet.md)
suggest checking independent finite prefixes of unit-field derivatives.
[Boreale Thm 1](https://arxiv.org/abs/1708.05377) and
[Post.py](https://github.com/micheleatunifi/postconditions/blob/cc6e9fff/Post.py#L319-L354)
test joint ideal stabilization as well as linear constraints.
[Simmons–Platzer Thm 96](https://arxiv.org/abs/2301.10935) concerns
the invariant core. The pinned foundation does not check these rational
lists. Use Mathlib `Submodule.span_induction` and the Leibniz rule
to prove all-orders vanishing from each checked recurrence. Compile
the shift rows separately into §16, then use the §17 restriction for
all signed cells. A successful finite-kernel span should characterize
the all-derivative kernel; avoid assuming a rank plateau, convergence
of a series or the external chain bound. This does not verify the
polynomial stopping and arithmetic costs of the paper selector.

**Result.** [R20a-jet §6](research/R20a-jet.md#6-checked-derivative-lists-and-seed-only-prediction)
proves seed-only physical soundness for all signed dates, equality
of the finite and all-order kernels given finite span coverage, and
table equivalence against every bounded-degree formal identity list.
`Restricted.from_prefixes` extends §17 to these seeds. Compared with
the paper algorithm, the jet matrix, coverage computation, analytic
germ equivalence, cost and termination arguments remain unformalized.

## TB-122 · The same launch with an exact circle constraint

**Before formalization.** [AA](foundation/three-body-lean/docs/drafts/fast_forecast.md#an-input-precision-obstruction)
at `dcfa48c` and [EulerPrecision](foundation/EulerPrecision.lean) compare
two possible launches. [The first-cell switch](research/R20a.md#15-a-direct-rotation-with-no-short-domain-record)
instead quantifies over all local records for one rational launch.
Does retaining exact identities at **every** join actually save bits
on those very inputs? [R20 §4](research/R20.md#4-a-launch-only-short-class)
gives a paper construction for isolated analytic translations, with a
different Euler example. Its Lean `EndpointRelation.join` checks the
fit implication, not discovery of a cheap fit. [MPFR §§4–5](https://www.mpfr.org/mpfr-current/mpfr.html)
provides rounded trigonometric values, not a proof about Newtonian
trajectories or a transcript of rational doubling checks.

Decision: specialize R20 to unit complex phases. Verify the clockwise
embedding from `Precision.direct` (including uniqueness), not a supplied
frequency. Use Mathlib `Complex.norm_exp_sub_one_sub_id_le` on one
tiny angle and `BlockLearn.chop_error` on both coordinates of each
square. Test the entire rational table. A unit **input** to each fit
does not make its rounded multiplier unit: budget a factor 3 per
doubling, prove the multiplier bound inductively and price every row
with `Binary.Wire`. Check link composition for arbitrary unit triples,
not just the true path. Separate this specialized format from the
paper translation to the expanded polynomial tests and from time on
a binary machine. Invariance alone supplies neither a small gain nor
an efficient constructor.

**Result.** [R20a-circle](research/R20a-circle.md) proves the
separation on the identical launch. [EulerOrder](scripts/contracts/EulerOrder.lean)
requires `3N` to be exceeded by the order and wire of *each* passing
domain record at precision 88. [EulerCircle](foundation/EulerCircle.lean)
checks a quadratic-length rational table for every natural date and
precision. Its first link tolerates errors on the unit circle; all
joins enforce that constraint. The multiplier bound is derived, and
`Precision.direct` supplies the physical solution, not advice. The
streaming constructor and checker each cost cubic schoolbook bit
work on paper. The general R20 polynomial expansion is also on paper.
Unlike AA, the lower bound holds with a single exact input; unlike a
prediction lower bound, it disappears on changing the verifier. For
TB-98 a bound on variations tangent to the equations cannot by itself
pay for robustness outside them.
The simultaneous [R20a §16](research/R20a.md#16-one-equation-space-for-all-nonzero-dates)
selects a bounded-degree equation space abstractly. It does not
provide these rotation rows; conversely this fixed launch does not
require a general algorithm for finding a basis.

## TB-97 · Discovering the domains of a doubling proof

**Before implementation, 18 December 2026.** Does existence of
short endpoint approximants near the right starts suffice to find
and verify the domains too? Target the positive fraction in
[R16c](research/R16c.md), with no membership test or trajectory arrays.

* [R16-P](research/R16-P.md) proves simultaneous width on small
  balls. [R16-learn §2](research/R16-learn.md#2-recursive-learner-and-replay)
  pays for misses by determinant growth but compiles interval data.
  [R20 §§1,3](research/R20.md) uses a separate barrier or a supplied
  invariant set. Neither tells us where a new inclusion witness lies.
  [Basu Thm 2.27](https://arxiv.org/pdf/1409.1534) prices tests in
  fixed real dimension, not quantification over a growing coefficient
  vector. At the [pin](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  `spatial_series` and `Formula.at_time` give the expansion and unique
  clock inverse; [BJ](foundation/three-body-lean/docs/drafts/polynomial_collapse.md)
  rounds ellipsoids for convex constraints with univariate separation.
  The 11 subsequent [commits through 421224c](https://github.com/flyryan/three-body-lean/compare/dcfa48c...421224c)
  concern collision orders, readings and publication, not this search.
* [CORA `reduce`](https://github.com/TUMcps/CORA/blob/904a4442e68b1dc149a34e917dd63a7d3fb49a3a/contSet/%40polyZonotope/reduce.m)
  overapproximates discarded polynomial generators by a zonotope.
  We need a quantitative bound on spurious inputs after repeated
  compression. [Gao Thm 1](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/temporal-rank.tex)
  charges a common linear time basis on sets of uniformly positive
  volume; the domains here can shrink and depend on the launch and date.
* [Figueras–Haro Prop 2.9](https://arxiv.org/pdf/2304.10205)
  reduces transport along an invariant embedding to a shear.
  Use [TB-73's symplectic and spin rows](ThreeBody/PredictionStamp.lean)
  on the physical graph to measure transverse error, and its
  [positive graph proof](ThreeBody/PredictionGraphFlow.lean) for
  one cell. [The planetary input](research/R16-integration.md) supplies
  real five-tori, not an algorithm to recognize one.

**Decision.** Separate proposal and checking. Prove confinement on
every existing prefix by splitting only at completed halves. Propose
domains from large to small durations by determinant interpolation
of just the half map and a fresh feature enclosure of the possible
starts. Test the reverse inclusions on the actual polynomials.
Try powers of analytic normal rows to make the enclosure loss close
to one per level. Prove width and drift on the enlarged domains,
including unattained points, before claiming polynomial cost.

**Result.** [R20a](research/R20a.md) gives a paper construction on a
positive fraction of the R16c grid for all signed dates through
`2^⌊B/5⌋` and every precision. Rather than optimizing coefficients
as in BJ, separate on the *weights* of a fixed dictionary. Cramer's
rule bounds the precision for rounding an irrational violation.
The same table gives an outer domain: every excluded point would
need a polynomial small on the inserted features but too large at
that point. Powers of transported normal rows supply this gap with
polynomial degree. The normal rows are proof witnesses only.
Unlike [R19b](research/R19b.md) this handles one launch and needs
no all-time arrays; it does not compute a generating function.
The [Lean proof](ThreeBody/EndpointDomain.lean) covers signed
soundness, the dictionary bound, enclosure and local inequalities.
The new bit theorem is on paper. Short separators and endpoint
width for general recurrent launches remain open.

## TB-127 · Shape variations on a fixed doubling mesh

**Before implementation, 18 December 2026.** In [R16g](research/R16g.md),
can we delete (T) for a **single physical answer**, keeping the order
test (J) only on shape output rows? Use one fixed signed mesh for
all dates. Separate this from proving (T) on the closure.

* [Figueras–Haro, Prop. 2.9, (2.10–11)](https://arxiv.org/pdf/2304.10205)
  starts with an invariant parametrization with ergodic frequency and
  the adapted symplectic frame. The remaining torsion is a function,
  not necessarily a constant. [Bounemoura–Farré, (1.1), Thm 1,
  (3.1–3)](https://arxiv.org/pdf/2105.01297) assumes analytic canonical
  coordinates at a Diophantine torus. Its exponentially small remainder
  underlies [R16d](research/R16d.md); neither theorem recovers a phase
  or supplies bit costs from this launch. [REBOUND's example](https://rebound.hanno-rein.de/ipython_examples/VariationalEquations/)
  integrates the orbit and two orders of variations to a chosen time.
* At `dcfa48c` [SpatialFormula](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  supplies a clock inverse and series tail. Here [LaunchVariation.endpoint](ThreeBody/LaunchVariation.lean)
  and [ReturnSpin.split](ThreeBody/ReturnSpin.lean) give one linear
  clock row and axial pairing. [R16h §5](research/R16h.md#5-rotation-costs-two-endpoint-terms)
  uses saturation for a state test on the quotient.
  [R16v](research/R16v.md) gives a checked timed answer under a
  return-frame criterion equivalent to analytic history with its
  geometry. [TB-122](research/R20a-circle.md) uses a rigid circle.
  None gives the proposed implication from a dyadic test.
* [R20c §§1–4](research/R20c.md) learns a ladder **scaled to the query**.
  [EndpointLadder](ThreeBody/EndpointLadder.lean) checks near-pair
  gain, [EndpointDomain](ThreeBody/EndpointDomain.lean) checks
  ordinary prefixes. [Basu Thm 2.27](https://arxiv.org/pdf/1409.1534)
  prices elimination with fixed variable count, not a growing chain
  of quantified endpoints.

**Decision and adversarial checks.** Recover axial variations from
physical position/velocity invariants and the energy row even without
saturation. At precision `s` apply the test at horizon index `n+s`
to the *same* powers. Fit dyadic states and constrained responses
on real charts. Read the address down the table with fresh boxes
intersected with the checked domains, then use one fractional cell.
Failure modes: an invisible axial direction, needing a non-dyadic
derivative, or losing the secant radius under all admitted joins.
In particular do not multiply `poly(n)` gains and call the result
polynomial. Price their logarithms; separately test additive shear
on a quotient with invariant lengths. Compare with the changing
spatial five-tori of [R16-kam](research/R16-kam.md); their existence
does not imply a rational point. No numerical trial is needed.

**Result and review.** [R16w](research/R16w.md) removes (T) from
R16g for a physical endpoint, **not** for (P). Keep (J), or test
only the axial shape response with nonzero spin and centered graph
variations. One virial row fixes only one combination of two phases;
the remaining time shear adds over binary cuts under an additional
nonexpanding quotient norm. Without this, bound diameters instead.
On a fixed mesh the higher precision test at `n+s` covers exactly
the old powers. R20c supplies the larger table. Fresh intersections
give worst-case diameter `≤(L+6)^l r_l≤d/64`, using the secant
estimate about the true point, not a global Lipschitz claim.
The [independent contract](scripts/contracts/Endpoints.lean)
requires actual signed existence, uniqueness and joint accuracy
at the **interior query**, and the `H⁻¹⁷` compensated derivative
from `O(H⁻¹⁸)` complex drift on radius `c/H`.

On R16d's changing spatial grids the normal form is used only in
the proof. Subtract translation at each perturbed action before
differentiating. This reduces R20c's sufficient gain from `H⁴` to
`O(H)`; the remainder never substitutes for the requested accuracy.
Unlike [R7-tide §6](research/R7-tide.md#6-what-can-transfer) the
estimate needs no escape, but it uses proximity to a Diophantine
torus at a horizon-dependent scale. It gives no fixed rational
point on that torus. Analytic fits and polynomial costs including
failed trials and the fractional readout are paper proofs. No
deduction of (J), a smooth carrier or fast evaluation from real
polynomial growth alone is established.

## TB-98 · Fixed width from a return frame

**Before implementation, 18 December 2026.** Does R16u need any
path premise? Test whether one analytic frame on nearby visits
forces a common complex width for the iterates of the static
decoder, even before knowing its real image is in the carrier.

* [Pecastaing, Thm 1.1](https://aif.centre-mersenne.org/item/10.5802/aif.3009.pdf)
  infers local homogeneity for an infinitesimally homogeneous
  Cartan geometry on a connected manifold. Here the compact set
  has no assumed manifold structure. [Figueras–Haro, Prop 2.9](https://arxiv.org/pdf/2304.10205)
  start with an invariant parametrization and ergodic frequency;
  their shear reduction does not produce uniform complex width
  from a partial frame. Neither gives a bit bound here.
* [ChaosTools](https://github.com/JuliaDynamics/ChaosTools.jl/blob/f8c0eef7e13ba611e6e3398d1110892727f9ca39/src/chaosdetection/lyapunovs/local_growth_rates.jl)
  compares nonlinear perturbations for a chosen finite time.
  [Gao](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/temporal-rank.tex)
  concerns a common linear time basis on positive-volume families;
  [pinned AJ](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/fixed_orbit.md)
  studies a binary threshold on one motion with computable real
  data. Neither supplies this implication for a rational launch.
* Mathlib's `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`
  requires a germ, and the convex mean value inequality requires
  bounds on the segment. [R16r](ThreeBody/ReturnGerm.lean) uses
  all rays and a group law for uniqueness. Instead differentiate
  vanishing at visits along five independently scaled secants
  pushed by fixed lags. [Rewind](ThreeBody/ReturnDescent.lean)
  and [real-slice uniqueness](ThreeBody/PredictionIdentity.lean)
  already handle the signed inverse and complex continuation.

**Decision.** For each destination pick a future return to the
frame patch. Express each derivative column of the decoded lag as
an analytic function of source coordinate and output using that
return and its reverse. Extend from visits to a real germ and then
to a complex ball. By compactness, whenever the image stays within
a fixed coarse tolerance, these columns are uniformly bounded.
Induct on lag: a single step loses the fine tolerance, the mean
value estimate restores it on the same sufficiently small disk.
Use [R16s](ThreeBody/ReturnInterpolation.lean) for both outputs.
This would replace R16a's supplied immersion and frequency on this
route. Neither the frame nor minimality is known from growth.

**Converse check before implementation.** With the mesh, minimality
and the same five adapted ambient secants fixed, is the combination
of the cut and three tests equivalent to analytic history? Rechecked
[R16s's slope](ThreeBody/ReturnTelescope.lean) and [R16t's power
series estimate](ThreeBody/ReturnCancellation.lean) against the
comparison above. The former needs all projected rays (available
from the history and secants), the latter currently targets
histories. Generalize the estimate to a normed output, and identify
each slope with the projected Newtonian derivative by taking limits
on the original ambient secant. This would locate the strength of
the remaining cancellations, not establish them from growth.

**Result.** [R16v](research/R16v.md) proves both directions in Lean.
[Pushed secants](ThreeBody/ReturnDestination.lean) suffice to
identify the real germs without the group or paths. Continuing
their [column formulas](ThreeBody/ReturnContinuation.lean) yields
[one disk for all lags](ThreeBody/ReturnFixedDisk.lean), not just
an orbitwise bound on derivatives. [The converse](ThreeBody/ReturnNoPaths.lean)
identifies the slope and proves the actual signed estimates. The
manifold and path issue in the comparison is resolved conditionally;
the fixed-width requirement is still strong. This is an equivalence
to analytic history under the stated geometry, not necessity for
efficient prediction. Restricted growth alone remains open.

## TB-98 · Three launch variations at return times

**Before implementation, 18 December 2026.** Can R16t's test of
all shifted states be replaced by cancellations of *first variations
at launch*, sampled only when the endpoint is near launch? Use a
static analytic cut, controlled paths, five independent one-sided
secants and the two R16o ways of obtaining a rotation. In a basis
adapted to physical time and infinitesimal rotation, seek to test
only the other three directions.

* [Figueras–Haro §§2.3–2.5, Prop. 2.9](https://arxiv.org/pdf/2304.10205)
  use commuting Hamiltonian fields to complement derivatives of
  a given invariant embedding and reduce its linearization. We have
  no embedding or frequency. The elementary symmetry principle is
  classical. Check it for the signed analytic cell on **all 21**
  coordinates, including independent reciprocal variations. Compare
  [PredictionMixed](ThreeBody/PredictionMixed.lean) (on the physical
  graph), [PredictionJoint](ThreeBody/PredictionJoint.lean),
  [PredictionPartial](ThreeBody/PredictionPartial.lean), Mathlib
  `ContDiffAt.isSymmSndFDerivAt` and Gronwall uniqueness.
* Rechecked [ChaosTools](https://github.com/JuliaDynamics/ChaosTools.jl/blob/f8c0eef7e13ba611e6e3398d1110892727f9ca39/src/chaosdetection/lyapunovs/local_growth_rates.jl)
  (finite nonlinear perturbations), [Gao](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/temporal-rank.tex)
  (positive-volume family), and [AJ at dcfa48c](foundation/three-body-lean/docs/drafts/fixed_orbit.md)
  (real-coded launch). These do not give signed cancellation estimates
  on repeated visits of one rational launch. R16o already tests first
  variations but requires an analytic chart and a common countable
  spectrum. R16t gives a bounded extension via Hahn–Banach, not a cost
  bound for finding interpolants. Use the same argument on single
  columns with no lag index.

**Plan.** Differentiate the signed slice ODE and propagate commuting
fields by uniqueness. Recover the remaining analytic columns on
visits from finite moment bounds. Use the cut decoder and actual
secants to differentiate fixed returns in those coordinates. Pass
the resulting frame identity to the closure by density. Integrate it
on paths from launch to the secants at arbitrary scales, with moving
return lags. Approximate both a center and its inverse translate by
visits to get opposite directions there; apply R16s's minimum argument.
Use the resulting chart for R16r's shift law and the existing signed
prediction chain. Polynomial bounds on individual constrained columns
are not bounds on their signed combinations. Neither tangency of an
independent rotation to the carrier nor the five secants are automatic.

**Refinement before implementation.** Can minimality and short links
just from launch replace both transport alternatives here? Rechecked
[Good–Leek–Mitchell Thm 2.22](https://arxiv.org/pdf/1903.09060v1)
(a topological equicontinuity point is supplied), [Kellendonk–Lenz
Thm 2.4](https://arxiv.org/pdf/1105.3855) (equicontinuous action),
[Mathlib minimality](.lake/packages/mathlib/Mathlib/Dynamics/Minimal.lean),
`IsCompact.eventually_forall_of_forall_eventually`, [ReturnHistory](ThreeBody/ReturnHistory.lean),
[ReturnRowRank](ThreeBody/ReturnRowRank.lean) and
[ReturnReverse](ThreeBody/ReturnReverse.lean). The last two show
noncollapse and velocity detection for continuous global conserved
rows. No such global rows here. The pinned foundation's
[finite intervals](foundation/three-body-lean/docs/drafts/zero_momentum_words.md)
and ChaosTools' finite perturbations give no all-lag estimate.
Use density alone until the fixed-lag identity. A later visit to
the good patch must detect any nonzero velocity by noncollapse;
compactify over all centers and unit vectors. Bound the velocity
at that visit by differentiating the local decoder and using the
frame identity. Integrate on links from launch to prove continuity
of histories at one point, propagate via minimality and recover
the action before the moving-lag argument.

**Result.** [R16u](research/R16u.md) proves the refined implication
through [both outputs](scripts/contracts/FixedLaunch.lean) in Lean.
The tests use only the five projections of three launched columns.
The bracket identities hold on the full reciprocal lift. A static
cut and actual adapted secants identify the derivative in decoded
coordinates; density gives the fixed-lag identity on the patch.
[Uniform detection](ThreeBody/ReturnDetection.lean) yields an all-lag
bound on velocities of carrier curves near launch before using any
paths. [Launch links](ThreeBody/ReturnLaunchLinks.lean) then give
the equicontinuity point needed in the classical comparison, and
[moving secants](ThreeBody/ReturnMoving.lean) supply both signs
and an open ball. Unlike Figueras–Haro, no invariant embedding is
given. Unlike R16t there are no tests on later shifts, but there
are new cut, link and adapted direction requirements. The inference
from polynomial kernel growth alone is still missing.

## TB-98 · Cancellation of signed visit moments

**Before implementation, 18 December 2026.** Can one characterize
R16s's analytic state hypothesis without quantifying over functions?
For `k` near visits from one launch (repetition allowed), permit
signed weights of size `≤2^k ε`. If every projected monomial sum
through degree `k` has absolute value `≤ε`, ask for the shifted
state sum to have norm `≤C ε` at every lag `≤k`. One fixed scale
of the observations, one neighborhood and one `C` must work.

* [Aronszajn, Part I §7, Theorems I–II, pp. 354–355](https://web.mit.edu/9.520/www/spring08/Papers/aron.pdf)
  treats positive matrix domination and inclusion of reproducing
  kernel Hilbert spaces. Here use a maximum of absolute moments
  and a diagonal allowance, rather than a quadratic norm whose
  comparison could lose a factor depending on the size of the list.
  [KernelRidge](https://github.com/scikit-learn/scikit-learn/blob/main/sklearn/kernel_ridge.py)
  regularizes squared loss on a given dataset. It gives neither
  this uniform bound nor a bit cost independent of access to data.
* Mathlib `exists_extension_norm_eq` extends a scalar functional
  isometrically. Apply it separately to each output coordinate on
  the finite moment image augmented by `2^(-k)` times the weights.
  The extra rows give injectivity and their omission at evaluation
  costs at most `C 2^(-k)`. Complexify the real coefficients with
  a size-independent bound, pad finite prefixes with launch, and
  apply [R16s](research/R16s.md). For the converse rescale observations,
  estimate higher moments by smallness and expand multilinear terms
  as in [PredictionExtend](ThreeBody/PredictionExtend.lean).
* Rechecked the scope of the comparisons below: pinned AJ `dcfa48c`
  concerns a real-coded velocity, Gao changes inputs, and
  Figueras–Haro starts with an embedding. None of these provides
  the proposed many-visit inequality from constrained first variations.
  This is a criterion on exact data; no sampling algorithm is assumed.

**Result.** [R16t](research/R16t.md) proves both implications
in Lean. It suffices to test lists drawn from the first `k` starts
at level `k`, with repetitions. The auxiliary diagonal lets the
extension discard unresolved data with error `C 2⁻ᵏ` per visit;
testing on signs bounds the coefficient sum by `C`. Conversely
the geometric decrease outside the moment cutoff absorbs the
weight cap after one fixed rescaling. This identifies the same
fixed-width condition as R16s, without a Hilbert norm comparison
or a fitting algorithm. No deduction from polynomial restricted
transport, or obstruction for a fixed rational launch, follows.

## TB-98 · Recovering the shift law from uniform state series

**Before implementation, 18 December 2026.** Does a single real
analytic germ into the sup norm of forward **states**, tested just
at nearby visits, supply the analytic dependence of R16r? Keep five
linear observations and rescaled launch returns in every direction.
No return Jacobians, additive coordinates or analytic limits of
increments should be inputs. A uniform state series is stronger
than individual analyticity or a polynomial first-variation bound.
It gives no control a priori on transverse perturbations.

* [Goldbring, Local H5](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n2-p10-p.pdf)
  obtains a compatible Lie structure under local Euclideanity. Here
  no open chart in the carrier is known, and compatibility with the
  particular state coordinates matters. [Cartan's theorem as reviewed
  by Narasimhan](https://www.numdam.org/article/AST_1976__32-33__213_0.pdf)
  concerns automorphisms of a common bounded complex domain.
  A state series on visits need not respect composition away from
  the visits or even take values in that domain.
* [Gelfreich–Vieiro, Theorem 1](https://arxiv.org/pdf/2411.03188)
  bounds the error of flow interpolation for a near-identity analytic
  map on a complex neighborhood. Instead try to recover an exact
  first variation by telescoping on one real orbit. Compare
  [R16i](research/R16i.md)'s paper argument: shrinking widths and fast
  filling on a manifold. Here the width is fixed, at launch only,
  and the target is a checked sufficient condition.
* Rechecked [Figueras–Haro 2.9](https://arxiv.org/pdf/2304.10205)
  (prescribed embedding), [ChaosTools](https://github.com/JuliaDynamics/ChaosTools.jl/blob/f8c0eef7e13ba611e6e3398d1110892727f9ca39/src/chaosdetection/lyapunovs/local_growth_rates.jl)
  (finite perturbations), [Gao 1](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/temporal-rank.tex)
  (varying inputs), [AJ at dcfa48c](foundation/three-body-lean/docs/drafts/fixed_orbit.md)
  (real velocity), Mathlib `BoundedContinuousFunction.evalCLM`,
  `IsFoelner.mean` (ultrafilter limit of densities) and
  [R16r](ThreeBody/ReturnReadings.lean). The needed operators here
  are limits of vector averages and of the terminal evaluation on
  the **same** sequence of finite progressions, not invariant means.

**Plan.** Write `w=P(y−x)` and `F(w)=(S^j y)_j`. Evaluation at zero
time gives the static cut. Use launch rays in the Banach derivative
to control all shifts at once, hence show projected launch derivatives
approach the identity at near returns. Repeat a small return of size
`u/2^n` exactly `2^n` times. The whole progression stays near launch
for small `u` by the sup norm estimate. Take a common ultralimit of
the average `H` and terminal evaluation `E` on bounded state records.
Telescoping should give `DH(w)` applied to the unknown shift equal
to `E(w)−w`. Invert near zero, then assemble five small independent
directions. Use R16r for the shared polynomial and signed inertial
answer. Check qualitative minimality as an alternative to the usual
transport inputs by propagating the local modulus along finite lags.

**Further reduction, before implementation.** Can five one-sided
secants at arbitrary scales replace all dyadic rays and global paths?
[Rockafellar–Wets §§6.1, 6.11](https://sites.math.washington.edu/~rtr/papers/rtr169-VarAnalysis-RockWets.pdf)
compare contingent directions and gradients at relative extrema;
Mathlib `TangentCone.Seq` and `IsLocalMinOn.hasFDerivWithinAt_eq_zero`
give the sequence test and the two-sign conclusion. Spanning
one-sided directions at one point does not itself exclude a boundary.
Neither these results nor the finite perturbation software above
transport both signs to nearby centers. Use limits of evaluations on
histories to obtain translated secants uniformly in the center. Take
the inverse shift at a moving base to get the opposite direction.
Minimize squared projected distance on a small compact patch; near
launch the five transported columns are independent, forcing the
minimum to be zero. Decode segments there and localize R16r's path
argument. No connectedness of the entire mesh closure is implicit.

**Finite tests, before implementation.** Can the uniform series
itself be derived if for each lag and finite visit prefix separately,
projected inputs admit bounded holomorphic state interpolation to
vanishing tolerance? The unit complex ball (rescale observations)
and value bound must be common. Compare the Montel step in Narasimhan
above, Mathlib's `tendsto_tsum_of_dominated_convergence` and the
checked `Chart.radial_coeff`, `Chart.derivative_bound` and
`PredictionSeries.analytic_series`. Scalar summability in the lag
is unavailable. Instead pack ultralimits in the prefix index of the
real multilinear coefficients into the sup norm in the lag index.
The factorial cancels the derivative loss, giving geometric domination
on a smaller ball. Test only actual visits; a finite witness is not
required to agree with a longer one, describe a dynamical system,
or work on ambient start balls. No cost bound for finding witnesses
is used. This tests a fixed width, not the shrinking-width argument
of R16i.

**Result.** [R16s](research/R16s.md) proves the finite-prefix
implication through `WindowInput.shared` and `WindowInput.binary`.
The translated secants use completeness of continuous functions on
the carrier: density transfers the uniform Cauchy estimate from
history differences. This gives both signs at the minimizer without
assuming a manifold. The average and endpoint limits are bounded
linear maps on histories, so no differentiability theorem for an
abstract group action or approximate flow interpolation is used.
The fixed complex bound is independent of both prefix and lag; the
proof does not handle R16i's shrinking widths. Neither AJ's real
velocity nor a varying-input rank estimate supplies an obstruction
to the rational fixed-launch implication, which remains open.

## TB-98 · Pointwise shifts and the mixed return difference

**Before implementation, 18 December 2026.** Can we force a closed
analytic reader from *pointwise state differences* alone, with the
R16p cut and transport but neither doubled interpolation nor R16q's
conserved rows? [Eskif–Rebelo, Lemma 2.5](https://arxiv.org/pdf/1507.03855)
normalizes displacements of interval maps tending to identity in
`C^m` under a relative norm bound, producing a nonzero field in the
closure. [Gelfreich–Vieiro, Theorem 1](https://arxiv.org/pdf/2411.03188)
approximates a near-identity analytic map by a flow on a smaller
complex domain. Here we seek exact identities in five real variables
from a single commuting orbit, without uniform convergence on an
open set. [PaperLib's commuting-frame theorem](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Geometry/Manifold/CommutingFrameRectification.lean)
starts with zero Lie brackets on an open set and gives a smooth
rectification. We must derive symmetry, extend it off visits and
retain analyticity. Use Mathlib's `HasFDerivWithinAt.lim`,
strict differentiability, `HasFPowerSeriesOnBall.hasSum_iteratedFDeriv`
and [R16q's primitive](ThreeBody/ReturnPrimitive.lean).

Rechecked [Figueras–Haro 2.9](https://arxiv.org/pdf/2304.10205)
(given embedding), [ChaosTools](https://github.com/JuliaDynamics/ChaosTools.jl/blob/f8c0eef7e13ba611e6e3398d1110892727f9ca39/src/chaosdetection/lyapunovs/local_growth_rates.jl)
(finite perturbations), [Gao 1](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/temporal-rank.tex)
(varying inputs) and [pinned AJ](foundation/three-body-lean/docs/drafts/fixed_orbit.md)
(real velocity, dcfa48c). None gives the required shift limits or a
fixed rational obstruction.

**Plan.** For each dyadic direction use a sequence of small returns
whose rescaled increments at each fixed nearby visit converge to
`B(w)u`, with a common analytic `B(0)=I` in projected coordinates.
Commute a fixed lag through the limit to determine its derivative
on the carrier. Compare two moving lags in opposite orders: integrate
the derivative along a short carrier path twice, first at scale `2^n`,
then `4^n`. The symmetric mixed difference should force the inverse
frame to be closed on visits. Use the same rays to differentiate
vanishing identities repeatedly, hence extend analytic identities
to a full germ. Integrate, prove exact local addition along paths,
and fill the disk by doubling. Check both prediction conclusions.
The existence of such pointwise limits with analytic dependence on
the base is an additional hypothesis.

**Extension before implementation.** Can we now drop ambient
closedness from R16q even for span witnesses at different bases?
PaperLib above starts with commuting vector fields in coordinates;
the R16q references below start with closed forms or a given
embedding. The mixed estimate instead needs only a normalized
invertible matrix near zero. With `P=A(x)` and the static decoder
`G`, try `D(t)=I+(A(G(t))-P)DG(t)`. This equals the given readings
on projected carrier velocities and is the identity at zero even
before knowing the dimension of the carrier. Use the first segment
estimate for moving endpoints to transport arbitrary rescaled
secants, approximate group translations by visits, and use span
to obtain all launch rays. This would give the pointwise test with
`B=D⁻¹`. No conclusion about closedness of the original extension
off the carrier is intended. The same software and fixed-launch
comparisons apply.

**Checked result.** [R16r](research/R16r.md) proves both implications
in Lean. The symmetry derived by commuting exact lags is that of
the **projected inverse** on an open germ, not a symmetry imposed on
the ambient rows. Rescaled displacements need converge only at each
fixed visit. The control of a moving base comes from two segment
estimates, not from interchanging pointwise limits. With a mesh,
rotation and controlled paths, this test is equivalent to R16p's;
the weakened R16q hypotheses imply it by transport of secants.
The [contract](scripts/contracts/FixedLaunch.lean) checks each
input through the common fit and signed timed answer. Unlike
approximate interpolation or rectification of an already commuting
frame, the conclusion needs no flow approximation or prior smooth
structure on the carrier. It still needs analytic dependence or
analytic readings, and recurrence beyond the original norm bound.
The fixed-launch comparisons above leave the growth question open.

## TB-98 · Five one-step rows and a local primitive

**Before implementation, 18 December 2026.** Can we derive local
addition from a test on a *single* mesh step, without interpolating
doubled indices or matching sequences of pairs as in R16p?
[Cardona–Miranda, Corollary 2.4 and Lemma 3.3](https://arxiv.org/pdf/1712.08156v3)
use independent closed forms on a compact connected manifold and
construct such forms on integrable fibers. A diffeomorphism type
does not give an analytic, time-preserving translation formula.
[Figueras–Haro 2.9](https://arxiv.org/pdf/2304.10205) starts with
an invariant embedding. Here the input carrier need not be a
manifold. The desired rows need only have a closed analytic extension
near launch; away from launch test their transport on velocities.
Compare [R16f](research/R16f.md)'s approximate metrics (paper) with
these exact rows. [Mathlib's convex Poincaré lemma](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CurveIntegral/Poincare.lean#L376-L384)
gives a differentiable primitive; prove its analyticity by integrating
the power series on radial segments. [ReturnPaths](ThreeBody/ReturnPaths.lean)
controls path lengths and [R16p](research/R16p.md) supplies the
rank and inversion pattern. Rechecked [ChaosTools](https://github.com/JuliaDynamics/ChaosTools.jl/blob/f8c0eef7e13ba611e6e3398d1110892727f9ca39/src/chaosdetection/lyapunovs/local_growth_rates.jl)
(finite perturbation growth), [Gao 1](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/temporal-rank.tex)
(varying inputs) and [AJ at dcfa48c](foundation/three-body-lean/docs/drafts/fixed_orbit.md)
(a real velocity code). These neither construct invariant rows
from growth nor rule out the fixed rational prediction target.

**Plan.** Use the existing restricted-growth alternatives for a
topological action. Also test whether a uniform comparison between
velocity and row norms gives the action directly. Integrate only near
launch. Propagate the row identity along each translated path, so
the difference of primitive values is constant along it. Extend by
density. Use a static cut and the span of individual launch velocities
to fill the reader's image by repeated local addition and closedness.
Connect to R16o's checked signed predictor and common polynomial.
The existence of these rows is an additional hypothesis.
For continuous rows, use the [constant-rank section](ThreeBody/ReturnKernel.lean)
to extend the one-step kernel equality from the dense orbit. With
joint rank everywhere, compactness on the unit sphere should give
both norm comparisons without estimating any long iterate.

**Rank refinement before implementation.** Can each center merely
reach a point of joint rank? Compare [Good–Leek–Mitchell, §2](https://arxiv.org/pdf/1903.09060v1)
on equicontinuity points in minimal systems, [Mathlib minimality](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/Minimal.lean)
and [ReturnMinimal](ThreeBody/ReturnMinimal.lean), which gets
minimality *after* constructing sheets. None supplies a velocity
bound from this rank test. Instead take the closed cone of scaled
carrier velocities, transport it by continuity and use the checked
[opposite signed step](ThreeBody/ReturnReverse.lean) to exclude loss
of a nonzero vector. Then compactify only its unit slice. This
would include minimality plus rank at launch, without any rate.

**Result.** [R16q](research/R16q.md) proves both routes in Lean.
The span can use curve velocities at different centers. On the
continuous-row branch the [rank-hit condition](ThreeBody/ReturnRowRank.lean)
is equivalent to minimality given the other dynamical inputs and
joint rank at launch. Unlike Good–Leek–Mitchell 2.22, the forward
argument uses no supplied equicontinuity point; it derives a uniform
Lipschitz bound by comparison on the closed velocity cone. Unlike
Cardona–Miranda 2.4, the conclusion includes an analytic local
addition law for the specified physical step. This uses exact
row transport and extra geometry, not just closed forms. The
[contract](scripts/contracts/FixedLaunch.lean) reaches a single
fit per duration and a signed binary predictor. No implication
from growth to the required rows or span, or fixed rational
counterexample, follows.

## TB-98 · A diagonal return germ and first-order state pairs

**Before implementation, 18 December 2026.** Can one construct
R16o's chart and local addition without *any* launch Jacobian
cluster condition? Compare [Fauvet–Menous–Sauzin §1.1](https://arxiv.org/pdf/2507.13216)
on nonresonant local linearization in the Poincaré domain and
[the normalized Koenigs sequence](https://arxiv.org/pdf/2109.00284).
The scalar multiplier `1/2` is attracting and nonresonant. The
[PaperLib proof](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/Complex/KoenigsLinearization.lean)
uses one complex variable. We need five real variables, a germ
specified only on near returns, control through every intermediate
doubling, and a way to turn tangent data into an actual chart.
[Mathlib's derivative limit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Basic.lean#L139-L142)
handles moving directions. The local [series](ThreeBody/PredictionSeries.lean),
[quadratic bound](ThreeBody/PredictionDrift.lean) and
[analytic left inverse](ThreeBody/PredictionPhase.lean) supply the
other ingredients. Rechecked [Figueras–Haro 2.9](https://arxiv.org/pdf/2304.10205)
(given invariant embedding), [Gao 1](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/temporal-rank.tex)
(varying starts), [pinned AJ](foundation/three-body-lean/docs/drafts/fixed_orbit.md)
(real velocity code), and [ChaosTools](https://github.com/JuliaDynamics/ChaosTools.jl/blob/f8c0eef7e13ba611e6e3398d1110892727f9ca39/src/chaosdetection/lyapunovs/local_growth_rates.jl)
(growth of finite perturbations). None of these comparisons
justifies assuming a return interpolation from a norm bound.

**Plan.** In five linear observables of the launch displacement,
suppose an analytic germ takes the doubled visit back to the single
visit near launch. Assume analytic constraints on returns with joint
injective differential together with the observables. Test scaled
limits of actual visits and their sums at the tangent scale only.
Derive the half derivative, linearize by the convergent normalized
iteration, and invert the linearized reader together with the
constraints. Use the topological action from R16o to keep successive
doublings inside the chart until a prescribed small size. Amplify
the pair limits to exact local addition, recovering a full analytic
chart, then use the checked isotropy and prediction chain. Neither
the germ nor the sequences should be given to the binary machine.

**Result.** [R16p](research/R16p.md) proves both directions in Lean.
[The five-variable iteration](ThreeBody/ReturnKoenigs.lean) uses the
classical normalized sequence reviewed by Peran–Resman–Rolin–Servi,
with increment ratio `18/25` here. Neither their Dulac theorem nor
an external linearization theorem is a dependency. The scalar proof
comparison stops at linearization: [amplification](ThreeBody/ReturnAmplify.lean)
must still keep the intervening returns inside the germ and prove
that the decoded points belong to the carrier. [The converse](ThreeBody/ReturnRays.lean)
uses the linear part of the reader as the observables. Thus the
state tests characterize the same local analytic addition, without
showing more launches eligible. [Mesh.cut](ThreeBody/ReturnDiagonal.lean)
lets analytic cofactor constraints supply the static equations under
a joint rank hypothesis. The interpolation, simultaneous limits,
paths, spin and any quantitative filling remain extra. The sources
above do not bridge those implications from restricted growth.

## TB-98 · From launch variations to exact returns

**Before implementation, 18 December 2026.** Can the return
identities in R16n be *deduced* from first variations at the single
launch? Rechecked [Figueras–Haro Prop. 2.9](https://arxiv.org/pdf/2304.10205)
(an invariant embedding and ergodic frequency are inputs) and
[Kellendonk–Lenz Thm 2.4](https://arxiv.org/pdf/1105.3855)
(equicontinuous minimal group action gives a topological rotation).
Neither identifies a physical analytic chart from limits of launch
Jacobians. [Gao Thm 1](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/temporal-rank.tex)
compares varying starts; [pinned AJ](foundation/three-body-lean/docs/drafts/fixed_orbit.md)
uses a real-coded velocity. [ChaosTools](https://github.com/JuliaDynamics/ChaosTools.jl/blob/f8c0eef7e13ba611e6e3398d1110892727f9ca39/src/chaosdetection/lyapunovs/local_growth_rates.jl)
samples finite perturbation growth, not all finite subsequential
limits. The checked [constrained theorem](ThreeBody/ReturnCriteria.lean)
provides the topological action under paths and a quantitative
filling hypothesis. [Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Separation/CompletelyRegular.lean#L319-L323)
gives total disconnectedness for countable sets in metric spaces;
`IsOpen.eqOn_of_fderiv_eq` gives affine rigidity once the derivative
is constant. [TB-73](ThreeBody/PredictionGround.lean) includes common
translations for given planetary embeddings.

**Plan.** On one local five-dimensional chart of the actual carrier
at launch, suppose all finite launch Jacobian limits at nearby
endpoints belong to one countable set, and each such endpoint is
approached with at least one nonsingular limit. A fixed lag acting
between chart points takes one limit into another by the chain
rule. Its derivative therefore takes countably many values, hence
is constant on a ball. The checked topological action gives a
common ball for near returns. Pass the affine identities to limits
and use connectedness a second time to force the identity linear
part. Adjoin common displacements using the Newtonian field, recover
the R16n input, and check the chain to binary answers. This replaces
exact translation laws by a first-variation condition; polynomial
growth alone does not give the argument's filling or limit premises
by any theorem used here.

**Further step before implementation.** Remove the isotropy and
constant-spin hypotheses too. [TB-73 exactness](ThreeBody/PredictionExact.lean)
uses integer periods of a supplied phase cover, while Figueras–Haro
start with invariant torus data. Instead use local addition on the
checked compact group to build analytic disks on arbitrarily large
balls by repeated addition. Their derivatives are bounded by the
same translated tangent frame and their mass pullback is constant
by symplecticity and density. Apply [Mathlib's convex Poincaré lemma](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CurveIntegral/Poincare.lean#L376-L385)
to the primitive minus the linear term. Estimate a large triangle:
a bounded one-form has linear boundary cost, a nonzero constant
skew term would give quadratic growth. Use exact center dynamics
and torque to add three common translations. No period lattice,
measure or external exactness theorem is an input.

**Bounded transport supplement, before implementation.** At exponent
zero can we drop both rapid filling and the existence part of the
matrix limit test? Rechecked the minimal-action assumption around
Kellendonk–Lenz 2.4, [R16j's forward modulus](ThreeBody/ReturnGroup.lean),
[the path bound](ThreeBody/ReturnPaths.lean), Mathlib
`HasLineDerivAt.tendsto_slope_zero` and `IsCompact.tendsto_subseq'`.
A uniform kernel bound on actual segments should give a common
Lipschitz constant on the carrier via paths. With just forward
density this constructs the group; density then gives the same
bound on inverse translations. Compare line derivatives in both
directions and use the analytic chart inverses to obtain bounded
launch matrices with injective limits. Countability is still extra:
norm bounds or numerical growth rates do not control the topology
of a cluster set. This treats one exponent of the general criterion,
not the general positive exponent.

**Result.** [R16o](research/R16o.md) proves the two routes through
the [same binary conclusion](ThreeBody/ReturnVariations.lean).
At exponent zero `BoundedKernel.action` and `Landing.limits` need
no quantitative filling or assumed nonsingular limits. With the
topological action fixed, `Landing.spectrum_iff` identifies the
cluster condition exactly with local addition in that chart.
This explains both what is gained over a given invariant embedding
and what is still missing: even the uniform bound gives compactness
of physical tangent sequences, not a countable family of limiting
coordinate matrices. Neither the sampled growth calculations nor
the group theorem above supply that conclusion. No result about
varying launches or a real-coded launch is used for the fixed
rational question.

## TB-98 · One launch disk and bounded return lengths

**Before implementation, 18 December 2026.** Is R16m equivalent to
one real disk around launch with a translation test just between
successive visits to one open window? Rechecked [Figueras–Haro
Prop. 2.9](https://arxiv.org/pdf/2304.10205) (given global invariant
embedding and ergodic frequency), [Kellendonk–Lenz Thm 2.4](https://arxiv.org/pdf/1105.3855)
(minimal group action, topological conjugacy), and [Mathlib's
minimality criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/Minimal.lean#L100-L107)
(closed invariant sets). None extends germ identities from visited
return pairs to unvisited centers. [Gao Thm 1](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/temporal-rank.tex)
compares different starts, [pinned AJ](foundation/three-body-lean/docs/drafts/fixed_orbit.md)
uses real-coded velocity and [ChaosTools](https://github.com/JuliaDynamics/ChaosTools.jl/blob/f8c0eef7e13ba611e6e3398d1110892727f9ca39/src/chaosdetection/lyapunovs/local_growth_rates.jl)
measures finite perturbations numerically. TB-73 gives a [local
left inverse](ThreeBody/PredictionPhase.lean), [signed series
arcs](ThreeBody/PredictionStep.lean) and [graph preservation](ThreeBody/PredictionGraphFlow.lean).
R16m already proves forward equicontinuity and transfer of recurrence.

**Plan.** Give one open launch window reached from each mesh center
within a fixed number of steps. Compose consecutive return germs
along the actual orbit. For a fixed lag extend the identity to
limits by analytic uniqueness on a common parameter ball and
continuity of the two offsets. Pull back the disk by the opposite
signed cell to any earlier center; prove independence of the hit
and overlap, then apply R16m. Conversely obtain a recurrent visit
from a cluster point, undo its finite prefix by the opposite cell,
and use compactness to bound hitting times to this one window.
Use the launch left inverse to read the offsets. The bound is
launch dependent; neither it nor the disk is machine input. This
isolates an exact return test, not a growth-to-translation claim.

**Further question before implementation.** Can we remove all tests
indexed by visits, including identification of the exact closure?
[Mathlib compactness](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Compactness/Compact.lean)
gives finite subcovers, but the open window of a first return need
not be compact. Use a smaller window whose closure stays inside
the original one, and cover the compact sets of *all* pairs at
each bounded lag by balls of exact translation. Require just a
compact forward invariant enclosure for sufficiency; restrict it
to the actual closure before applying the visit proof. Recover
offsets by injectivity on a compact parameter ball. This would give
finitely many functional identities, not finite point sampling or
an effective method for checking analytic identities. The comparisons
above still apply.

**Result.** [R16n](research/R16n.md) proves both equivalences in
Lean. R16m implies pointwise minimality for the signed forward mesh
and finitely many bounded-lag translation formulas on one injective
disk. Conversely a compact forward enclosure and those formulas
suffice without a density premise. Each is an exact equality on an
open ball. There is no claim that the geometry is decidable by a
finite number of point evaluations or that the disk follows from
growth. Unlike the global parametrization in Figueras–Haro, this
asks only for one local disk; unlike Ellis's topological conclusion,
the translations must act analytically off the visited set as well.
The shared polynomial and timed binary conclusions are checked
through the [independent contract](scripts/contracts/FixedLaunch.lean).

## TB-98 · From real sheet germs to a uniform chart

**Before implementation, 18 December 2026.** Can R16l's complex
coordinates, common radius and static readout be *proved*, starting
from real germs alone? Rechecked [Figueras–Haro, Prop. 2.9](https://arxiv.org/pdf/2304.10205):
the invariant parametrization and ergodic frequency are given;
reduction of a Hamiltonian variational equation there does not
provide charts for independent reciprocal errors. [Gao, Thm 1](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/temporal-rank.tex)
is a rank estimate across inputs; [pinned AJ](foundation/three-body-lean/docs/drafts/fixed_orbit.md)
does not assert rational velocity. [ChaosTools](https://github.com/JuliaDynamics/ChaosTools.jl/blob/f8c0eef7e13ba611e6e3398d1110892727f9ca39/src/chaosdetection/lyapunovs/local_growth_rates.jl)
samples nonlinear growth without a uniform analytic conclusion.

The checked [TB-73 rank proof](ThreeBody/PredictionIsotropy.lean)
uses eight tangents and two transverse rotations at nonzero axial
spin. [Its compactness argument](ThreeBody/PredictionUniform.lean)
uses the phase cube of a given periodic planetary parametrization;
the [local inverse](ThreeBody/PredictionLocal.lean) and
[recentering](ThreeBody/PredictionSection.lean) do not by themselves
say that one inverse flattens *all nearby carrier points*. [R16l](research/R16l.md)
requires just that, but has no torus input. The role of dimension
eight is to exhaust the physical normals with the two rotations
and the eight dual rows, as in R16a's five phases plus translations.

**Plan.** On a compact mesh closure take real analytic regular
graph germs of rank eight. Assume each nearby center's germ is a
small translate and that one signed step carries the germs by
values. Propagate isotropy and constant momentum from the launch
germ by symplecticity and torque, then use density and analytic
uniqueness on overlaps, without a rate. Localize the TB-73 rank
and inverse arguments. Preserve flattening of a whole neighborhood
under recentering, use compactness to extract a common radius and
apply R16l. This tests a substitute for the global immersion and
frequency data, not an inference of a sheet from polynomial growth.

**Further question before implementation.** Is immersion at the
launch enough, even at a limit of mesh points? [Kellendonk–Lenz
Thm 2.4](https://arxiv.org/pdf/1105.3855) treats an equicontinuous
minimal group action. Here there is only a dense forward orbit.
[Mathlib's Poincaré recurrence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/Ergodic/Conservative.lean#L193-L206)
is almost everywhere for a conservative transformation. Neither gives
the pointwise claim for a specified rational launch. R16j uses a
quantitative visit hypothesis; TB-73 assumes immersion everywhere.
The comparisons with AJ, Gao and ChaosTools above still apply.

**Plan.** Before any rank assumption, use overlap and compactness
to choose analytic representatives on one ball with arbitrarily
small displacement. Extend the step identity to that ball. This
gives forward equicontinuity; uniqueness on overlaps gives continuity
of fixed small shifts. An unvisited limit point returns by comparing
two visits; transfer its recurrence to a nearby visited point via
the shift, then approximate that visited point along the limit
point's forward orbit. A lost tangent direction would persist
forward and by continuity at the visited point. Rule that out by
symplecticity and the reciprocal graph at each finite step.

**Result.** [R16m](research/R16m.md) checks both reductions. Rank
eight is tested at the launch point only. Isotropy and stationary
momentum are tested on its germ. From the real sheets, small-shift
overlaps and step values, Lean obtains the complex inverse charts,
static readout and common radius through the signed TM2 prediction
bound. The recurrence argument is pointwise on this carrier and
requires no invariant measure. Unlike Figueras–Haro we do not need
global phase data; the assumed local translations remain a strong
replacement and have not been deduced from restricted growth.

## TB-98 · Can local rows replace quantitative visits?

**Before implementation, 18 December 2026.** Can one certify a
fixed launch even when the orbit does not fill its carrier rapidly?
Rechecked [Figueras–Haro, Prop. 2.9](https://arxiv.org/pdf/2304.10205):
on their given invariant embedding an ergodic frequency and
Hamiltonian identities yield triangular reduction. This does not
supply a general Newtonian embedding or an estimate on off-graph
reciprocal errors. [Gao, Thm 1](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/temporal-rank.tex)
bounds shared temporal rank on sets of inputs, whereas here the
launch is fixed. [ChaosTools](https://github.com/JuliaDynamics/ChaosTools.jl/blob/f8c0eef7e13ba611e6e3398d1110892727f9ca39/src/chaosdetection/lyapunovs/local_growth_rates.jl)
measures finite perturbations numerically. [Pinned AJ](foundation/three-body-lean/docs/drafts/fixed_orbit.md)
uses a coded real velocity and asserts no rationality for it.

The checked [TB-73 flag](ThreeBody/PredictionFlag.lean) and
[moving charts](ThreeBody/PredictionRebase.lean) use `8+10+3`,
identity diagonal rows and a given planetary phase parametrization.
[`step_bias`](ThreeBody/PredictionInvariant.lean) works for general
masses. [R16k](research/R16k.md) uses a visit rate to construct
commuting maps and requires a weighted inequality on complex errors.
Neither formal result supplies a one-cell criterion without visits
for variable sliding dimension and nonidentity normal transport.

**Plan.** Work directly over any forward-invariant set containing
the launch. Require local analytic charts and inverses with uniform
room, nearby carrier points on their sliding layer and one-cell
identities on a real germ: nonexpanding linear motion of the layer
and a nonexpanding physical normal derivative independent of the
slide. Recover the last row from calibration and Newtonian reciprocal
conservation. Extend identities by analytic uniqueness and expand at
the current slide to keep errors of size `H⁻³` inside a fixed box.
Use chart projection to derive [R16-P](research/R16-P.md)'s long
tubes and reuse the checked signed machine. The chart and real row
conditions are extra geometry, not inferred from growth alone.

**Further reduction before implementation.** Rechecked the paired
columns in Prop. 2.9 above against TB-73's checked
[`step_symplectic`](ThreeBody/PredictionWronskian.lean),
[`step_moment`](ThreeBody/PredictionTorque.lean),
[`launch_span`](ThreeBody/PredictionSpan.lean) and
[`StaticRows.pushed`](ThreeBody/PredictionStamp.lean). The first
three apply to arbitrary masses on a regular physical graph; the
last uses a given planetary embedding and angle velocity. For
identity slide transport, instead use local real sheets indexed
by mesh centers. Differentiate their one-step **value** identity,
preserve the mass pairing and spin differential, then span the
zero-bias tangents to deduce the middle row from one static readout
of these data. This is an alternative sufficient test; it may lack
enough independent rows in lower dimension. The above negative
comparisons still apply. The machine will receive no charts or
readout.

**Result.** [R16l](research/R16l.md) checks both reductions through
the same `Patched` interface and the signed binary answer, including
arbitrary independent reciprocal perturbations. One-step values
plus the static chart readout suffice in the identity case. As in
the comparison with Prop. 2.9, the chart hypothesis remains real
work. Neither restricted growth nor the R16j group law has been
shown to give such charts. No return-frequency lower bound or
long-product estimate is used as an input.

## TB-98 · From one cell to a fixed-launch binary answer

**Before implementation, 18 December 2026.** Can the compact group
step of [R16j](research/R16j.md) feed one checked implication ending
at the finite machine, without invoking R16i's analytic upgrade?
Rechecked [Kellendonk–Lenz Thm 2.4](https://arxiv.org/pdf/1105.3855)
(topological rotation, no complex estimates), [Figueras–Haro Prop.
2.9](https://arxiv.org/pdf/2304.10205) (triangularization along a
given invariant embedding), [Gao Thm 1](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/temporal-rank.tex)
(positive-volume sets of inputs), [ChaosTools local growth](https://github.com/JuliaDynamics/ChaosTools.jl/blob/f8c0eef7e13ba611e6e3398d1110892727f9ca39/src/chaosdetection/lyapunovs/local_growth_rates.jl)
(numerical finite perturbations), and [pinned AJ](foundation/three-body-lean/docs/drafts/fixed_orbit.md)
(one coded real velocity). None of those conclusions provides the
additional local hypotheses for this rational launch.

The checked [TB-73 weights](ThreeBody/PredictionWeights.lean) control
one specific flag in dimension `8+10+3`. [Patches](ThreeBody/PredictionPatch.lean)
and [the jet law](ThreeBody/JetUniform.lean) have general mass inputs;
[the grid reduction](ThreeBody/PredictionTubes.lean) specializes to
`(1,μ,μ)` and a depth-dependent time window. [TB-70](ThreeBody/BlockComplete.lean)
requires `Uniform.Promised`, including common polynomial fits, and
uses the **undamped** lift. Neither a compact group nor physical
tangent bounds alone prove these hypotheses.

**Plan.** For a compact carrier of an onto real series step, use
orbit-only kernel estimates, bounded-speed paths and matching visits
to construct commuting translations. Require a fixed-width analytic
germ for evaluating real symmetries, and a weighted one-step error
inequality around the resulting centers. Prove complex intertwining
by real-slice uniqueness. At scale proportional to `2⁻ⁿ`, sum the
quadratic increments to justify the cubic normal radius. Construct
`Patches` and exact tracking, then obtain motion, jets, common fits
and the bit bound for **one** fixed rational launch with arbitrary
positive masses and all dates in the chosen time direction. Check
the full machine output, acceptance, uniqueness and joint error in
an independent Lean contract. The local hypotheses remain inputs;
the machine receives none of them.

**Local refinement before implementation.** Compare the checked
[`step_arc`, `iterate_analytic`](ThreeBody/PredictionStep.lean),
[`slice_smooth`](ThreeBody/PredictionJoint.lean) and
[`propagated`](ThreeBody/ReturnKernel.lean). The series is exact
on a safe cell; apply Gronwall there with the cofactor, restrict
holomorphic iterates to the real slice for continuous derivatives,
and use paths and density to rule out a missing predecessor.
Test the analytic evaluation only on maps moving the chart center
to a nearby point; derive existence of these maps from the rotation.
[`BlockTrial`](ThreeBody/BlockTrial.lean) and
[`BlockLink`](ThreeBody/BlockLink.lean) support compiling a different
success packet: put the inertial answer before the centered
certificate and restore the original query on rejection.

**Result and recheck.** [R16k v1](research/R16k.md) proves the
conditional chain in Lean, including exact tracking, the shared
quadratic budget, the first successful trial and the time bound
on the original query with inertial readout. The checked hypotheses
are stronger than topological equicontinuity: the real evaluation
law has a uniform holomorphic extension and the gauge controls all
complex errors, even in the reciprocal offsets. Figueras–Haro's
given torus, AJ's coded velocity, Gao's input families and numerical
growth rates do not settle these conditions for a fixed rational
orbit. No realization or necessity claim is inferred.

## TB-98 · Checked orbit addition from forward bounds

**Before formalization.** [Kellendonk–Lenz §2 Thm 2.4](https://arxiv.org/pdf/1105.3855)
states Ellis's rotation result for an equicontinuous minimal group
action. We start with an onto step on a compact metric space,
finite forward Lipschitz bounds and a mesh condition at one launch.
No minimality, inverse control or group law is given. The pinned
[CompactCurves.family_compact](foundation/three-body-lean/ThreeBody/CompactCurves.lean)
uses Arzelà–Ascoli for bounded Hölder paths. Mathlib supplies closed
projection, closed graph and dense range induction. The ChaosTools
finite perturbations compared below supply none of these hypotheses.

**Lean target.** Derive the budget of `ReturnRigidity.modulus` from
one algebraic rate in the horizon bit length. Extend addition of
orbit indices by a closed relation, prove uniqueness from the
modulus, and obtain continuous inversion by compact projection.
Prove the action of every continuous commuting map in the same
coordinates. Check the entire implication independently of the
Lie and analytic statements of R16i. Neither `Chart.return_promise`
nor `Binary.launch_only` takes a compact group law as input.

**Derivative interface before implementation.** Use Mathlib
`Flow.map_add`, `HasFDerivAt.comp_hasDerivWithinAt` and
`norm_image_sub_le_of_norm_deriv_le_segment_01'`. On bounded-speed
paths in a compact carrier, differentiate `g=0` to put the velocities
in the actual kernel, then apply the forward derivative envelope
and mean value theorem. Allow an arbitrary envelope with its
corresponding visit rate. The path, flow and rate hypotheses must
stay visible in the exported theorem.

**Orbit-only inputs before implementation.** Figueras–Haro Prop. 2.9
starts from an invariant embedding. The pinned
[SpatialSmoothDistance](foundation/three-body-lean/ThreeBody/SpatialSmoothDistance.lean)
uses Grönwall in a tube. Use Mathlib's zero-data Grönwall theorem
for the cofactor equation. For the restricted derivative estimate
extend kernel vectors locally using `I+T(A_y−A_x)` with `A_x T A_x=A_x`.
Use `NormedRing.inverse_continuousAt` and constant nullity to justify
the extension and pass to the limit from forward visits only.

**Checked result.** [R16j](research/R16j.md) proves the implication
through a continuous group law on the actual signed carrier in Lean.
The Ellis comparison identifies the endpoint; it supplies no step of
the proof. `Review.signed_translation` uses real `b≥0`, a bound only
at forward visits, and an explicit additional coverage inequality.
The checked result does not use R16i's analytic arguments or supply
the premises of the block learner.

## TB-98 · Does rapid filling force translation?

**Before implementation, 18 December 2026.** [R16g §§4–5](research/R16g.md)
gives inverse-polynomial complex width and approximate metrics under
(P) and fast filling. [R16h](research/R16h.md) only needs the state
part at rank equality. Must the state then be analytically conjugate
to a translation in the *original* analytic structure?

- [Borichev's theorem](https://arxiv.org/pdf/math/0304199) constructs
  analytic torus shears with arbitrarily slow unbounded derivative
  growth. [Watanabe Thm 2](https://arxiv.org/pdf/math/0602447)
  realizes prescribed subquadratic upper growth with matching limsup
  on the circle. These are not implications from rapid mesh filling.
  Slow growth by itself is not the uniform bound needed here.
- [Pediconi §4, Thm 4.1](https://arxiv.org/pdf/1906.02988) recalls
  the Bochner–Montgomery theorem on locally compact effective groups
  of differentiable transformations. A compact transitive abelian
  group would supply torus coordinates once compactness in the
  differentiable topology is proved. Changing the analytic structure
  as in Thm 4.4 is insufficient for approximating Cartesian states.
- [Bounemoura–Féjoz Thm E](https://arxiv.org/pdf/1705.06909)
  normalizes near-constant torus fields under a Bruno–Rüssmann
  condition with a constant counterterm. We need the actual field
  on shrinking strips, with no counterterm or time change.
  [Figueras–Haro Prop. 2.9](https://arxiv.org/pdf/2304.10205)
  starts with the embedding we seek. [Gao Thm 1](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/temporal-rank.tex)
  prices common time curves on sets of positive launch volume.
- [ChaosTools local growth](https://github.com/JuliaDynamics/ChaosTools.jl/blob/f8c0eef7e13ba611e6e3398d1110892727f9ca39/src/chaosdetection/lyapunovs/local_growth_rates.jl)
  evolves supplied finite perturbations. [Pinned AJ](foundation/three-body-lean/docs/drafts/fixed_orbit.md)
  uses a real-coded velocity. [SpatialKAM](kam/SpatialKAM.lean)
  with pinned LeanPool uses Diophantine frequencies for a positive
  measure family, not this launch. [ReturnSampling](ThreeBody/ReturnSampling.lean)
  transfers samples and finds a uniform return; it does not bound
  the full family of derivatives independently of the horizon.

**Plan.** Approximate each iterate through `2ⁿ` by one through
`2^(n−1)` on the whole manifold using commutation and the launch net.
Transfer to first derivatives by real differences. Sum the losses to
get compactness, then use near returns for inverses. In analytic torus
coordinates close to the resulting differentiable ones, average
lifted displacements through `2ⁿ` to get exponentially small defect
on a strip of inverse-polynomial width. Use filling to bound the
logarithms of small divisors by every positive power, and prove
convergence of a Fourier correction with the mean controlled by
the invariant rotation vector. Compare the outcome with R16a and
separate the remaining normal response from this state question.

**Finite-order variant before implementation.** With fill distance
`O(H^−c)` through `H` steps the divisor bound should be Diophantine.
Compare [Bounemoura, analytic approximation discussion](https://arxiv.org/pdf/2006.05673)
and the small-field theorem above. Interpolate a real order `r`
state estimate `O(H^b)` against bounded values to get a Lipschitz
bound, then against the shorter-prefix error to get summable `C^q`
differences if `(c−b/r)(r−q)>bq`. Try Fourier truncation of the
resulting `C^q` torus coordinates to start the same analytic iteration
for `q>2d+2+1/c`. This would replace the growing derivative order
and (T) by one fixed order at all durations on faster filled carriers.

**Result and recheck.** [R16i §§2–6](research/R16i.md) proves the
analytic implication on paper. Under (T) alone the forward closure
is already a topological torus and Haar projection gives Hölder
phases, but no analytic upgrade is claimed at that regularity.
Pediconi Thm 4.1 supplies the joint differentiability once the
derivative nets are available. Compare especially Bounemoura–Féjoz
**Thm G** for maps: the averaging identity and invariant displacement
mean here let us normalize the unchanged map on shrinking strips.
The fixed-order criterion improves to `c(r−q)>bq` by first obtaining
a uniform Lipschitz bound and repeating the comparison. This replaces
R16a's given analytic embedding under the stated power filling and
derivative assumptions. Neither the slow-growth examples nor AJ
settles those assumptions at a fixed rational Newtonian launch.
The complex residual response away from rank equality remains separate.

## TB-98 · Which response derivatives survive reduction?

**Before implementation, 18 December 2026.** Can [R16g](research/R16g.md)
omit the high derivatives on the paired directions without assuming
fast filling, inverse tangent control or a connection? Can the state
test itself be made after removing axial rotation?

- [R16f §§2–4](research/R16f.md) uses the exact Newtonian clock and
  inverse tangent bounds to control a symplectically paired quotient.
  [Figueras–Haro Prop. 2.9](https://arxiv.org/pdf/2304.10205) gives
  a triangularization on a supplied ergodic embedding. [R14c §4](paper/slice-blocks.typ)
  applies three-lines to an additive **scalar** log stretch on a
  translated torus with a real invariant normal line. The analogous
  step for a higher-rank quotient needs both a determinant estimate
  and control of the complementary minors. [R14d §10](paper/interval-reset.typ)
  shows why bounding the determinant alone cannot handle a rotation.
- [Montgomery (2), (3), §4](https://arxiv.org/pdf/dg-ga/9510005)
  reconstructs rotation for similar triangles using dynamic and
  geometric integrals. [Dullin–Montgomery Thm 3](https://arxiv.org/pdf/2504.01272)
  distinguishes the planar stratum of the unoriented reduction.
  [R16b §§2–4](research/R16b.md) uses a marker and sums the angle
  on one requested prefix. We need a uniform bound on **changes**
  of angle over nearby phase-space starts, even with local sections.
- [Zung Thm 2.11](https://arxiv.org/pdf/math/0407455) lifts generalized
  Liouville integrability from the quotient. [Fassò–García-Naranjo–Giacobbe
  Thms 1, 3](https://arxiv.org/pdf/1411.7976) characterize reducibility
  via commuting lifts for a free compact connected symmetry over a
  nonresonant torus. [Chierchia–Pinzari, introduction](https://www.mat.uniroma3.it/users/chierchia/PREPRINTS/Chierchia_Pinzari_NBP_10.pdf)
  discuss lifting reduced Diophantine planetary tori including resonant
  drift. Here there may be just one invariant set, without a foliation
  or a frequency inequality. None of these is a bit-cost bound.
- [ChaosTools local growth](https://github.com/JuliaDynamics/ChaosTools.jl/blob/f8c0eef7e13ba611e6e3398d1110892727f9ca39/src/chaosdetection/lyapunovs/local_growth_rates.jl)
  evolves finite perturbations at given points. [Gao](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/temporal-rank.tex)
  treats shared time curves over positive-volume launch sets.
  Pinned [AJ](foundation/three-body-lean/docs/drafts/fixed_orbit.md)
  uses a real-coded velocity; [SpatialSideOrder](foundation/three-body-lean/ThreeBody/SpatialSideOrder.lean)
  compares side jets. Local Lean covers [clock transport](ThreeBody/VirialClock.lean),
  [a scalar strip](ThreeBody/SliceBlocks.lean) and [source estimates](ThreeBody/ReturnSource.lean).

**Plan.** On an analytic carrier use R16g's state argument first.
For `I=TM`, `K=V∩I^⊥Ω`, bound the **inverse** on `V/K` by the
transpose of the forward tangent. Sum local signed log determinants
on the true complex itinerary, transfer the real two-sided volume
bound by three-lines, then recover the forward matrix by cofactors.
Test only `K/(K∩I)` separately. At nonzero spin evaluate the
Newtonian one-form on the axial generator and telescope angular
variations in local sections. Check whether this also forces analytic
constant drift over a translated quotient even when drift resonates.

**Comparison on integration.** [R20c §§1,6](research/R20c.md) (merged
at `713fc23`) asks whether on-carrier value fits and a real bound
can replace the residual fits for `V` larger than `TM`. Its residual
includes the paired directions. Test the **uniform all-rational-date**
case by applying [R16g §2](research/R16g.md) to value-fit source
defects on overlapping charts. This uses other dates in the proof;
it does not justify substituting just the ladder of a single query.

**Result and recheck.** [R16h §§2–4](research/R16h.md) uses the
forward tangent for the inverse on `V/K`. Its cofactors close the
higher-rank log argument; only `K/(I∩K)` remains. At isotropic rank
equality this gives R16g's state-only test without filling and the
uniform version of the R20c implication above. A rotating residual
pair still lacks the cofactor bound. [§§5–6](research/R16h.md#5-rotation-costs-two-endpoint-terms)
derive the commuting lifts over a translated quotient from the
Newtonian form, not a normal form for a surrounding family. Changes
in angle cost two endpoint terms even without translation. For R16b's
nonzero-spin maximal ranks, the saturated torus gives Cartesian
products for the entire horizon via R16's damped proof. The two
new [volume](ThreeBody/ReturnVolume.lean) and [rotation](ThreeBody/ReturnSpin.lean)
modules check estimates in these arguments, not the full bit theorem.

## TB-98 · Testing real derivatives at dyadic times

**Before implementation, 18 December 2026.** [R16f](research/R16f.md)
uses an approximately parallel connection on the residual bundle.
Can real derivatives at just the doubling times replace that
condition? Is the extra tangential control necessary for (P) when
the mesh fills the analytic carrier quickly?

* [Filbir–Mhaskar Thm 5.1](https://arxiv.org/pdf/1006.5123)
  relates fill distance and sampling of diffusion polynomials on
  manifolds. Here the functions include a composition with a short
  time map on a possibly nonalgebraic carrier. Use a holomorphic
  bound and its logarithm instead of a spectral cutoff. [Chebfun
  `standardChop`](https://github.com/chebfun/chebfun/blob/7574c77680d7e82b79626300bf255498271a72df/standardChop.m)
  chooses a tolerance-dependent truncation from computed coefficients;
  it does not certify a long-time source identity from visited points.
* [Figueras–Haro Prop 2.9](https://arxiv.org/pdf/2304.10205)
  uses a translation parametrization. [Haro–Sandin Vidal Thm 3.4](https://arxiv.org/pdf/2403.18566)
  corrects an approximate graph over a rotation using a hyperbolic
  linear inverse. Neither is assumed in the finite source telescope.
  [Gao §1](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/temporal-rank.tex)
  shares curves over positive-volume sets, not the shrinking balls
  of one ray. [Pinned AJ](foundation/three-body-lean/docs/drafts/fixed_orbit.md)
  permits a computable real velocity, with no such derivative estimate.
* [ReturnBoxes.product_error](ThreeBody/ReturnBoxes.lean) pays a
  norm per factor. [ReturnConnection](ThreeBody/ReturnConnection.lean)
  uses a small covariant derivative; [ChartDerivative](ThreeBody/ChartDerivative.lean)
  and [ReturnPromise](ThreeBody/ReturnPromise.lean) start from complex
  estimates. [R16a §5](research/R16a.md) assumes those estimates for
  every duration. Real growth alone in [R14d](research/R14d.md)
  does not supply the complex bound for general linear equations.

**Decision.** On an analytic closure try one derivative order
`ceil(n/log(n+2))` of the constrained response at dyadic durations,
plus real polylogarithmic tangent growth. Compose local Taylor maps
along at most `n+1` pieces, then use the *source* identity to bound
the exact complex iterates and cocycle without a factor loss per
step. Conversely, under fast mesh filling, norm the source defects
of (P) and its finite differences by three-lines and Cauchy. Test
whether a near return controls inverse tangents and recovers the
transverse metric by averaging. Keep the general real-growth question
separate from a converse with a filling hypothesis.

**Result and recheck.** [R16g](research/R16g.md) establishes the
real dyadic criterion on paper without a residual connection or
translation. It is equivalent to (P) on a rapidly filled analytic
closure. At rank equality this also recovers R16f's metric test.
Unlike a spectral mesh bound, [the sampling estimate](ThreeBody/ReturnSampling.lean)
prices the real-to-complex norm ratio of a source defect. Unlike a
hyperbolic correction it uses [finite telescopes](ThreeBody/ReturnSource.lean)
with no long inverse. [R19c](research/R19c.md) probes physical endpoints
of a real relation; here finite differences of (P) on all 21 axes
transfer the ambient derivative using the known real polynomial bound.
The resulting tubes also meet [R20b §6](research/R20b.md#6-exact-constraints-and-a-fixed-launch);
the non-dyadic witnesses there follow from the dyadic derivative
hypothesis together with (T). No cited result derives either it or the
polylogarithmic tangent estimate from TB-98's given real bound.

## TB-98 · Comparing nearby Newtonian returns

**Before implementation, 18 December 2026.** [R16 §§1,3,6–8](research/R16.md)
controls thin balls separately. Can *one-step* geometry on their
common real carrier give the simultaneous approximation (P), without
a parametrization or a long complex transport hypothesis?

* [Bravetti–Jackman–Sloan, n-body scaling](https://arxiv.org/pdf/2206.09911)
  compute `−2q·dp−p·dq` and reduce by scale with a time change.
  [R2](research/R2.md), [LaunchVariation.endpoint](ThreeBody/LaunchVariation.lean)
  and [R18 §4](research/R18-section.md#4-the-characteristic-and-the-time-of-flight)
  give its fixed-energy invariance and section clock. [Nozawa–Royo
  Prieto Thm 4.2](https://aif.centre-mersenne.org/item/10.5802/aif.2885.pdf)
  concerns exact Riemannian foliations and leaf closures on a frame
  bundle, not quantitative estimates for approximate metrics in
  physical time. [Figueras–Haro Prop 2.9](https://arxiv.org/pdf/2304.10205)
  and [R16a](research/R16a.md) start with a translation embedding;
  [R14d](research/R14d.md) can check rotating normal pairs without
  implying complex control. A preserved fibre norm alone does not
  compare products starting on different fibres.
* [Gao Thm 1](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/temporal-rank.tex)
  uses a positive-volume family of launches; one ray with shrinking
  balls does not supply this. [R20 §5](research/R20.md) also varies scale.
  [Pin `dcfa48c` AJ](foundation/three-body-lean/docs/drafts/fixed_orbit.md)
  codes a computable real velocity without the tangent bound;
  [MomentTrace.second](foundation/three-body-lean/ThreeBody/MomentTrace.lean)
  supplies the ordinary virial identity, not recurrence geometry.
  [ChaosTools.jl](https://github.com/JuliaDynamics/ChaosTools.jl/blob/f8c0eef7e13ba611e6e3398d1110892727f9ca39/src/chaosdetection/lyapunovs/local_growth_rates.jl)
  evolves sampled perturbations separately. [R19a](research/R19a.md)
  can pay exponential operator width. [R16c](research/R16c.md) and
  [R16e](research/R16e.md) give finite windows on changing grids.
* [R16-P](research/R16-P.md) fixes chart width; [R16-learn](research/R16-learn.md)
  consumes a shared promise. Use the three-lines bound in
  [SliceBlocks](ThreeBody/SliceBlocks.lean), retaining the explicit
  radius costs in ambient truncation and Bernstein localization.

**Decision.** Complete an almost invariant transverse metric by the
Newtonian clock row. Test only a fixed short arc. Continue the small
real defect to a thin strip, telescope its connection defect and
bootstrap spatial derivatives there. Use the symplectic filtration
and, for a nonzero residual, a separate connection comparison. Derive
the union estimate, accounting for damping, the normal tube and
shrinking chart radii. Separate this conditional implication from the
question whether polynomial real growth supplies the geometry.

**Result and recheck.** [R16f](research/R16f.md) replaces R16a's
translation at rank equality by an analytic isotropic orbit closure
and finite-order real transverse metrics with exponentially small
one-step defect. A connection test covers a nonzero residual. The
[clock](ThreeBody/VirialClock.lean), [product comparison](ThreeBody/ReturnConnection.lean)
and [changing-width implication to (P)](ThreeBody/ReturnPromise.lean)
have Lean proofs; the passage from geometry to the tubes is on paper.
Section 6 changes the amplitudes in [R14d §10](paper/interval-reset.pdf)
and uses a circle extension (compare [Rouhani, proof of Thm 2.1](https://doi.org/10.4153/CMB-1990-052-7))
to separate approximate metrics from translations for abstract
Hamiltonian flows. [R20a](research/R20a.md) discovers domains for
finite windows near five-tori. Neither that window result nor the
scaling identity proves the transverse estimate, which would imply
tangent growth polynomial in **log** duration. TB-98's implication
under the original hypotheses remains open.

## TB-91 · Endpoint relations on the launch constraints

**Before implementation, 18 December 2026.** Can a finite test bound
only the requested readout, with no path in its input, even when
off-constraint perturbations grow exponentially?

* [Kehlet–Logg (2–3), Thm 1](https://arxiv.org/pdf/1504.06765)
  pair a defect with a terminal adjoint. Their averaged Jacobian uses
  the exact solution as well as its approximation. [SciMLSensitivity](https://github.com/SciML/SciMLSensitivity.jl/blob/master/src/interpolating_adjoint.jl)
  interpolates the forward solve or recomputes checkpoint intervals.
  [Figueras–Haro Prop 2.9](https://arxiv.org/pdf/2304.10205) and
  [our shear proof](ThreeBody/PredictionShear.lean) need the embedding
  or cylinder. [KAM-dev G1](https://github.com/scottnarmstrong/KAM-dev/blob/b6af80d73f92877f6320683c2a85987b5d765b6b/KAM/Frozen/Theorems/AposterioriKam.lean)
  corrects a small defect under strip, rank, twist and Diophantine
  hypotheses; closeness does not pin an initial point.
* [Platzer–Tan §3](https://arxiv.org/pdf/1802.01226) propagate
  Darboux equalities. [Fantuzzi–Goluskin (2.5), Thm 2.1](https://arxiv.org/pdf/1907.10997)
  test auxiliary functions pointwise, with compact existence assumptions
  for sharpness. Use a separate first-exit barrier for the reciprocal
  graph. [Chen–Mover–Sankaranarayanan Def 2.1](https://home.cs.colorado.edu/~srirams/papers/compositional_emsoft_2017.pdf)
  enclose transitions and compose system components.
  [Brunton et al. (4–6)](https://arxiv.org/pdf/1510.03007) pull
  observables back by composition. [ITK](https://github.com/InsightSoftwareConsortium/ITK/blob/main/Modules/Filtering/DisplacementField/include/itkExponentialDisplacementFieldImageFilter.hxx)
  divides then self-warps a displacement field. Neither sampled warps
  nor the Koopman identity certify a compressed nonlinear composition.
* At `dcfa48c`, [spatial_series](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  has a clock and disk tail; [BJ](foundation/three-body-lean/docs/drafts/polynomial_collapse.md)
  gives rounded ellipsoid search with univariate separation. Use
  [Basu Thm 2.27](https://arxiv.org/pdf/1409.1534) for fixed-dimensional
  real tests instead. [R10](research/R10.md) separates raw sensitivity
  from state cost; [R12](research/R12.md)–[R14d](research/R14d.md)
  constrain variations about proposed tori. [TB-69](research/R16-check.md)
  still bounds every prefix via a two-time kernel. The TB-90 whole-arc
  Grönwall charge need not describe the endpoint.

**Decision.** Use [the remaining-time Lie identity](ThreeBody/CellBound.lean)
once at small scale. Double a two-end relation by universally testing
three constrained states, retaining the full nonlinear difference
before taking absolute values. Apply the thin final test only at launch.
Prove a short synthesis theorem by fitting one level at a time with
slack; distinguish constrained amplification from approximation width
by testing a shearing family. Charge safety, search and separation.

**Result.** [R20](research/R20.md) and
[EndpointRelation.sound](ThreeBody/EndpointRelation.lean) replace the
unknown averaged Jacobian by polynomial differences at *allowed*
middle states. The independent barrier and exact equalities are
checked on a box. The final fibre alone has to be narrow. Finite
completeness is on paper and can be expensive. For an algebraically
isolated analytic translation, real separation and rounded ellipsoids
find the rows without the translation chart; the accuracy loss is
logarithmic in the horizon. This includes R10 despite its exponential
shape derivative. In contrast a shared thin polynomial sign relation
on scaled copies costs linear total degree even with linear shear
and bounded rescaled gains. Unlike [R17](research/R17.md) this tests
nonlinear signs at one date. It leaves open short construction when
only the selected launch needs a narrow answer. Lean checks the
physical implication, fit inequalities and finite root count; the
complexity and geometric arguments are paper proofs.

## TB-95 · The missing radial sign

**Before implementation, 18 December 2026.** Can exact outer data,
binary energy and spin, all positions and an interval of binary phase
determine a factor-two last-visit window on rational spatial launches?

* [Guardia–Martín–Paradela–Seara, Theorems 1.3–4](https://arxiv.org/pdf/2207.14351)
  give mixed motions and a shift in the planar problem with unequal
  primaries. Neither result pairs rational inputs with identical
  observations. [The Sitnikov integrator](https://github.com/AlejandraTM/HamiltonianDynamicalSystems-SitnikovProblem/blob/b3e0631ac6928caa2d316bd81a16475be5188bd8/Cods/RungeKutta.cpp)
  steps a test body against a prescribed Kepler radius. Here the
  binary responds to the third mass.
* At `dcfa48c`, [AI6–14](foundation/three-body-lean/docs/drafts/final_motions.md)
  gives the transverse axial parabolic graphs and joins.
  [Detection.integer_iff](foundation/three-body-lean/ThreeBody/SpaceFlyoutRecognition.lean)
  requires a successful observation and has no deadline.
  [WindowTail](foundation/WindowTail.lean) gives the permanent tail
  and closed last visit; [TB-87](research/R18-window.md) supplies
  state readings for a short diameter return.
* [R18 v2 §§4,6–7](research/R18-strip.md) supplies an open guard patch
  and a polynomial perturbation budget. [v3 §§1–5,7](research/R18-chain.md)
  supplies the section derivatives and a growing join, with **fixed**
  launch phase and a free terminal phase. [v4](research/R18-survivors.md)
  and [v5](research/R18-counts.md) count survivors; [v6](research/R18-section.md)
  and [v7](research/R18-capture.md) study incoming graph exceptions.
  None of these counts distinguishes two points of one exact fibre.

**Decision.** Couple two finite joins at a low outgoing section by a
common outer speed and opposite binary mean anomalies. The nonzero
parabolic slope should invert the new two-row launch block. Compare
the joins through their common letters using the small cross derivatives
in both directions. Round the shared Cartesian entries once. Check
attenuation, observation ambiguity and the endpoint consequence in
Lean; separate absolute phase accuracy from an exact sign test.

**Result and recheck.** [R18-sign v1](research/R18-sign.md) pairs
`n` and `3n` high flights at opposite launch anomalies by intersecting
two speed graphs. The common launch block is invertible. The outward
cross slope and the inverse incoming chart give a two-sided anomaly
scale `H^(−5n/2) exp(O(n))`, without a small cumulative error assumption.
Shared rounding preserves the exact observation and strict guards.
At `20nH^(3/2)` the diameters differ by order the date. The
[end of AI](foundation/three-body-lean/docs/drafts/final_motions.md#a-finite-time-lower-bound-with-only-the-velocity-varying)
already separates bounded motions at fixed placement with a real
velocity parameter; [AJ1](foundation/three-body-lean/docs/drafts/fixed_orbit.md)
prices fixed-alphabet joins. [BD7–8](foundation/three-body-lean/docs/drafts/repeated_precision.md#necessary-velocity-precision-through-many-periods)
already separates rational velocities at common energy and spin after
repeated near-collapse. Here the full outer state and unsigned inner
radial speed agree exactly, and both last visits are finite but
incompatible. One exact sign resolves this fibre. [Lean](ThreeBody/ReturnSign.lean)
checks the matching and gap reductions and observation consequences;
the physical application is on paper. No exact-input cost lower bound
or frequency of such pairs follows.

## TB-99 · A common endpoint phase on a launch cell

**Before implementation, 18 December 2026.** Can we replace the
global operator of [R19a](research/R19a.md) by compressed local
checks and cover an entire dyadic launch cell with one chart?
Require polynomial work through `2^floor(B/5)` on a positive
fraction of the R16c spatial cells, both signs and all precisions.

* [Figueras–Haro Prop. 2.9](https://arxiv.org/pdf/2304.10205)
  triangularizes the variation along a given ergodic embedding
  with first integrals. [R16a §1](research/R16a.md) uses the
  transverse rotation plane in space. [R16c §§2–3](research/R16c.md)
  gives the physical linear bound and quadratic first exit;
  [TB-73](research/R16-integration.md) supplies actual five-tori.
  This controls the size of the physical second derivative, not a
  chart or its computation from rational data.
* [R16e §§3–6](research/R16e.md) and
  [BoxCheck.interval](ThreeBody/BoxCheck.lean) check real state
  accuracy with a compressed history, not derivative accuracy or
  exact symplecticity of a rounded output. The [common setup](ThreeBody/PredictionTubes.lean#L60-L88)
  takes any fixed launch displacement factor. Check whether a wider
  complex test suffices for Cauchy estimates. [CAPD TimeMap](https://github.com/CAPDGroup/CAPD/blob/99f53fd7a6fb9087c9f83f7e1ce15c2fbcc138bb/capdDynSys/include/capd/poincare/TimeMap.hpp#L220-L302)
  transports jets by integration. [Pinned SpatialFormula](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialFormula.lean#L48-L70)
  charges a series and inverse clock; neither proves this cell cost.
* [Bo–Cai–Wang Thm 2.1](https://arxiv.org/abs/1912.00727)
  use a parameterized generating function near identity. R19a
  bounds only a terminal slope at a point. Try the determinant
  test on the **whole graph** with 19 simultaneous shears.
  The launch identity rows should give a uniform inverse bound,
  allowing a full cell despite the large forward derivative.

**Plan.** Prove the scaled projection is near identity on an
enlargement, invert by a scalar homotopy, and truncate a single
primitive rather than its coordinate rows separately. Test the
generated launch equation and endpoint agreement with rational
polynomials. Account for the compressed arrays and separate exact
symplecticity from accuracy for the true flow. Generalize the
checked selection and common-node arguments in Lean.

**Result and recheck.** [R19b](research/R19b.md) uses the launch
identity rows to bound the **full** Hessian and inverse projection.
The two possible orders of the normalized matrix residual matter:
test both, since the forward derivative need not be small. Unlike
Bo–Cai–Wang Thm 2.1 the flow itself need not be near identity.
The near-identity map is a rescaled projection of its graph.
R16e's real accuracy alone would not justify differentiation. Its
coefficient checks extend to complex launches with the principal
reciprocal test, and the physical displacement estimate gives
`O(H⁴)` second derivatives, sufficient for one branch. On paper
this gives polynomial work on a positive fraction of spatial cells
through `2^floor(B/5)` and an exactly symplectic polynomial-generated
approximation. It still constructs compressed time arrays. The
[Lean reductions](ThreeBody/EndpointCell.lean) and
[wider training theorem](ThreeBody/PredictionNodes.lean) do not yet
prove the full complex checker or the bit theorem. Efficient local
data without shared time arrays remain open.

## TB-96 · Select a single endpoint chart

**Before implementation, 18 December 2026.** Can a finite address
specify a regular mixed germ from a signed ordinary launch before
reading its endpoint? [R19](research/R19.md) charges connected
sheets, not such an address. [Leok–Zhang Thm 1](https://arxiv.org/pdf/1001.1408#page=4)
still need an extremal. [R20 §§1–3](research/R20.md) doubles
relations; its efficient constructor assumes short descriptions
and width. The pinned [spatial_series, at_time, tail](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialFormula.lean#L48-L70)
requires a clock search and pays disk depth.

* [Li et al. §§3–4](https://arxiv.org/abs/2206.09955) collocate
  the Koopman generator from the field and recenter at time checks.
  [ASK_1D](https://github.com/Navarro33/Adaptive-Spectral-Koopman-Method/blob/0a1695cebb34bab474c88ac5ccee8b4eda36a9cd/1D/funcs/ASK_1D.m#L47-L80)
  computes intermediate states. Their linear spectral perturbation
  estimates do not certify a singular Newtonian problem.
  [Bardos–Tadmor §2.1](https://arxiv.org/pdf/1308.5314) compare
  Fourier **projection** with projected transport by an energy
  estimate, warning of collocation aliasing. Extend the linear
  argument to a global periodic cutoff of the 21-dimensional
  [BlockArc lift](ThreeBody/BlockArc.lean#L35-L48), including a
  scalar occupation test for any cutoff encounter. Charge every
  phase mode and the full matrix exponential.
* [Xin §4](https://arxiv.org/pdf/math/0409190) gives formal inverse
  coefficients, not a certified evaluation radius. Use a scalar
  contraction parameter to revert the projected map off centre.
  [R2](research/R2.md) gives the primitive. Mathlib v4.36.0 has
  `Matrix.natDegree_det_X_add_C_le`, `Lagrange.eq_interpolate`
  and `fourierCoeffOn_of_hasDerivAt`; a uniform cutoff, projection
  and evaluation argument is still needed.

**Plan.** Try ten terminal shears using only a vertical derivative.
Interpolate the pencil determinant at `i` and use symplecticity to
prove one passes with slack. Certify a launch box by a scalar
transport, construct only that chart by series inversion, then
invert its initial row. Seek polynomial precision cost with an
explicit, potentially exponential, geometry/date factor. Formalize
the selection and error reductions; separate the analytic arguments.

**Result and recheck.** [R19a](research/R19a.md) gives one local
18-variable phase on paper for each signed ordinary launch. Besides
the input its address is the exponent of a guard scale and one of
ten shears. The determinant test bounds the terminal momentum slope
at fixed initial position, not the conditioning of the entire state.
[Lean](ThreeBody/EndpointChart.lean) checks the interpolation,
rounded selection, relative samples, scalar secant implication,
occupation guard and error reductions. The spatial transport, analytic
inverse and bit bounds are paper arguments. Unlike ASK this uses
Fourier projection and an exponential at the requested date only.
Like the under-resolution warning in Bardos–Tadmor §2, the paid
spatial width can be exponential in duration. Precision cost is
polynomial on bounded dates and geometry. R19 still charges an
expanded atlas. Neither the launch-dependent label nor the shear
bound establishes a fast selector on long recurrent flights.

## TB-93 · Stationary elimination at the two ends

**Before implementation, 18 December 2026.** At one fixed signed
date, can a small regular generating family, or an atlas of them,
describe the ordinary flow graph? Count auxiliary real variables
and connected critical sheets, even if selecting a sheet is free.

* [Leok–Zhang (2)–(7)](https://arxiv.org/pdf/1001.1408#page=3)
  give the type II derivatives and Hamilton–Jacobi equation on a
  differentiable branch. Their extremum still needs a path.
  [Mazzucchelli §§1.1–1.2, 3.2, 4](https://arxiv.org/pdf/1507.08344)
  gives Chaperon's stationary composition for small factors and
  inertia/iteration theory for fixed points. The small-factor
  construction is local here (singular potential). The question is
  about **any** regular replacement, with free distinct endpoint
  variables, not the inertia of one uncompressed factorization.
  [Gootjes-Dreesbach Prop. 3.28](https://arxiv.org/pdf/2104.07415)
  computes a `2n` index change for a family generating one Reeb
  turn. We need a bound across launches at one Newtonian date.
* [Albouy–Ureña Thm 2.2](https://arxiv.org/pdf/2302.06013)
  counts Kepler arcs per half-turn type at prescribed positions.
  [PyKEP](https://github.com/esa/pykep/blob/631c6ed33866e3df19f42b4609635349deafb6e0/src/lambert_problem.cpp#L100-L163)
  caps revolutions and stores `2N+1` numerical solutions. Multiplicity
  alone need not cost that much when launch momentum is given.
  [Doron-Arad–Mossel v1 Def. 1, Thm 1](https://arxiv.org/pdf/2612.22767v1)
  concerns multiplicative distance on varying promised planar rational
  instances, not chart size or one fixed launch.
* [Pinned spatial_series, at_time, tail](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialFormula.lean#L48-L70)
  give a launch series with clock inversion and disk-depth cost.
  [LaunchVariation.endpoint](ThreeBody/LaunchVariation.lean) checks
  the [R2](research/R2.md) first variation given a tangent; neither
  bounds elimination. Mathlib v4.36.0
  [Signature](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/LinearAlgebra/QuadraticForm/Signature.lean)
  supplies maximal definite dimensions and the radical identity.

**Plan.** Compare with the exact short-arc action sum along a compact
path in one sheet. The full Hessian of the difference has constant
nullity 18; restricting it to the reference internal variables costs
at most the other family's auxiliary dimension after quotienting by
the kernel. Force index growth by disjoint vertical variations on
scaled circular launches. Check the finite inertia and atlas argument
in Lean. Price explicit sheets separately from implicit branch rules.

**Result and recheck.** [R19 §§2–4](research/R19.md) gives a paper
bound `Σ(1+k+r) ≥ N` on regular connected sheets at `T=±32N`
with `N` explicit rational launches and clearance one. Here `k` is
auxiliary dimension and `r` counts exchanged coordinates.
[Arnaud–Florio–Roos Thm 3.1](https://arxiv.org/pdf/2207.02155#page=19)
already identifies the Maslov index with the change of fibre Morse
index for an embedded critical locus and transverse ends. Use the
full difference Hessian to compare local lifts directly, including
singular projections. The [Lean reduction](ThreeBody/EndpointIndex.lean)
checks linearized matching, inertia, disjoint extension and the grid
bound given the analytic inputs. The short-action construction and
Newtonian negative tests remain on paper. Unlike enumerating Lambert
solutions, the count needs no ambiguity about which flow is correct.
It charges an expanded atlas; §5 gives a polynomial direct evaluator
on the tests themselves. Implicit launch-only addressing remains open.

## TB-90 · One longer arc against direct propagation

**Before implementation, 18 December 2026.** Can the original TB-88
turn launch reach `T=8,p=32` in a single global coefficient solve?
[TB-85](research/R16-replay.md) reuses a verified kernel only inside
its horizon. Here that ends at one. At [dcfa48c](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialFormula.lean#L48-L70)
disk evaluation charges the inverse clock; the [validated solver](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/checks/src/validated_three_body.py#L298-L321)
certifies a tube per step. [Macomber et al. §§1.2–1.3](https://cdn.techscience.cn/files/CMES/2016/v111n1/cmes.2016.111.029.pdf)
integrate Chebyshev acceleration twice from launch; [OrbitAR7](https://github.com/OrbitAR7/PicardChebyshevNRHO.jl/blob/cbd5bbdf857a6fc9d9c522b3a6249ffe0372863f/src/mcpi.jl)
carries a restricted state across segments. Use one global Picard
iteration scheme, no restart. It encodes the intervening arc and
evaluates trial polynomials at nodes. This is a validation baseline
for full-state prediction, not a sublinear time algorithm. Test exact
coefficient residuals instead of iteration differences. As in
[CappedDate.verify](ThreeBody/CappedDate.lean#L89-L134), use first exit;
here use a moving tube and physical Cartesian acceleration.

**Derivation.** For exact initial positions and velocities, total mass
≤3/4, require per-component kinematic and acceleration residuals and
`w²|xj−xi|²−1` bounded by `e=2^-88` in Chebyshev coefficient one-norm.
Use `w³` in the proposed force, `w(0)>0`, `‖w‖₁≤9/8`. Thus the
trial gaps exceed 7/8 and replacing `w³` by the physical factor changes
each pair force per unit mass by ≤`2e/(7/8)²`. In maximum body
Euclidean position error or one third velocity error, radius 1/16
leaves gaps ≥3/4 on each joining line. The inverse-cube vector field
has derivative norm `2/r³`, giving acceleration Lipschitz constant
`4(3/4)/(3/4)³ < 9` and scaled system constant 3. Scaled residual
≤`2e`; error ≤`2e(exp(24)−1)/3 < 2^-52`, preventing first exit
or collision. Floor each output at 36 bits; even joint rounding
plus the tube fits `2^-32`. Paper implication and Go arithmetic,
not a new Lean replay.

**One bounded comparison.** Same [turn](cmd/predict/testdata/turn.launch),
`T=8,p=32`. One 256-degree, 224-bit trial, 80 whole-arc updates.
Require the exact tests, save the forecast, recheck from saved data,
then compare with independent Cartesian RK4 at 2048/4096/8192 steps.
Require successive Euclidean differences to shrink by four or reach
`10^-12`, discrepancy plus the last difference and `10^-12` to fit
`2^-32`. This is empirical simulator uncertainty. Stop at failure,
120 s per process, 2 GiB RSS, 32 MiB artifact or completion, no tuning
or search. Time production, verification and direct propagation separately.

**Result.** [Cheb.1 and the saved comparison](cmd/arcforecast/README.md)
passed in one trial. Rechecking the written artifact gave residuals
`<2^-204`. RK4 discrepancy plus estimated uncertainty `3.322·10^-11`
fits the target. Production took 8.26 s, separate Go checking 0.25 s
and all three direct integrations 2.505 ms. As in second-order MCPI,
the approximation represents the whole arc, including trial values
between launch and readout. This measures a longer physical interval
than TB-88 but does not extend TB-85's formal checker or establish a
speed advantage.

## TB-87 · Last diameter exit from a launch block

**Before implementation, 18 December 2026.** Can one explicit rational
spatial launch certify `D(0)<R<D(E)`, `D(L)<R` and permanent escape
from `U`, for `0<E<L<U≤2L`? Here `D` is the largest pairwise distance.
[Manwadkar–Trani–Leigh](https://arxiv.org/abs/2004.05475) study
hierarchy changes and lifetime distributions, not this closed visit
set. [R18-strip](research/R18-strip.md) prices two encounters on a
thin grid with unevaluated constants; [R18-survivors](research/R18-survivors.md)
prices late visits under a fixed law. Neither supplies a practical
instance. At [dcfa48c](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpaceFlyoutEquivalence.lean#L29-L64)
the six polynomial signs imply the tidal guard, hence [ordinary
escape and binary bounds](foundation/three-body-lean/ThreeBody/SpatialTidalEscape.lean#L45-L60).
The [detector](foundation/three-body-lean/docs/Detector.md) searches
series arguments without a physical deadline. [Window.sound](foundation/EscapeWindow.lean)
adds `ρ(U)>R` and the earlier visit but does not find them.

Use the [TB-88 constructor](internal/oneblock/forecast.go) and
[TB-85 reuse theorem](ThreeBody/BlockReplay.lean) to address one
polynomial at eighths of the unit horizon. Test exact boxes at `p=32`;
check that the earlier excursion fails the barycenter cut and that
the later visit is on the same ordinary solution by uniqueness.
Keep one portable upper certificate, retarget it in Lean and check
the signs in the pinned workspace. Audit the combined implication.

**Selection and stop rule.** Pair mass `1/4`, light fraction `1/8`,
relative position `(-5/16,61/64,0)`, velocity `(23/64,15/128,21/64)`,
center `(-7,0,0)` at rest. Body zero has mass `1/256`, x position
7 and x speed `81/256`, other coordinates zero. The light member
initially recedes from body zero at about `0.008` in relative range,
but its acceleration toward the heavy member bends that range down.
The barycenter lag `D(0)-14 ≈ 0.298` is below the unit ballistic
advance; `3·14·(81/256)² > 16·65/256` motivates the radial sign.
Set `R=(1+ceil(8192 D(0)))/8192=117129/8192` before any probes.
First unknown: do the small diameter margins survive together with
the block residuals and all six signs? Try this launch once on the
fixed grid, no integration. A failed budget, absent triple or failed
independent replay falsifies this witness; stop at acceptance or
identify the failed inequality. This tests diameter return, not a
return of the outer Jacobi radius or a population rate.

**Result.** [R18-window v1](https://github.com/stefan-ernst/three-body/blob/b97f8bd2748b8957df7261f9a3cb5eeaebf56c5d/research/R18-window.md)
gives `E=1/8`, `L=7/8`, `U=1`. The [joint checker](foundation/WindowReturn.lean)
accepted the [saved forecast](cmd/lastvisit/testdata/return.window).
The permanent tail follows from the pinned inequalities and the
strict barycenter test, which fails at the genuine earlier excursion.
The later return rules out permanence there. One residual suffices
at all three times. The [timings](research/R18-window.md#saved-result)
are for this launch only. The transitive axiom guard passed with
`propext`, `Classical.choice` and `Quot.sound`.

## TB-67 · One certificate on a closed launch cell

**Before implementation, 18 December 2026.** Does the R16c exponential
window admit a *single* checked polynomial-size function of twelve real
launch coordinates and date per successful cell, at arbitrary precision?

* [BW](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/family_positions.md)
  already makes observation time a variable, with an existential cycle
  integer. [Uniform prediction](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/uniform_prediction.md)
  includes collisions and searches uncertainty regions. Both drafts fix
  the physical time bound; neither supplies this growing-window cost.
  [TaylorModels.jl](https://github.com/JuliaIntervals/TaylorModels.jl/blob/master/src/constructors.jl)
  uses a multivariate polynomial plus interval remainder;
  [validated integration](https://github.com/JuliaIntervals/TaylorModels.jl/blob/master/src/valid_integ/validated_integ.jl)
  advances validated steps. [Glau–Mahlstedt, Thm 2.1](https://arxiv.org/pdf/1611.08706)
  uses complex extension for tensor Chebyshev interpolation. We need
  rational nodes, errors on learned labels, and *collected coefficient*
  control through products and time differentiation.
* [Chierchia–Pinzari, Thm 11.2 and Remark 11.2](https://www.mat.uniroma3.it/users/chierchia/REPRINTS/Invent11.pdf)
  give the five-frequency comparison on partially reduced leaves for
  two planets; lifting a totally reduced torus need not give that
  frequency guarantee. Use the checked [spatial input](research/R16-kam.md)
  and [R16c](research/R16c.md) stability, not torus recognition.
  [R16](research/R16.md) and [R16a](research/R16a.md) share duration
  approximants over mesh starts, not launch certificates. The
  [grid lemma](ThreeBody/PlanetaryBlocks.lean) counts nearby corners.
  [TB-85](research/R16-replay.md) only pays a change of launch out of
  one absolute error allowance.
* [Gao, (1),(4)–(7)](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/temporal-rank.tex)
  and [Corollary 1](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/three-body.tex)
  concern shared linear time curves for a family of fixed positive
  volume. Here each dictionary serves volume `2^(-12B)` only.
  [KAM-dev's square-root witness](https://github.com/scottnarmstrong/KAM-dev/blob/b6af80d73f92877f6320683c2a85987b5d765b6b/KAM/Certificate/Model/SqrtWitness.lean)
  controls the branch and denominator separately. Do likewise for
  `q w²−1` rather than testing that defect alone.

**Decision.** Strengthen the [restart quantifier](ThreeBody/PredictionTubes.lean)
to all nearby rational nodes. Use [Form.close](ThreeBody/BlockReference.lean)
at common budgets before search, interpolate the repaired state and
ambient fundamental matrix, then form [the polynomial source inverse](ThreeBody/BlockVolume.lean).
The missing implication is that a fixed larger complex launch polydisk
pays the exponential rational interpolation loss in coefficient norm,
leaving enough slack for the [whole residual gate](research/R16-check.md).
Check the collected launch coefficients by address contractions. Derive
oracle precision separately from a derivative bound.

**Assembly order, before coding the producer.** [TB-70's actual arrays](ThreeBody/BlockAssemble.lean)
already evaluate the fixed polynomial products from repaired jets.
[Close.kernel and Close.jac](ThreeBody/BlockPropagate.lean) bound
*those* products against the products on the true truncated jets,
in the source derivative norm. The loss is fixed polynomial in the
jet bound. Thus we can assemble at each rational node **before** the
tensor transform, reusing the verified cofactor, exact seams and
[trial costs](ThreeBody/BlockComplete.lean). This changes the finite
polynomial; recheck every residual after interpolation. Mathlib's
[`Lagrange.eq_interpolate`](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/LinearAlgebra/Lagrange.lean)
supplies univariate reproduction; it does not bound the tensor inverse.

**Result.** [R16e v1](research/R16e.md) gives a paper proof for a
positive fraction of shrinking cells at the R16c horizon. The
[complex lift and derivative disk](ThreeBody/BoxDomain.lean) gives
normalized radius `Ω(H²)`. The [collected transform](ThreeBody/BoxTransform.lean)
loses at most `72L` bits against at least `128L` bits of launch
tail decay. The signed [check](ThreeBody/BoxCheck.lean) covers every
real address; the separate [oracle gate](ThreeBody/BoxOracle.lean)
spends `O(H⁻²)` variation against `O(H^(3/2))` word loss at `p≤B`.
This gives a growing time window beyond the fixed-time comparisons.
It shares no dictionary across a family of fixed positive volume,
as required for Gao's obstruction. The mixed tails, simultaneous
acceptance on the family and outer bit-cost composition remain
[paper steps](research/R16e.md#8-scope-and-reproduction).

## TB-88 · A launch-only Go forecast

**Before implementation, 18 December 2026.** Can a bounded producer
instantiate [TB-69](ThreeBody/BlockCheck.lean#L60-L81) for two actual
queries before replay? [Biscani–Izzo §§2–3](https://arxiv.org/html/2105.00800)
give the normalized product recurrence and common subexpression reuse
for smooth explicit ODEs. The numerical step choice does not check a
two-time residual. [GSL's classical RK4](https://www.gnu.org/software/gsl/doc/html/ode-initval.html#stepping-functions)
uses step doubling for error estimation; use this principle only in a
separate Cartesian comparison, not for a proof. At [dcfa48c](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialFormula.lean#L48-L70)
the disk series exists at distinct positions, but inversion needs an
event and the tail depends on its unknown disk argument. `cmd/powercert`
has integer convolutions and `cmd/keplercert` checks a distance; neither
produces this state certificate. Use [Int.Div](https://pkg.go.dev/math/big#Int.Div)
with positive denominators for floor, including negative coefficients.

Implement [TB-86 §§2–5](research/R16-block.md) once, not [TB-70's
scheduled search](research/R16-learn.md#14-the-launch-only-machine).
Scale dyadic masses and state by `S=2^112`, so the full perturbed
field has denominator `S^5`. Sign the field and Jacobian, solve the
backward recurrence with exact diagonal, retain zero keys in the four
collected tests and sample at exact `|T|` before flooring to `p+4` bits.
Check launch brackets and rounding on the input. Use TB-85 records for
independent replay. Only actual acceptance gives [sound](ThreeBody/BlockCheck.lean#L154-L174);
[TB-73](research/R16-integration.md) prices another program on a
positive fraction of sufficiently fine grids, not this attempt.

**Bounded verification.** A = TB-86 §1. Independently choose B with
masses `(1/4,1/8,1/8)`, positions `(-1,0,0),(1,0,0),(0,2,1)`,
velocities `(0,-1/4,0),(0,1/4,0),(1/8,0,-1/4)`, `T=-13/16,p=32`.
Claim: both pass, including independent replay of the saved answers,
within 120 s production, 300 s replay, 2 GiB RSS each and 32 MiB per
certificate. One 96/48/36 attempt per query. Save forecasts before
independent checks. Require rejection of an inadequate budget and
swapped launch. Compare with direct binary64 Cartesian RK4 at the exact
dyadic dates, 64/128/256 equal steps from launch. Require successive
Euclidean differences to shrink by at least four or reach `10^-13`;
charge the entire last difference plus `10^-13` as empirical uncertainty.
Require discrepancy plus uncertainty ≤ `2^-32`. Stop each case at first
failure, cap or completion; report any counterexample or inconclusive
result without tuning. Time direct propagation separately.

**Go result.** [Version 1, records and measurements](https://github.com/stefan-ernst/three-body/tree/69526e97815f85e3f78f09cda0732b758dada450/cmd/predict)
uses [the one-block producer](internal/oneblock/forecast.go) and
[TB-85 framing](internal/blockrecord/record.go). Both signed queries
passed the collected integer tests in under 1.7 s including packing
and file output. They were saved before any external check. Cartesian
RK4 discrepancy plus empirical uncertainty was below `4.88·10^-11`
and `3.08·10^-11`, respectively. Direct propagation was much faster
on these two dates. The numerical comparison does not check existence,
uniqueness or a rigorous error bound. The Go calculation tests only
one candidate, with no prediction for launches it rejects.

**Independent check.** [TB-85's executable](https://github.com/stefan-ernst/three-body/blob/d74a464d810ba988bbb958deef017e613a01ccce/CheckBlock.lean)
accepted A and B in 223.33 s and 218.64 s respectively; see the
[resource and digest record](cmd/predict/README.md#saved-examples-and-measurements).
Under the stated decoding and native execution trust boundary,
`Collect.replay_eq` and `BlockCheck.sound` give ordinary existence,
uniqueness and joint Euclidean error ≤ `2^-32` on each query. This
instantiates the fixed-block check without using a grid membership
assumption or transferring TB-73's complexity result.

## TB-85 · Portable one-block replay

**Before implementation, 18 December 2026.** Can independent executable
Lean check a Go record with exactly the semantics of
[BlockCheck.check](ThreeBody/BlockCheck.lean), including zero keys,
while avoiding the expanded lists of [R16-block §6](research/R16-block.md)?
[Kapela et al.](https://arxiv.org/pdf/2010.07097) and CAPD's
[C1 solver](https://github.com/CAPDGroup/CAPD/blob/99f53fd7a6fb9087c9f83f7e1ce15c2fbcc138bb/capdDynSys/include/capd/dynsys/OdeSolver.hpp)
bound the flow and derivatives of programmable IVPs by validated steps;
they do not consume a rational kernel. At [dcfa48c](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialFormula.lean#L48-L70)
the ordinary launch gives a disk series; event membership and a clock
argument enter evaluation. The [rational decoder](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpaceFlyoutCoulombImpactProgPhysical.lean#L61-L77)
interprets a contact computation given physical hypotheses. Neither is
an executable state record check.

[keplercert](cmd/keplercert/check.go) recomputes bounds in Go;
[powercert](cmd/powercert/spatial_test.go) separates the launch and
untrusted tables for [CheckSpatial](CheckSpatial.lean), with a different
observable. [BlockWire](ThreeBody/BlockWire.lean) proves a left inverse
on valid bit strings; `get` is total, permits trailing data and does
not establish canonical framing of hostile input. Following the single
representation principle of [RFC 8949 §4.2.1](https://www.rfc-editor.org/rfc/rfc8949#section-4.2.1),
use positional canonical rational text and bounded fixed-width coefficient
bytes. Bind by exact launch and forecast equality. Trust framing, decoding,
native execution and resource supervision explicitly, never the proposal.

**Plan.** Prove the singleton-word specialization and a collected scalar
evaluator against TB-69. Preserve both support and linear sums through
products, using [Lean 4.36 HashMap lemmas](https://github.com/leanprover/lean4/blob/v4.36.0/src/lean/Std/Data/HashMap/Lemmas.lean).
Then reuse budget, launch and rounding checks and require exact equality
with the pasted answer. Test [local_acceptance](ThreeBody/BlockStart.lean)
only as an interface fixture, including mismatches and corruption.
For transfer of the same check, predeclare one TB-86 witness and one
independent launch: same positions, masses `(3,1,2)/16`, velocities
`(0,0,0),(0,0,1/2),(-1/4,0,1/8)`, `T=-1,p=32`. Use the same orders
and budgets as TB-86, reversing the field for negative time. Claim:
both independent replays pass within 300 s, 2 GiB RSS and 32 MiB per
artifact. Stop per case at failure, cap or success; no search or tuning.
An implementation defect warrants a corrected check. No inference about
speed vs integration or coverage of a population.

**Extension before implementation.** What if a caller has more than
one launch or date? [Biscani & Izzo §2](https://arxiv.org/pdf/2105.00800)
give dense time output for one Taylor step; CAPD above propagates sets.
[R17](research/R17.md) rules out a small shared linear time library
across its large grid, and [TB-67](https://live.windshift.dev/workspace/TB/item/67)
asks for continuous cell coverage. Here the precise finite question is
smaller: when can one *already verified* set of arrays serve another
exact query without any new residual check? At the pinned `spatial_series`
the coefficients depend on the launch. In contrast, the six conjuncts
of [Arrays.passes](ThreeBody/BlockColumns.lean#L153-L159) mention only
masses and direction from the query. Prove in Lean that equal masses
and direction let us reuse them after rechecking the scalar budget,
launch (including all radicals) and readout. Allow a new `δ` and
precision. Test only as part of local fixture replay, accepting a
small velocity perturbation and rejecting a larger one, a sign change
and a mass change. No claim of resolving arbitrarily close launches
at unbounded precision from a fixed candidate.

**Outcome.** [R16-replay v1](research/R16-replay.md) gives the format,
commands, measurements and trust boundary. Lean proves
[`Collect.replay_eq` and `reuse_checked`](ThreeBody/BlockReplay.lean)
for arbitrary depth-zero arrays and for retargeting after acceptance
at any depth, respectively. The signed unit replays passed in 221.41
and 207.14 seconds; the turn artifact is byte-identical to TB-88's Go
output. Native replay checks data rather than elaborating source; file
decoding and execution remain trusted. The local batch exercised a
velocity change, two dates and rejection outside the reuse conditions.
Unlike a step enclosure or disk tail this consumes an already finite
two-time residual. Reuse buys readouts inside the verified budget;
it does not prove a uniform spatial approximation across a large grid.

## TB-86 · One affordable spatial block

**Before implementation, 18 December 2026.** Can one launch supply a
whole physical block and its backward kernel with enough coefficient
slack to pay [the exact tests](research/R16-check.md#what-is-checked)?
[Biscani & Izzo §2, (3)–(7)](https://arxiv.org/pdf/2105.00800)
generate normalized derivatives from a smooth explicit ODE by arithmetic
on a decomposition, avoiding symbolic differentiation. Their numerical
step selection and energy tests do not enclose our endpoint.
[Kapela et al.](https://arxiv.org/pdf/2010.07097) cover rigorous flow
and derivative enclosures on sets for programmable smooth fields.
CAPD's [OdeSolver::encloseC1Map](https://github.com/CAPDGroup/CAPD/blob/99f53fd7a6fb9087c9f83f7e1ce15c2fbcc138bb/capdDynSys/include/capd/dynsys/OdeSolver.hpp)
computes Taylor jets and approves a remainder for a step. Neither
step cost prices a rational two-time kernel and its collected powers.

At [dcfa48c](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialFormula.lean#L48-L70),
`spatial_series` starts at distinct positions; `at_time` needs event
membership and `tail` depends on the disk argument. This gives no
physical-date coefficient budget here. [TB-73](research/R16-integration.md)
gives no usable launch cutoff. [TB-70 §§5–6,14](research/R16-learn.md)
pay for a sufficient search under analytic hypotheses. Instead specialize
[TB-69](ThreeBody/BlockCheck.lean) to depth zero: one word, no joins,
one scalar per power. Integrate the formal backward equation by total
degree, fixing the pure target term by the diagonal. Decide the full
residual after rounding, retaining even cancelled keys. No Taylor tail
estimate, supplied trajectory or identification of a good grid point
is needed if this passes.

**One finite check, fixed in advance.** `G=1`, masses `(1/2,1/16,1/16)`,
positions `(0,0,0),(1,0,0),(0,4,0)`, velocities
`(0,0,0),(0,0,3/4),(-3/8,0,0)`, `T=+1,p=32` (inner circular
reference angle 3/4 radian). Try once: `n=d=0`, width one, state 96,
Jacobian 48, total kernel degree 36, floor to 112 fractional bits;
`(r,δ,M,ε,B)=(2^-46,2^-112,2^17,1/8,2^-66)`. Claim: all rational
tests pass, with inner relative endpoint z above 3/5. Allow 120 s
production including checking and 300 s independent replay, 2 GiB
peak per process, 32 MiB certificate. Stop at rejection, disagreement,
cap or completion; report any failed inequality, no trajectory tuning
or parameter sweep. Check by integer convolution and a separate residual
calculation. TB-85/88 own portable Lean replay and Go measurements.

**Result.** [R16-block v1](research/R16-block.md) and the
[integer witness](research/r16_block.py) passed on the first and only
proposal. The full coefficient tests, including the nonlinear box and
the high-degree product tail, give defect `<2⁻⁷⁶`, backward `<2⁻⁵¹`,
kernel `18981/16` and zero diagonal error after the respective key
counts. The relative z is between 0.681 and 0.682. Proposal plus
arithmetic check took 11.49 s, peak RSS 50,593,792 bytes, packed
coefficients 5,338,992 bytes. This checks the singleton-word reduction
on paper and in Python; the Lean theorem is the existing implication
from `BlockCheck.check`. The literal expanded checker lists and TB-70
cofactor wire exceed the caps (§6). The result relies on exact early
collection, not on CAPD remainder control, numerical energy conservation,
the pinned disk tail or a practical cutoff in the uniform theorem.
The next verification step is to replay this shape in Lean with the
same syntactic support, including zero coefficients.

## TB-89 · Capture as an incoming flux limit

**Before implementation, 18 December 2026.** Can [R18-T](research/R18-section.md)
be decided by the residence distribution of nearby positive-speed
arrivals? In particular could slow escape contaminate its limit?

* [Gorodetski–Kaloshin, introduction and Theorems 2–3](https://arxiv.org/html/2610.25750)
  omit parabolic cases from the ambient measure table. Their maximal
  dimension results concern two-sided oscillation in restricted problems.
  [Guardia et al., Theorem 1.3](https://arxiv.org/pdf/2207.14351)
  includes examples of both kinds of capture, not a measure estimate.
* [Meiss, Lemma 1](https://arxiv.org/pdf/1501.04364) gives mean transit
  time for incoming **volume**; [Kol, (20)–(25), (65)–(67)](https://doi.org/10.1007/s10569-021-10015-x)
  distinguishes asymptotic flux, binary phase and an ergodic decay
  model. Neither controls concentration in shrinking normal strips.
  [Burns–Wilkinson, §1.5](https://arxiv.org/abs/math/0510234) explain
  absolute continuity of strong stable foliations under partial
  hyperbolicity; there is no such hypothesis on this incoming set.
* Pin `dcfa48c`: [global flow](foundation/three-body-lean/docs/drafts/global_flow.md)
  and [budget G1–3](foundation/three-body-lean/docs/drafts/global_budget.md)
  give a compact polynomial core, isolation scale and clock comparison.
  [global_variations.py](foundation/three-body-lean/checks/src/global_variations.py)
  propagates signed variations on supplied finite chains. The pin's
  [AW](foundation/three-body-lean/docs/drafts/exact_words_check.md)
  hyperbolicity is local to particular reduced coding boxes. The local
  Lean `ReturnTrace.occupation` and `ParabolicSection.circle` address
  volume and phase separately.

**Decision.** Use the fixed-energy symplectic pairing with the v6
phase direction to orient both sides of an open parabolic coincidence.
Try to identify capture with the loss of tightness of ordinary core
residence from the positive side alone. Combine finite ambient
occupation with a one-direction perturbation in the regularized flow
to test whether captured graph points must be transversely unstable.

**Result and comparison.** [R18 v7](research/R18-capture.md) identifies
the graph capture mass as the loss of tightness of regularized core
residence on positive-speed incoming strips. Even an open parabolic
coincidence transmits the positive side to the positive side, so this
test does not need R18-D. Ambient occupation gives a finite integral
of inverse transverse response on core visits. Stable plaques with
absolutely continuous transverse transport give another exclusion;
neither a global plaque theorem nor a uniform near-zero residence
tail follows from the sources above. [Lean](ThreeBody/CaptureTrace.lean)
checks the normal sign, moment limits, nonsummable-width criterion
(R18-W), integrable-width implication and quadratic perturbation
barrier given the dynamical inputs.

## TB-84 · Exceptional sets on the incoming parabolic graph

**Before implementation, 18 December 2026.** Which failure sets in
[R18-P](research/R18-counts.md#4-r18-p--a-null-set-on-an-incoming-section)
can carry ten-dimensional measure? A null set for ordinary volume
need not be null on this graph.

* [Saari 1971, introduction](https://doi.org/10.1090/S0002-9947-1971-0295648-8)
  describes the spatial binary collision dimension including the
  time parameter. [Saari 1984, §6](https://doi.org/10.1016/0022-0396(84)90072-X)
  treats dispersing clusters, explicitly excluding a bounded binary
  from that argument. [Zhao §3](https://arxiv.org/pdf/1308.2484)
  gives the KS circle quotient and analytic regularized Hamiltonian.
* [McGehee 1973](https://doi.org/10.1016/0022-0396(73)90077-6)
  proves analyticity for special problems. [Baldomá–Fontich–Martín
  §4](https://mat.upc.edu/en/people/immaculada.baldoma/articles-publicats/invariantmanifoldsparami.pdf)
  treats spatial **restricted** dynamics. [Guardia–Paradela,
  Theorems 5.3–4](https://arxiv.org/pdf/2512.02133) concern the planar
  positive-mass problem (§7 is restricted). [Guardia et al.,
  Theorems 1.3 and 4.5](https://arxiv.org/pdf/2207.14351) give mixed
  final motions and scattering channels with unequal inner masses.
  [Delshams et al., Prop. 5](https://doi.org/10.1007/s00220-018-3248-z)
  adapt symplectic scattering to restricted parabolic channels.
  A transverse channel and a whole open coincidence of two sheets
  have different dimensions. [Mityagin, Prop. 0](https://arxiv.org/pdf/1512.07276)
  gives the real analytic null alternative on connected charts.
* Pin `dcfa48c`: [AA9](foundation/three-body-lean/docs/drafts/fast_forecast.md)
  and [BW1–2](foundation/three-body-lean/docs/drafts/family_positions.md)
  give oscillator equations and complex hyperbolic tail estimates.
  [spatial_regularized.py](foundation/three-body-lean/checks/src/spatial_regularized.py)
  encloses finite KS steps. [RadialSpatial](foundation/three-body-lean/ThreeBody/SpaceFlyoutRadialSpatial.lean)
  addresses vanishing limiting spin, [test_iff_guard](foundation/three-body-lean/ThreeBody/SpaceFlyoutEquivalence.lean)
  the finite signs. These do not count such ends on the incoming graph.

**Decision.** Project collision and zero-spin charts to the incoming
section, using an oscillator angle and a terminal exterior energy
condition for parabolic ends. Use analyticity to upgrade positive
measure of doubly parabolic scattering to open coincidence. Test
continuation around a phase circle via the fixed-energy primitive
`p dq − 2 d(q·p)` and the two asymptotic epochs. Check dimension,
analytic nullity and period obstructions in Lean. Keep recurrent
capture distinct from an outgoing parabolic end.

**Result and comparison.** [R18 v6](research/R18-section.md) gives
a paper reduction for all three spatial orderings. A finite collision
or a radial limiting binary on escape uses at most nine parameters
after section transport. In particular a zero-spin example in the
pin does not contradict nullity. For zero exterior speed, a weighted
terminal equation in KS angle gives an analytic graph. The oscillating
clock error needs cancellation to identify the limiting binary phase.
An open coincidence of parabolic graphs maps whole phase circles to
circles of **equal period**: the fixed-energy primitive bounds passage
time on any proper arc. The cited transverse intersections do not
provide such a coincidence or rule one out elsewhere. R18-P is
equivalent to null bounded/oscillatory capture (R18-T) and density of
bases with at least one escaping phase (R18-D). Neither follows from
ambient volume bounds or known example channels. [Lean](ThreeBody/ParabolicSection.lean)
checks the dimension, analytic null alternative, conditional obstruction
and lifted phase inequalities; the dynamical steps are paper proofs.

## TB-83 · A growing number of returns under the same law

**Before implementation, 18 December 2026.** In [R18 v4 §6](research/R18-survivors.md)
can we keep a positive conditional fraction for an unbounded minimum
`k(T)`? The denominator includes every itinerary with the requisite
alternations and a late inside witness. The fixed-`k` theorem gives
no common lower constant.

* [Manwadkar et al., §§2.3–4, 5.3 and Fig. 10](https://arxiv.org/html/2004.05475v2)
  count scrambles and hierarchical excursions with **tsunami**.
  Their mass choices, hierarchy threshold and duration cut differ
  from our diameter crossings. A histogram dominated by short lists
  supplies no bound conditional on long lists. [Meiss, §V.1, Lemma 1](https://arxiv.org/html/1501.04364v2)
  relates mean transit counts to accessible volume for maps. It
  explicitly distinguishes higher moments. We need control on
  shrinking energy strips near escape, not only finite mean.
* [Gorodetski–Kaloshin, introduction and Thm 2](https://arxiv.org/html/2610.25750)
  distinguish full-volume final-motion questions from full Hausdorff
  dimension in restricted models. Even an ambient null theorem such
  as [Fleischer–Knauf 2.5](https://arxiv.org/pdf/1802.08564) for
  collisions cannot be restricted to an incoming parabolic graph
  by Fubini at a prescribed limiting speed of zero.
* Pin `dcfa48c`: [AI1](foundation/three-body-lean/docs/drafts/final_motions.md)
  controls distant legs; [AJ1](foundation/three-body-lean/docs/drafts/fixed_orbit.md)
  constructs finite-alphabet joins in compact tubes. [AL3](foundation/three-body-lean/docs/drafts/intrinsic_length.md)
  prices a trajectory by integrated size; [AT5](foundation/three-body-lean/docs/drafts/forecast_probability.md)
  can still charge linear physical time at negative energy.
  [Six](foundation/three-body-lean/ThreeBody/SpaceFlyoutSix.lean)
  supplies strict tests. Locally [Survivor](ThreeBody/Survivor.lean)
  has no count variable and [ReturnChain](ThreeBody/ReturnChain.lean)
  prices distortion only on prescribed families.

**Decision.** Integrate diameter variation in a fixed annulus for an
all-future count bound. Quantify the v4 lower construction with
fixed-length joins and a moving comparison cut: exponential losses
in `k` are affordable at logarithmic counts. To isolate what this
misses, charge failed long-flight predictions to the two marginal
parabolic sections, using flux rather than independence. Check the
thin-strip and growing-count reductions in Lean. Do not assume an
escape law on the limiting sections.

**Result and comparison.** [R18 v5](research/R18-counts.md) proves
on paper finite mean count by stopped annular variation and a
conditional discovery lower bound `c exp(−Ck)` by quantitative
transfer from a moving high section. Per-launch work is polynomial
in `k+log T`, including rechecking. These estimates allow opposite
answers about a uniform fraction even for abstract finite-mean
populations. Resolving **R18-P** on ten-dimensional parabolic
sections would give coverage tending to one for some growing
minimum via two separate flux estimates. No ambient null theorem
or measured histogram above supplies this hypothesis.
[Lean](ThreeBody/ReturnTrace.lean) checks countable occupation,
the normalized strip limit and a conditional diagonal argument.

## TB-81 · Physical-time survivors without an itinerary

**Before implementation, 18 December 2026.** For a fixed open
negative-energy scattering ensemble, can the fraction returning inside
diameter 3 at some time `≥T` be bounded above and below at the same
order, with a comparable mass of fast last-exit reports? Count every
ordinary late visit, not just launches known to escape. Distinguish
elapsed time, encounter count, and point versus cell sampling.

* [Shevchenko, § on the Kepler map](https://arxiv.org/html/0907.1773v4)
  discusses the cumulative `T^(-2/3)` law, smooth-energy and tail
  assumptions and independent-phase models. [Orlov et al., Table 2](https://academic.oup.com/mnras/article/408/3/1623/1074285)
  fit simulated equal-mass ensembles. [Urminsky–Heggie §2](https://arxiv.org/abs/0810.5461)
  use a restricted model and sufficient energy test. Neither fitting
  an exponent nor imposing a random return phase gives a uniform
  bound on the full deterministic survivor denominator.
* [Lewenkopf–Vallejos, §§II.1–2](https://arxiv.org/pdf/quant-ph/0406056)
  relate first-entry dwell times to accessible volume by disjoint
  iterates. [Stoyanov, Thm 1.1](https://arxiv.org/abs/1601.03828)
  gives a Santaló formula with trapping for billiards. Here the
  interaction is singular and the returning region grows with time.
  At pin `dcfa48c`, [AI1](foundation/three-body-lean/docs/drafts/final_motions.md)
  gives radial concavity, [AT](foundation/three-body-lean/docs/drafts/forecast_probability.md)
  uses stopped-flow density and flux, and [CH](foundation/three-body-lean/docs/drafts/phase_law.md)
  treats one observation. [verify_flux_budget.py](foundation/three-body-lean/checks/research/verify_flux_budget.py)
  checks constants for other bounds. [R18 v3](research/R18-chain.md)
  and [ReturnChain](ThreeBody/ReturnChain.lean) require narrow prescribed
  prefixes. No survivor cost bound follows from those counts.

**Decision.** Pack fixed-time translates of the entire survivor set.
In the far field integrate the angular momentum cap and the two-sided
turn-speed bound, and in the core integrate a bounded energy shell.
For a matching lower bound use the **apocenter** as a flux section.
Compare both half-flights with the Kepler orbit tangent there, with
integrable phase error. Vary apocenter height and binary phase to hit
an incoming scattering patch and an outgoing guard simultaneously.
Use the v2 block bound for whole rational input cells. Check disjoint
packing, the radial time comparison and rate conversion in Lean.

**Result and comparison.** [R18 v4](research/R18-survivors.md)
gets two-sided order `T^(-2/3)` for a fixed open spatial scattering
ensemble. The exponent agrees with the statistical precedents above.
Unlike a renewal argument, the packing bound includes every itinerary;
the two endpoint phases are counted by a deterministic apex clock.
The probability of fast certification has the same order. The
[Fleischer–Knauf collision null theorem, 2.5](https://arxiv.org/pdf/1802.08564)
is used only for a fixed-horizon fine-grid corollary. The effective
logarithmic-bit statement is for the continuous law and robust cells.
[Survivor](ThreeBody/Survivor.lean) checks the packing inequality,
cubic-scale conversion and integrated clock error. The dynamics and
bit algorithm are paper proofs. No universality across launch laws,
asymptotic coefficient or growing-encounter conditional rate follows.

## TB-80 · Many long returns before the last exit

**Before implementation, 18 December 2026.** Can one retain at least
1% on a uniform initial-speed interval for each of many prescribed
prefixes, with an unbounded number of comparable long flights?
Condition on returns, not ejection or the terminal phase. The v2 strip
itself does not imply a conditional fraction for its survivors.

* [Guardia's lecture, return map and parabolic lemma](https://web.mat.upc.edu/marcel.guardia/Lecture4Engelberg.pdf)
  explains the spiralling and area form in restricted Sitnikov.
  [Parabolic saddles, Prop. 2.4 and Appendix B](https://doi.org/10.1007/s00220-025-05299-1)
  gives precise powers including the inverse `T^(-5/3)` cross
  derivative in saddle coordinates; the Sitnikov application is
  massless. [GMPS](https://arxiv.org/pdf/2207.14351) constructs
  planar symbolic sets. Existence and expansion alone do not bound
  the distortion of a growing product on a rational launch mesh.
* At pin `dcfa48c`, [AI9–14](foundation/three-body-lean/docs/drafts/final_motions.md)
  uses the positive-mass fixed-energy mean-anomaly Hamiltonian,
  transverse parabolic graphs and a nearest-neighbor contraction.
  Prescribing its last positive escape coordinate would select the
  outcome. [AJ1](foundation/three-body-lean/docs/drafts/fixed_orbit.md)
  cancels limit graphs and costs inverse coding for a **fixed finite**
  alphabet. [The section software](https://github.com/AlejandraTM/HamiltonianDynamicalSystems-SitnikovProblem/blob/b3e0631ac6928caa2d316bd81a16475be5188bd8/Cods/RungeKutta.cpp)
  uses adaptive steps for a prescribed binary. [R18 v2](research/R18-strip.md)
  prices one flight and [ReturnStrip](ThreeBody/ReturnStrip.lean)
  proves a volume-to-grid implication; a single initial-speed slice
  has no section volume.

**Plan.** Match the two low legs, at fixed height, to the scaled
turning region, using the exact flux determinant for the inverse leg.
Prove a rank-one derivative with a power-saving remainder on each
long branch. Transversality makes the product a scalar expansion
times almost the same projection at every site. Solve for the two
ends of an initial interval by the finite join contraction with a
free final outbound deficit. Count complete turns of the final phase
on the **uniform initial mesh**, then use v2 to enclose perturbed
spatial launches. Check a product bound and phase count in Lean.

**Result and comparison.** [R18 v3](research/R18-chain.md) gives
the physical section derivative for fixed positive masses with a
uniform power error. Its exponent agrees with the inverse `5/3`
time power above. AI's qualitative convergence alone would not
control the product; the limiting projection does. The AJ residual
solve now uses growing letters and no last ejection condition.
The conditional rate is ≥1/64 for each word; the total width of
these words on the reference curve decays as calculated in §5.
[ReturnChain](ThreeBody/ReturnChain.lean) checks the normalized
product and discrete phase count, not the physical hypotheses or
the bit algorithm. No fixed-distribution rate follows.

## TB-78 · Finding the last return after a long excursion

**Before implementation, 18 December 2026.** Can a fixed positive
fraction of a specified near-threshold family of exact spatial
launches admit factor-two windows in polynomial bit cost in log time?
Fix the masses and radius as the delay grows. Charge family construction
as well as the predictor. Do not select the inputs by detector success.

* [McGehee §9](https://www-users.cse.umn.edu/~mcgehee/publications/McGehee1973/McGehee1973JDiffEq14p70.pdf)
  treats the parabolic manifold in the symmetric positive-mass
  Sitnikov problem. [Guardia–Martín–Paradela–Seara, Theorems 1.3–4
  and §2.3](https://arxiv.org/pdf/2207.14351) construct mixed final
  motions and symbolic dynamics in the **planar** problem. These
  existence theorems do not supply rational sampling fractions or
  algorithms to certify a physical deadline.
* At pin `dcfa48c`, [draft AI, (AI3)–(AI14)](foundation/three-body-lean/docs/drafts/final_motions.md)
  gives positive-mass axial joins, an explicit first-order splitting
  integral and a threshold argument. [AJ](foundation/three-body-lean/docs/drafts/fixed_orbit.md)
  prices inverse coding for a **fixed finite alphabet** with a real
  velocity. [The example software](https://github.com/IlgamF/Sitnikov_problem/blob/8d84d5484473f5d07de071ff99dc128d95f3e1ca/model.py)
  advances positions and velocities by steps. [Draft AA, (AA11)–(AA14)](foundation/three-body-lean/docs/drafts/fast_forecast.md)
  compresses cycles by differences but its general cost includes
  `H E₋^(3/2)`. [R7](research/R7.md) controls a fixed escaping
  launch, not varying long returns. [Gelfreich–Vieiro, Thm 1](https://arxiv.org/abs/2411.03188)
  approximate a near-identity map by an autonomous flow. We need
  arbitrarily accurate high powers and their bit costs. [TB-77](research/R18.md)
  proves soundness from given arrays. [PlanetaryBlocks](ThreeBody/PlanetaryBlocks.lean)
  transfers volume to grids, but needs a stability radius.

**Decision and proof plan.** Use a recalculated Kepler period, multiply
the whole period displacement by a formal variable and power the map
by truncated composition. Bound the number of blocks by radial shells,
not by elapsed time. On a large section use radial energy as shooting
coordinate; control its derivative despite phase shear by the
quadrupole decay. Generate a thin outgoing strip independently of the
incoming phase. Use the axial energy kick only to open a returning
patch leading to ejection, then use section flux conservation rather
than phase equidistribution to count launches in the strip. Transfer
the count to exact rational launches by a polynomial stability bound.
Check the finite power and counting implications in Lean. The analytic
and spatial estimates require a separate paper proof.

**Quantitative refinement before the count.** In AI3 take the regular
limit of the *equations* at zero axial mass, only for a strict finite
passage. On an incoming parabolic leg integrate the softened energy
from infinity: the error is `O(e (1+z²)^(-3/2))`, so the central phase
differs from the circular prediction by `O(e)` uniformly in the section
height. Use a quarter circle of favorable phases, keep four fifths of
the other coordinates, then pass to a fixed positive rational mass by
continuity. For the spatial tube, estimate changes of tilt, outer
direction and outer angular momentum **relative** to their widths:
axial symmetry kills the inhomogeneous torque. The target is now a
numerical fraction, `1/100`, using the Jacobian inequality in Mathlib's
`MeasureTheory/Function/Jacobian.lean`. Gelfreich–Vieiro's proof of
Thm 1 uses exactly the scalar displacement homotopy; here retain the
Taylor series of the powered map itself.

**Result and comparison.** [R18 v2](research/R18-strip.md) uses the
AI kick only on a finite passage, keeps both angles free at launch
and counts the inverse image by flux. This is a deterministic fraction
in a shrinking energy strip, not a lifetime law or a result about
infinite itineraries. Unlike AA's global estimate, the shell count
charges one returning flight logarithmically; unlike R7 it requires
no asymptotic escaping tail to cover the long interval. The v1
detector delay obstruction is avoided by a fixed robust ejection
patch. [ReturnStrip](ThreeBody/ReturnStrip.lean) proves the powered
map tail and the 1% grid implication. The physical estimates, bit
algorithm and composition with the detector remain paper proofs.

## TB-77 · Last exit at a launch radius

**Before implementation, 18 December 2026.** For an ordinary rational
spatial launch inside a prescribed diameter `R`, can two certified
physical dates bound the **last** visit to `D ≤ R` within a factor two?
[Mushkin–Katz §§2–4, App. B](https://arxiv.org/pdf/2005.03669)
estimate typical disruption times for hierarchical eccentric triples;
their integrations stop on a distance/energy criterion or a step cap.
[Manwadkar–Trani–Leigh §§2,5](https://arxiv.org/abs/2004.05475) find
long hierarchical excursions in numerical lifetime distributions.
Neither gives a deterministic no-return interval for one exact input.

At the pin, [recognition](foundation/three-body-lean/docs/Detection.md)
and the [rational search](foundation/three-body-lean/ThreeBody/SpaceFlyoutRational.lean)
characterize linear escape with a separated bounded pair on a maximal
regularized motion. Series probes can pass after earlier collisions,
and eventual success has no deadline relative to last exit.
[Burrau](foundation/three-body-lean/docs/Burrau.md) checks a finite
prefix in 3,896 steps then proves an infinite tail. [TB-69](ThreeBody/BlockCheck.lean)
instead certifies an ordinary segment and endpoint error from supplied
rational arrays, without a search bound for repeated encounters.

**Decision.** Compare squared distances on a lower box and the
[six inequalities](foundation/three-body-lean/ThreeBody/SpaceFlyoutSix.lean)
plus `ρ > R` on an upper box. Use ordinary uniqueness on the overlap,
restart [tidal escape](foundation/three-body-lean/ThreeBody/SpatialTidalEscape.lean)
at the upper endpoint and join position and velocity with matching
derivatives. Convexity gives `D ≥ ρ`; compactness gives a last visit.
Check separately whether a late detector can defeat this format even
for exact endpoints. Price discovery separately from the finite test.

**Delay test, before its proof.** [SpatialTidalWitness](foundation/three-body-lean/ThreeBody/SpatialTidalWitness.lean)
already separates an adjustable test from fixed aspect tests at time
zero. [SpaceFlyoutMargins.radius_obstruction](foundation/three-body-lean/ThreeBody/SpaceFlyoutMargins.lean)
requires `ρ > 8r`. To compare with an actual last exit, put the outgoing
axis perpendicular to the initial pair, retain the witness's scalar
data and use [Bounds.confine](foundation/three-body-lean/ThreeBody/SpatialTidalEnergy.lean)
to control the decrease of `r²`. The mean squared outer edge then
forces immediate and permanent growth above the launch diameter.
Compare shrinking rational radius excess with a fixed interval of
aspect failure. This tests a verifier format, not hardness of prediction.

**Control for the obstruction, before implementation.** Test whether
the *same* radii admit direct windows. Combine the all-time squared
diameter lower bound with [the pin's inverse-square estimate](foundation/three-body-lean/ThreeBody/SpatialBurrauForce.lean)
`Newton.Tight.pull_size` and Mathlib's segment mean-value theorem
`norm_image_sub_le_of_norm_deriv_le_segment'` twice. The tidal floor
should give a short-time upper slope below 44 for the squared diameter,
enough to distinguish detector delay from prediction cost.

**Result.** [R18](research/R18.md) gives a Boolean verifier and a
separation. [Window.sound](foundation/EscapeWindow.lean) proves the
factor-two last-visit guarantee and an ordinary infinite future from
acceptance alone. [Delay.delay](foundation/WindowDelay.lean) holds
the rational launch fixed: for any factor, some rational radius defeats
all six-sign observations through that factor times last exit, despite
eventual success. `Delay.direct` gives rational factor-two dates on the
same inputs. This is consistent with eventual recognition and says
nothing about the distribution of long excursions. Fast discovery on
an independently specified repeated-encounter family remains open.

## TB-70 · From shared approximation to a launch-only program

**Before implementation, 18 December 2026.** Does [R16 (P)](research/R16.md#1-field-and-precise-sufficient-condition)
on a finite horizon, plus compactness, derivative and local analytic
bounds, give a single algorithm producing [these certificates](research/R16-check.md)
in polynomial bit time? The approximants are proof witnesses only.

* [Awerbuch–Kleinberg Prop. 2.5 and Fig. 2](https://www.cs.cornell.edu/courses/cs683/2007sp/papers/OLSP.pdf)
  use linear optimization over a spanning compact set. Here only the
  current rounded start is available. [Dolgov's implementation](https://github.com/dolgov/tamen/blob/2179572837184fad0d1dfbb7f4837c011142e7e7/tamen.m)
  has adaptive splitting and sweeps for discretized time systems,
  without the requisite uniform count. The [pin at dcfa48c](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  gives a series, clock inversion and a disk tail, not bit bounds in the
  physical date. [BitBlocks](ThreeBody/BitBlocks.lean) handles an
  exchange sequence and one prediction, not their adaptive interleaving.
* Mathlib's [TM2ComputableInPolyTime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/TuringMachine/Computable.lean)
  quantifies over all encoded inputs; `FinTM2` requires finiteness
  of the input stack alphabet but we need all work alphabets finite.
  [PTime's Certificate](https://github.com/jfearnley/PTime/blob/17678e5384544a6d274309a77775f9b37f8bca88/PTime/TM/Certificate.lean)
  uses a fixed finite multitape binary machine on every valid encoding.
  [HornerLeft](https://github.com/jfearnley/PTime/blob/17678e5384544a6d274309a77775f9b37f8bca88/PTimeTests/Frontend/Downstream/Followup/HornerLeft.lean)
  handles natural coefficients. Signed rational arithmetic and a
  uniform bounded attempt with unary precision still need justification.

**Decision.** First isolate recursive control, exact rational dual
updates (compare Mathlib `det_updateRow_sum` and `cramer_transpose_apply`),
and one dictionary per height. Count calls by determinant growth;
thread the split-label error invariant through both subcalls so that
the left result certifies the next start before the right recursion.
Then connect (P) to the label estimates, compile, verify and cost the
actual program. The shared interface uses scaled ambient monomials,
one polynomial per duration, per TB-68 comment 6501.

## TB-73 · From local checks to one spatial prediction theorem

**Before implementation, 18 December 2026.** Which parts of the
[R16c statement](research/R16c.md) follow from uniform *local* success
of a costed constructor? In particular, must the interface assume a
single true trajectory or separation at irrational times?

- [Chierchia–Pinzari, Thm 11.2 and Remark 11.2](https://www.mat.uniroma3.it/users/chierchia/REPRINTS/Invent11.pdf)
  gives the same real family on the passive leaves, unlike the
  four-frequency fully reduced result. It does not count rational
  launches. [TB-71 at `5f9ceeb`](https://github.com/stefan-ernst/three-body/blob/5f9ceeb923a5ba24516a1eaa023a8fd0cda33093/research/R16-kam.md)
  still needs matching spatial `Secular` and `Chart`. Use its moving
  Sun convention `(1,μ,μ)`, two position differences followed by two
  velocity differences, and the **undamped** lift of [R16d](research/R16d.md).
  The damped R16c construction cannot be passed directly to TB-69.
- [flyryan `dcfa48c`, SpatialFormula](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  gives clock inversion and conditional velocity readout, not a
  polynomial machine. [TB-69](ThreeBody/BlockCheck.lean) checks a
  single rational date; [PlanetaryBlocks](ThreeBody/PlanetaryBlocks.lean)
  counts real corners for an abstract predicate.
  [Mathlib `fc4f59e5`, Computable](https://github.com/leanprover-community/mathlib4/blob/fc4f59e5/Mathlib/Computability/TuringMachine/Computable.lean)
  counts TM2 steps. Its polytime function structure requires every
  input; `FinTM2` only bundles finiteness for the input stack alphabet.
  Require finite alphabets on **all** stacks, fixed encodings and
  bounded runs on promised queries, including a separately timed check.

**Plan.** Fix the closed target first. Use a countable cover to fix
budgets and an integer unit cube, identify the exact rational mesh,
and apply the fourth-power grid estimate with an explicit base covering
`2^⌊B/5⌋`. Use accepted endpoint queries and `Clip.maximal` for one
real motion. Recover the reciprocal graph bound from bounded rational
trial samples at precision zero by tracking and continuity, then use
`BlockCheck.sound` and uniqueness for every readout. Neither the
selection nor the depth is machine input. The missing local success
theorem needs the physical family, uniform analytic tubes and charts,
TB-68's common approximants and TB-70's bit-level construction (TB-68
comment 6501); a conditional implication will not discharge these.

**Interface update before the launch proof.** [TB-70 `6228a99`](https://github.com/stefan-ernst/three-body/tree/6228a997d4b60ca296624aaa49ec074fe897845a/ThreeBody)
now supplies `BlockLearn.launch_error` and `Promise.fit`, not a timed
constructor. Match [TB-71 `Sun`](https://github.com/stefan-ernst/three-body/blob/5f9ceeb923a5ba24516a1eaa023a8fd0cda33093/kam/SpatialKAM/Sun.lean)
by a coordinate permutation and Haar null-set equivalence. Use
`Spatial.change_bound` on the centered positions, then the difference
of reciprocals, to transfer a fourth-power tube on the 21-dimensional
exact graph to relative inputs. Pay separately for the integer-root
rounding at the first learned row. No change of field or time units.

**Conditional result.** [R16-integration](research/R16-integration.md)
fixes the [closed statement](ThreeBody/PredictionTarget.lean).
[`of_spatial_family`](ThreeBody/PredictionLaunch.lean) proves it from
positive outer volume of ordinary references with countably budgeted
local timed success. Precision-zero trial samples alone suffice for
uniform real bounds **given acceptance**. The matched launch graph
has displacement at most `(2+16/δ²)r` for relative displacement
`r ≤ δ/16`. The [optional proof](kam/Prediction.lean) applies TB-71's
actual `spatial_five_tori`. It still takes `Secular`, `Chart` and the
local construction theorem. Neither CP's measure statement nor TB-70's
first-row fit supplies this construction. The grid horizon
`2^⌊B/5⌋` remains conditional; no R16d machine bound is proved.

**Version 2 plan before implementation.** [TB-68 `80a88d2`](https://github.com/stefan-ernst/three-body/blob/80a88d2d9199781687fb45886b4fd071b677bf3c/ThreeBody/ChartPromise.lean)
and [TB-70 `78f3812`](https://github.com/stefan-ernst/three-body/blob/78f3812f7c8baae47295d4ce2257fb162b3f320a/research/R16-learn.md#9-binary-interface-and-the-scheduler)
now provide the chart and search interfaces. Use the actual binary
`Wire` encodings of the centered rational launch (recoverable relative
coordinates), unary precision and full answer-bearing `Candidate` in
place of v1's independent tapes. Charge `Engine.compose` for the search
including every check, `query_len` for input and `Binary.written` for
all output lengths. `Trial` is an open all-input TM2 implementation
obligation. Use `Grid.bits`, rational divisibility and `Bits` arithmetic
to pay for centering as a linear increase of the launch height.

There is a scale mismatch: `H⁴` times distance small does not give
TB-68's `H⁻⁴` **tracking** allowance after `O(H)` drift. Use the exact
mesh bound and `H⁵ ≤ 2ᴮ` before counting by `PlanetaryBlocks.fraction`.
Use the TB-68 tube at the tracked graph point, Cauchy on the inner
half-ball and Mathlib `fc4f59e5` [convex mean value](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/MeanValue.lean)
to derive TB-70's enlarged-zone Lipschitz bound, not only the small
start-ball estimate. Leave the one-cell construction to TB-74. For
the *first* accepted trial, rather than the theoretical good index,
bound samples by reversing the TB-69 tracking inequality on a bounded
ordinary arc. The pin's `spatial_series` still supplies neither these
tubes nor machine execution.

**Refinement.** TB-74 is already deriving the enlarged-zone estimate
and local polynomial data. Its real cell premise bounds a solution of
the *lifted* IVP on `[0,1]`, not a Newtonian arc. Use Mathlib's
[`ODE_solution_unique_of_mem_Icc_right`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/ExistUnique.lean)
on the compact union of two images (the polynomial field is locally
Lipschitz by `ContDiff.locallyLipschitz`). Compare the signed `trace_deriv`
of the arc supplied by TB-69 cell by cell, stopping with a possibly
partial cell. This avoids assuming a second physical solution or a
global graph bound. The induction is in the proof, not the program.
At `n = depth + B/5`, absorb the fixed quadratic chart budget evaluated
at `n+4t⁴` into `t⁹` for large `B`; allow fixed exponential-in-`n`
scalar margins by taking `t ≥ (inputSize+4)²`.

**Interface check.** [TB-74 `e0c1343`](https://github.com/stefan-ernst/three-body/blob/e0c134377e790cb95ae56145c82e3a9d3471827f/ThreeBody/CellVariation.lean)
now gives both `Analytic` and `Variation` on the same data. Fix `R`
before applying `Cell.depth`. Its `J = R·2^(6n+4m+8)` fits `2^t`
once `R ≤ 2^n` and `(n+1)² ≤ t`. `Motion.at_mesh` has exactly the
unit-cell normalization used above. Use `Chart.mesh_le` with equality
in the horizon exponent. Neither result supplies `Form.Local` or
constructs the complex tubes for the planetary family.

**Real-flow reduction before implementation.** `Chart.Tubes.agrees`
identifies a complex map with a real function only; it contains no ODE.
Request one actual solution through the horizon from each real start
in the chart tube, in cell time for each of the two signs. Use
`Tubes.flow_lip` to keep the restarted point inside the same domain
of realization and the compact-image uniqueness argument above to
derive composition. `Cell.Safe.small` and `CellLie.eval_box` bound the
step-scaled speed by `1/20` up to first exit from `R`. Apply Mathlib's
convex derivative estimate and the closed-interval induction used in
[`BlockArc.continuation`](ThreeBody/BlockArc.lean) to get the missing
cell bound from `2^box + 1 ≤ R`. This should leave a physical premise
independent of precision, setup and requested date, and a separate
coefficient-norm lemma (TB-75).

**Version 2 result.** [`of_real_tubes`](ThreeBody/PredictionPhysical.lean)
and the optional `of_planetary_flows` now check this reduction. The
physical family need only realize each sign on balls of radius
`2^(-(n+1)²)` in addition to `Chart.Tubes`. `RealFlow.motion` supplies
the real cell and composition hypotheses. `Cell.learner` handles (P),
the local polynomials and variations but not the `JetLaw` estimates.
The grid proof uses `r=9`, search exponent `2` and height `3B+5h+4`
for fixed `h`; `paid_search` uses TB-70's first accepted binary output.
The required `Engine.Trial` witness, physical tubes, `JetLaw` and
TB-71 data are still missing. See [the proof map](research/R16-integration.md).

**Version 3 plan before implementation.** Can bounded *discrete*
iterates of the undamped divided-Lie series replace both long-flow
analyticity and real IVP existence in `RealTubes`? [Pouly–Graça,
Thms. 5 and 7](https://arxiv.org/pdf/1409.0451) give a local time
tail for an existing solution and complexity of computing a truncation.
[TaylorIntegration.jl `jetcoeffs!`](https://github.com/PerezHz/TaylorIntegration.jl/blob/9f64c6a057096f74dff2df40d5aa94deeb6d3fc9/src/integrator/jetcoeffs.jl)
feeds lower time orders back into the RHS. The pinned foundation
[`SpaceLocalCartesian`](foundation/three-body-lean/ThreeBody/SpaceLocalCartesian.lean)
reads a validated segmented path. None gives the same holomorphic
ambient map on all starts from a bounded-iterate hypothesis.

Use [TB-74's weighted estimates](ThreeBody/CellBound.lean) on the
complex box with one unit of extra room. Mathlib `fc4f59e5`
[`LocallyUniformLimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/LocallyUniformLimit.lean)
handles a scalar complex source. In 21 variables sum the actual
multilinear coefficients instead: spend `1/(j+1)` per differentiation,
use `Chart.derivative_bound` and `x^j/j! ≤ exp x`, then commute the
two absolutely convergent sums via `Chart.radial_coeff`. Compose at
each bounded iterate. On real starts use Mathlib
[`IsPicardLindelof`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/ExistUnique.lean)
on a slightly longer interval, `unit_bound`, `Small.tail` and uniqueness
of limits to identify the same endpoint, then paste the cells at their
common derivatives. This is a mathematical witness only. The open
dynamics are still to bound the complex iterates, find retractions
and show tracking on physical starts; linear growth of the damped
lift in R16c cannot be assumed for the undamped off-graph field.

**Tracking refinement before implementation.** [R16c §§2–3](research/R16c.md)
uses linear growth of the damped transport. Instead use a first
variation estimate only in the physical launch direction and a
second-order [scalar Cauchy tail](ThreeBody/PlanetaryBlocks.lean)
for the actual undamped iterates. The ratio of displacement to the
complex radius is `O(H³/2ᴮ)`. Its square is `O(H/2ᴮ)` precisely
because `H⁵ ≤ 2ᴮ`; this pays for the whole nonlinear remainder.
Increase the chart exponent only *after* using the original disk.
Obtain chart displacement and Lipschitz constants from the zeroth
iterate on twice the patch and `Chart.derivative_bound`. No extension
of the physical linear estimate to arbitrary reciprocal perturbations
is justified.

For the tangent approximation, reinsert the three reciprocal distances
from `BlockArc.pos` and keep `BlockArc.vel` before scaling. This map
fixes both graph endpoints. Away from zero gaps it is `C²`; Mathlib's
`ContDiffAt.exists_lipschitzOnWith` for its derivative and
`Convex.norm_image_sub_le_of_norm_fderiv_le'` on the closed chord
ball give the required quadratic defect. Thus the planetary estimate
can be stated at a single reference, without mesh or launch parameters.

**Jet integration before implementation.** [TB-75's `Cell.local_jets`](https://github.com/stefan-ernst/three-body/blob/39a143559e4d3b46484502216000b3d4ad771848/ThreeBody/JetUniform.lean#L94)
works for arbitrary `J,g` and every order, including the `Cell.setup`
with `u=t⁴` in `JetLaw`. Use `R=2ᵏ+1`, `J=Cell.loss m n R`, `g=t²`
and the exact bound `H=2^(a*(n+1))`. Its exponent is fixed before
setup, query and sign. This discharges the v2 law without a new
analytic estimate; `Motion` and `Tubes` are still needed.

**Version 3 result.** [`PhaseBounds.stable`](ThreeBody/PredictionOrbit.lean)
uses the actual TB-71 motion for the reference samples. Bounded
iterates on complex patches and linear growth on the graph tangent
now imply [tracking and real solutions](ThreeBody/PredictionStable.lean)
at `H=2^⌊B/5⌋`. The local time estimates of Pouly–Graça and the
series recursion alone would not give those long-time bounds.
`jetLaw` is proved for every rational scale. The [optional theorem](kam/Prediction.lean)
`of_planetary_bounds` still needs the planetary data, the patch maps
and two stability estimates, and an implementation of the binary trial.
The discrete iteration in this implication is a proof witness, with
no claim of polynomial cost for stepping. [Proof map](research/R16-integration.md).

**Version 4 question before implementation.** Can TB-71's `Physical`
itself supply the maps fixing the full local real image in `Patches`,
leaving stability only in complex phase coordinates? [Shutrick,
*Complex extensions*, Prop. 2](https://www.numdam.org/item/SE_1958-1960__2__A2_0.pdf)
extends real analytic maps by substituting complex coordinates in
local power series. We need only local extensions, but also agreement
across the period seams, a common radius and quantifiers for all
sufficiently large horizons. [TaylorSeries.jl `inverse_map`](https://github.com/JuliaDiff/TaylorSeries.jl/blob/b797e7530348179b6e8077cb0fb5c8f84949f3e5/src/functions/other.jl)
operates at finite order. The pinned foundation `dcfa48c`
[`SpaceAnalyticComplex`](foundation/three-body-lean/ThreeBody/SpaceAnalyticComplex.lean)
extends the field's multilinear forms by ordered basis expansion,
not an infinite series of arbitrary local inverses.

Use that expansion at order `j` with norm loss at most `dim^j`,
rescale inside the convergence radius and apply v3 `analytic_series`.
Use Mathlib `fc4f59e5` `LinearMap.exists_leftInverse_of_injective`,
`HasStrictFDerivAt.toOpenPartialHomeomorph` and
[`OpenPartialHomeomorph.hasFPowerSeriesAt_symm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Inverse.lean#L656)
on a square real projection of the immersion. Complexify the resulting
local phase readout and compose with the local extension of the lifted
torus. Exclude nonlocal sheets by compactness of a fundamental cube
and the exact fiber condition; combine radii and eventual thresholds
by compact induction. These are existence proofs, not instructions
to compute charts. Neither analytic extension nor compactness bounds
the growing time iterates. Separately apply [TB-70 `Trial.link`](ThreeBody/BlockTrial.lean)
to the new `Constructor` and `Verifier` contracts: they cover rejected
trials as well as accepted ones and give exactly `Algorithm`'s existential
data, without yet supplying those two prefix programs.
Use its specialization [`Trial.assemble`](ThreeBody/BlockPack.lean#L97)
to count the existing scalar and header assembly and expose only
`Columns`, `Readout` and `Verifier`.

**Reference refinement before implementation.** [R16c §2](research/R16c.md)
uses a bounded holomorphic phase strip. To obtain the bound at the
exact reference phases (no ambient perturbation yet), take a common
radius for local extensions on the real cube and translate it by
periods. Prove agreement on a complex ball from agreement on its
real slice: use the scalar identity theorem on `Re z + t Im z`
near zero, then Mathlib `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`.
This is the local uniqueness behind the power-series extension in
Shutrick's Prop. 2. Apply it to each signed series step using TB-71's
real translation law and `sample_orbit`. The induction should give a
strict margin independent of the number of steps. Unlike a finite
Taylor inverse or an analytic field extension, this gives bounded
iterates at complex phases. It leaves the off-torus displacement up
to first exit and real graph derivative to estimate.

**Version 4 result.** [The patch proof](ThreeBody/PredictionRetract.lean)
uses only the local part of complex extension, with period fibers and
compactness in place of a global extension theorem. [The strip](ThreeBody/PredictionStrip.lean)
and [exact translation](ThreeBody/PredictionTranslate.lean) give the
`3·2ᵏ/4` cap at complex reference phases for **every** iterate of a
safe signed cell. The gap to the full box absorbs a unit displacement
for `k ≥ 2`. [LocalDynamics](ThreeBody/PredictionOffset.lean) still
requires the first-exit estimate and physical first variation. No
linear estimate for independent reciprocal offsets was used. The
[optional bridge](kam/Prediction.lean) needs those estimates, TB-71
data and the three TB-70 subroutines. [Proof map](research/R16-integration.md).

**TB-73 v5 plan before implementation.** Can one prove both long
estimates from one-cell derivatives, without assuming a bound for
an entire orbit? [Figueras–Haro Prop. 2.9, (2.10–11)](https://arxiv.org/pdf/2304.10205)
reduces the linearization at an invariant ergodic torus in a symplectic
frame to a shear. It uses a Lagrangian completion; it does not control
independent reciprocal errors. [R16a §1](research/R16a.md) splits off
the transverse rotation pair. [Recenter.offset_rate](ThreeBody/Recenter.lean)
gives a constant on complex lifted arcs, but not yet a one-cell derivative
identity. [TaylorIntegration.jl](https://github.com/PerezHz/TaylorIntegration.jl/blob/9f64c6a057096f74dff2df40d5aa94deeb6d3fc9/src/integrator/jetcoeffs.jl)
computes finite jets along steps and the foundation `dcfa48c`
`SpaceLocalCartesian` reads a validated trajectory. Neither supplies
a time-independent chart estimate. Use Mathlib `fc4f59e5`'s chain rule,
`Chart.derivative_bound` and the checked complex `quadratic_tail`.

Split a local chart into phase (five angles and three translations),
middle (five duals, two transverse variables and center velocity),
and three reciprocal offsets. In moving coordinates the step fixes
`(a,0,0)`, its derivative preserves the last row and preserves the
middle row on zero-offset vectors. Taylor-expand **only in the last
two blocks**, at the current `a`. For `N` cells, allow sizes proportional
to `N⁻¹,N⁻²,N⁻³`. The quadratic error is `O(N⁻⁴)`, summable even
in the last row if the prefactor is small. This would avoid needing
nonlinear conservation of the offsets. For graph derivatives the last
component starts at zero, hence only a linear shear accumulates.
Prove the discrete bounds and chain rule first, then identify the
one-step conditions still requiring a physical proof.

**Real-slice refinement.** Use the v4 line identity argument in eight
variables with arbitrary complete output. Mathlib
`AnalyticOnNhd.fderiv` and continuous linear evaluation allow the
same proof for derivative rows. Form the step by composing a local
parametrization, the actual cell and the next inverse. Use Cauchy
bounds on nested balls to move its origin by a complex phase. It
should then suffice to check the shear only on the real slice of
the fixed layer. Unlike the linear reduction of Prop. 2.9 this
requires a uniform two-sided analytic coordinate neighborhood;
the first-order identities alone do not supply its radius.

**Reciprocal row before implementation.** [R16d](research/R16d.md)
and `Recenter.offset_constant` use `w⁻²−q` when `w` never vanishes.
To establish that fact directly for `Cell.Arc`, freeze the initial
offset `b` and propagate `w²(q+b)−1` instead. Its derivative is
`−2w²(q′/2)` times itself. Mathlib `Analysis/ODE/Gronwall.lean`
(`eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right`) applies
on one compact real cell with no specified cofactor bound. This
avoids any assumption of complex IVP existence or clearance of the
perturbed reciprocal throughout the cell. Then use the real-slice
identity at the cell start. A truncated time jet, or the validated
physical trajectories in `SpaceLocalCartesian`, would not give this
identity for independently varied starts.

**Version 5 result.** The [signed-cell defect](ThreeBody/PredictionBias.lean)
and [complex germ](ThreeBody/PredictionInvariant.lean) conserve the
three offsets with only initial nonvanishing and the cell box condition.
The [weighted induction](ThreeBody/PredictionWeights.lean) even permits
quadratic error in the last row. [Geometry.frames](ThreeBody/PredictionGround.lean)
and [CellFrames.dynamics](ThreeBody/PredictionFrames.lean) reduce both
long-time estimates to uniform local coordinates with a real-layer
derivative identity for the middle ten components. Prop. 2.9 is not
itself a proof of this chart for the undamped Newtonian lift. See
[the proof map](research/R16-integration.md#version-5-a-one-cell-test-for-both-long-estimates).

**TB-73 v6 before implementation: the actual cell derivative.**
[Chenciner–Féjoz §1.1 (VE)](https://arxiv.org/pdf/0807.0427)
gives the spatial linearized force before the planar specialization.
[`LaunchVariation.wronskian`](ThreeBody/LaunchVariation.lean) already
proves preservation of the mass pairing for solutions of those
equations. It still requires proving that the derivative of the
signed series on the physical graph is such a solution. TB-75
[`JetSeam.U_sum`](ThreeBody/JetSeam.lean) works at a mesh endpoint;
the foundation `dcfa48c` `SpaceNewtonTransportEdge` bounds individual
terms, and TaylorIntegration.jl `9f64c6a` recurses to finite order.
To get the entire cell, insert a complex time variable in the series.
On a unit ball around real cell times the order bound becomes
`R/2^j`. Apply `analytic_series`, identify the real restriction at
each partial time by the TB-74 telescoping remainder, then use
Mathlib `fc4f59e5` `ContDiffAt.isSymmSndFDerivAt` to commute the
launch and physical-time derivatives. The aim is an exact endpoint
pairing, without a numerical sensitivity computation.

**Middle rows before implementation.** [R16a §1](research/R16a.md)
uses two components of spin in addition to the phase pairings.
`Solves.angular_deriv` proves zero torque on physical solutions;
foundation `dcfa48c` `SpaceTorque.Valid.angular_eq` identifies the
lifted rotation generators in its own horizontal coordinates. Neither
is an identity for our signed step with independent reciprocal inputs.
Use the polynomial cancellation directly on `Cell.Arc` (the same
reciprocal appears in both forces), then differentiate the resulting
endpoint identity. For a variation at a translated torus point, record
its mass pairings with all eight sliding directions and its spin
differential. The first rows are carried by `step_symplectic` and
translation, the others by zero torque. Require the chart middle
coordinates on graph tangents to be a fixed readout of these data.
Use the two-sided chart and the offset rows to pass from real graph
tangents to all complex vectors with no offset. This is a static
choice of coordinates, independent of the dyadic cell, and avoids a
numerical frame transport or a commutation hypothesis on rotations.

**Version 6 result and upstream comparison.** The [physical cell](ThreeBody/PredictionGraphFlow.lean)
stays on the positive graph. [Mixed differentiation](ThreeBody/PredictionMixed.lean)
gives the spatial (VE) with the signed time factor; undoing that factor
on the open cell gives [the actual endpoint pairing](ThreeBody/PredictionWronskian.lean)
by continuity. [Zero torque](ThreeBody/PredictionTorque.lean) also holds
off the graph. Together they prove [the middle row](ThreeBody/PredictionStamp.lean)
for any calibrated chart reading out those static rows. Constructing
such a chart still requires proving rank, isotropy and analytic
coordinate existence. This comparison does not supply those steps.

For integration use [TB-71 `dd942a8`](https://github.com/stefan-ernst/three-body/blob/dd942a85af3aa6295bd32f3eb2b74d20b76d4faa/kam/SpatialKAM/Assembly.lean)
`RPS.Normalization.secular` and `.chart` in place of independently
supplied data. They use the same `ψ` and perturbation; the secular
jet and torsion are still inputs. [TB-70 `f9fd675`](ThreeBody/BlockReadout.lean)
now supplies `Trial.roundedReadout` and `Trial.verifier` from the
expanded `Tests` predicate. Apply these actual programs in the bridge;
`Columns` and `Tests` remain, with costs on all inputs.

**TB-73 v7 before implementation: constructing the coordinates.**
[R16d, canonical coordinates](research/R16d.md#canonical-coordinates-along-the-whole-section-torus)
uses dual columns, with a symplectic correction for normal form.
The weaker R16c bound only needs specified *rows*. LeanPool
`44167a34` `IsCylinderTorus` includes isotropy in active coordinates;
TB-71 `dd942a8` `admissible.symplectic` identifies the form of `raw`,
but `Physical` does not include either a local normal frame or
isotropy. `SpaceFlyoutCoulombImpactPhysicalChart.analytic_chart`
(foundation `dcfa48c`) concerns a scalar time observation, not
invertibility in launch. Mathlib `fc4f59e5` `HasStrictFDerivAt`
and `OpenPartialHomeomorph.hasFPowerSeriesAt_symm` give a two-sided
analytic germ once the square derivative is invertible; the
`phase_readout` proof uses these only for the immersed phases.

Plan: for the eight-dimensional sheet `G`, take a local analytic left
inverse `q`. For ten analytic linear rows `B(a)` annihilating `DG(a)`
use `B(q(x))(x−G(q(x)))` as the middle coordinate. Its derivative on
the sheet is exactly `B`, because the displacement vanishes and
the subtraction contributes only sheet tangents. Adjoin the three
actual biases. Injectivity of `DG` and equality of its range with
the common kernel of the thirteen rows then suffice for a complex
local inverse. Recenter over the compact real phase cube, preserving
the same rows. This separates finite-dimensional row rank and
isotropy from analytic radii, with no need for a global choice of
dual columns or a time-dependent numerical chart.

**Row rank before implementation.** Use the physical form on all
21 coordinates (three reciprocal directions in its radical), rather
than posit a symplectic form on the polynomial lift. In the notation
of [R16d](research/R16d.md#keeping-the-axial-rotation), pair the eight
sheet columns and the two rotation columns with that form. If the sheet
is isotropic and the transverse moments are stationary on it, evaluation
on the rotations isolates their two coefficients by positive axial spin.
The remaining eight functionals are independent if projection onto
physical entries is injective on sheet tangents. Mathlib
`Subspace.finrank_add_finrank_dualCoannihilator_eq` then leaves exactly
eleven directions: sheet and reciprocal directions. `bias_vertical`
removes the latter. Compare `Recenter.project_pairings`,
`LaunchRows.capacity` and TB-71 `regular.spins`: none computes this
kernel in the ambient graph coordinates.

**TB-73, intrinsic isotropy before implementation.** Prefer the actual
`Physical` output to strengthening TB-71. As in
[Figueras–Haro Prop. 2.9](https://arxiv.org/pdf/2304.10205), use
invariance and exactness. LeanPool `Frozen/Defs/IsDiophantine` gives
nonzero integer frequencies; neither a Fourier decay estimate nor an
effective density time is needed. `Solves.conserved` gives constancy of
angular momentum along the line. `step_symplectic` gives invariance of
each pulled-back pairing for every sufficiently small dyadic step.
Mathlib `UnitAddTorus.hasSum_mFourier_series_apply_of_summable` applies
to continuous functions once we kill all nonconstant coefficients:
for each nonzero mode choose one sufficiently small dyadic translation
whose character is not one, then use Haar invariance. Subtract the
linear primitive of the resulting constant form from the pulled-back
primitive. Mathlib `Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric`
applies on the entire real cover. Commuting two integer differences of
its potential forces every skew entry to vanish. This is a proof about
the physical immersion, not the planar or reduced chart; the pinned
foundation's `SpaceNewtonMultiply` uses Kronecker substitution for
arithmetic, not torus density or invariant forms.

**Version 7 result.** [Nonresonant.constant](ThreeBody/PredictionModes.lean)
and [isotropic_of_constant](ThreeBody/PredictionExact.lean) prove both
steps with only qualitative nonresonance. [Translations](ThreeBody/PredictionCenter.lean)
add three independent directions because both centered sums and their
derivatives vanish. [Turns.static](ThreeBody/PredictionIntrinsic.lean)
now constructs the atlas. In particular `Physical` suffices without a
new hypothesis on TB-71 or a prescribed symplectic frame. No higher
order normal form for R16d is inferred.

**Integration comparison.** [TB-71 v4](https://github.com/stefan-ernst/three-body/blob/a7f724994a24867128aaa0a77af48834bd93ec8e/research/R16-kam.md)
proves the quadratic jet and bounds quartic divisors. `Normalization`
still needs a canonical change and the required even jet and torsion.
[TB-70 v9](ThreeBody/BlockNetworks.lean) proves `Trial.checked_program`
using the six network tests even on unsuccessful attempts. Apply this
verifier directly with `Trial.roundedReadout`: only `Trial.Columns`
remains on the machine side, with a cost bound on every input.

**TB-73 before implementing the binary dictionary.** The algorithm is
fixed by [TB-70 §2](research/R16-learn.md#2-recursive-learner-and-replay).
[`Table.exact_solve`](ThreeBody/BlockBasis.lean) and `pivot_eq` are
algebraic. `Table.solve_bits`, `dual_bits` and `pivot_bits` bound
intermediate heights on the clipped grid, not TM2 time. Mathlib's
`Matrix.det_updateRow_sum` justifies the determinant argument but
expanding determinants is not a polynomial-time implementation.
Foundation `dcfa48c` `SpaceRarityDrive.pivot` is an orbit estimate.
Use TB-70 `Dense.apply_fast` after `transpose_fast` on the stored
dual, then `Fast.filterWith` in `List.finRange` order and first
element to select the **same** strict pivot, returning zero on a hit
and successor on a miss. Use `Fast.generate` and `Fraction.divide`
to implement each row of the new dual. Require uniform programs on
all list inputs, including ragged ones; specialize to the exact
`Table` and rows using `List.ofFn`. This pays for each operation
separately. A recursive trace program still needs the global height
and call-count arguments.

**Features before implementation.** Mathlib `finFunctionFinEquiv`
uses little-endian base `d+1` digits; TB-70 `BlockPromise.index`
permutes the coordinates first. `BlockSolveBits.feature_grid` bounds
heights but does not extract exponents. Unlike binary division in
`BlockDivide`, row indices run only through the explicit
`(d+1)^21` entries. Use `Nat.div_mod_unique` to justify a unary loop
on these indices, then `Fraction.power` and a fixed product over
`Coord`. The pinned foundation's Newton multiplication has no such
dictionary input. Clip both the start and row as in `Plan.row`;
no promise is required to run the machine.

## TB-70 · Uniform success and the binary scheduler

**Undamped case, before specializing the learner.** [Teschl,
Lemma 3.11 and (3.91)](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf)
gives the Wronskian from the trace. [PaperLib](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/ODE/Wronskian.lean)
proves the two-sided propagator identities for a continuous generator;
[SciMLSensitivity](https://github.com/SciML/SciMLSensitivity.jl/blob/cf0e18bc1728e34ed60f61fc67774ea9cbeb25f0/src/forward_sensitivity.jl)
appends sensitivity equations to the IVP. Neither supplies compressed
coefficients. For the undamped lift the trace is `3 Σ w′/w`, so the
inverse determinant on the reciprocal graph is a fixed-degree polynomial
in launch reciprocals and the current state. Try learning state Taylor
columns directly (not high powers of a finished product), then running
the same learner at 21 small launch perturbations. True second variation
controls differencing, and Mathlib `Matrix.mul_adjugate` should give
paired products from single-address columns. Need a quantitative
coefficient proof before invoking the finite checker. Damping would
change the trace. See TB-70 comment 6519.

**Partial result.** [R16-learn](research/R16-learn.md) records the
adaptive induction, actual signed Taylor learner, immutable references,
MSB-first compilation, tangent estimate and polynomial source inverse.
The real flow appears only in the proofs. Unlike the comparison with
oracle exchange, the bound counts both recursive children and hits;
it does not count binary machine transitions. The [TB-68 interface](research/R16-P.md)
now agrees with `BlockLearn.Promise` on the same launch tubes.

**Coefficient comparison, before quantitative verification.** The
finite check expands three groups of exponents (target, source and
error), aggregating equal keys. Use [TB-68's coefficient mass](ThreeBody/ChartMass.lean)
after embedding these powers injectively in Mathlib `MvPolynomial`.
`mass_mul` bounds convolutions and `coeff_le_mass` controls even an
entry with many cancellations; the [formal partial derivative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/PDeriv.lean)
obeys Leibniz. A real-interval value estimate alone does not control
coefficients at polynomial loss. Count *all* terms before collecting
and pay for the three-address mask as in [R16-check](research/R16-check.md).
This does not give a bound on rational heights or machine time.

**Fixed-budget result.** [Form.success](ThreeBody/BlockSuccess.lean)
now proves TB-69 acceptance via exactly those coefficient losses.
The [local hypotheses](ThreeBody/BlockReference.lean) are on true
truncations, including the source inverse and its variational tail.
The learned state and tangent are repaired before taking cofactors.
There is no division by a learned determinant. [Size.verifier](ThreeBody/BlockCheckWidth.lean)
counts all keys and masked square dimensions, including matching tests.
The uniform budget theorem and binary execution bounds remain separate.

**Before scheduling.** [Mathlib's pairing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Pairing.lean)
uses integer square root and proves `unpair_pair`, coordinate bounds
and `pair_lt_max_add_one_sq`. The nine integer parameters admit a
balanced index below `(max+1)^16`. Use `partial_fixpoint` to stop at
the first passing candidate. Unlike fixed-share dovetailing in R16 §5,
sequential search needs cost bounds also on failed branches. Clip
inputs before Taylor and monomial arithmetic to avoid iterating the
polynomial recurrence outside the box. The successful branch is
unchanged by `Data.Bounds.box`. See TB-70 comment 6537.

**Arithmetic plan.** [Mathlib rational lemmas](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Rat/Lemmas.lean)
give divisibility for reduced numerators and denominators, including
`add_den_dvd_lcm` and `mul_den_dvd`. [Nat.size_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Size.lean)
turns magnitude into binary length. For the dictionary, clear a
common dyadic grid before applying Cramer. For contraction, clear
the entries of a layer together: multiplying a worst-case denominator
bound once per summand and then iterating would give a spurious
exponential height. These results describe numbers, not the cost of
normalization. See TB-70 comment 6538.

**Result.** [R16-learn §7](research/R16-learn.md#7-operand-heights-on-every-attempt)
now gives explicit heights. The grid for the fold can even cover
all layers at once. The extra dyadic bit for the launch perturbation
is necessary on the `u=0` branch. Neither the height lemmas nor the
attempt count supplies a finite machine simulation.

**Uniform budgets, before implementation.** [R16 §§1,3–5](research/R16.md)
and [ChartBudget](ThreeBody/ChartBudget.lean) use a quadratic lower
threshold on `s` and compare dyadic scales. Neither pays the actual
`Size` and `Form` losses. For polynomial input scale `t` bounding
mesh bits, depth, precision and logs of the analytic majorants, use
`g=t²`, `k=4g`, `u=t⁴`. A fixed polynomial in `2^O(t)` is still
bounded by `2^g` for all sufficiently large `t`. Use this for both
integer widths and analytic perturbation factors, uniformly over
the data. See TB-70 comment 6540.

**Result.** [Uniform.search](ThreeBody/BlockUniform.lean) gives a
polynomial attempt bound and the signed-date correctness conclusion
for a uniform promise. [Uniform.scheduled](ThreeBody/BlockUniform.lean)
needs only one sufficiently large finite horizon. The numerical
inequalities follow from the growth hypotheses; no checker outcome
is assumed. See [the exact quantifiers](research/R16-learn.md#8-polynomially-many-trials).
The gap to the binary machine models above is now the cost of
executing the trials, not finding a polynomially bounded good index.

**Binary boundary, before implementation.** [Mathlib Encoding](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Encoding.lean)
gives left inverses, but `encodingProd` changes the alphabet. Use
length-prefixed `Nat.bits` (`size_eq_bits_len`, `bits_append_bit`),
a separate sign, unary precision and explicit finite tables. Encode
the full `Candidate`, including all row, step and column entries.
[PTime](https://github.com/jfearnley/PTime/blob/17678e5384544a6d274309a77775f9b37f8bca88/README.md)
matches Lean 4.36 but notes limited dependent-type support and its
compiler targets total maps. Use [Mathlib's stack model](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/TuringMachine/StackTuringMachine.lean)
with **all** alphabets `Bool` and `EvalsToInTime` on valid promised
encodings. See TB-70 comment 6542.

**Result.** [Binary.run](ThreeBody/BlockWire.lean) has a binary
query and full candidate encoding. The finite stack scheduler
[Engine.compose](ThreeBody/BlockMachine.lean) reduces the time bound
to a trial subroutine, with one push and jump per failure. Realizing
that subroutine in TM2 is an open requirement, not an assumption
of the uniform success or serialization theorems.

**Single trial, before implementation.** In the pinned
[TM2.stepAux](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/TuringMachine/StackTuringMachine.lean#L159-L172)
a pop returns `Option Bool` and consumes the head even when the bit
is false. `goto` ends a step. `Reaches` alone loses the time bound;
use `EvalsToInTime.trans` on arbitrary continuations, with finite sums
of labels for sequencing and a back edge for iteration. Prove the
wire operations on arbitrary stack suffixes so a nested call cannot
destroy saved values. For the unary trial counter, the pinned
[Nat.pair](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Pairing.lean#L35-L72)
and `unpair_pair` permit a sequential walk through square shells,
avoiding an unpriced square root. This argument only applies to a
unary index. The binary arithmetic of the learner still needs its
own bounds. The foundation pin has no TM2 execution proof.

**Result.** [The six-stack program](research/R16-learn.md#10-running-the-trial-on-six-bit-stacks)
uses `EvalsToInTime` directly, with finite labels, three local states
and six binary alphabets. It charges prefix movement, iteration, the
actual `Search.decode`, scalar serialization and scheduler returns.
The square-shell proof uses the unary input length as planned. The
remaining [Trial.assemble](ThreeBody/BlockPack.lean) premises are
execution proofs for the columns, readout and verifier. In particular
neither the linear scan of a rational nor the positive dyadic shift
proves general normalized rational arithmetic. See TB-70 comment 6567.

**Binary recursion, before implementation.** In the pinned
[Bits](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Bits.lean#L219-L253)
`bits_append_bit` requires that a zero high part cannot receive
a leading false bit. `div2_bits_eq_tail` and
[Size.size_bit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Size.lean#L40-L41)
give the reverse operation and depth. They give no machine cost.
[PTime's Euclidean example](https://github.com/jfearnley/PTime/blob/17678e5384544a6d274309a77775f9b37f8bca88/PTimeTests/Frontend/Downstream/Followup/EuclideanGcd.lean)
uses recursion on the second natural and its own compiled encoding.
The foundation pin has no corresponding `EvalsToInTime` result.
Use two counted loops on the existing six stacks: descend through
shrinking arguments, leaving each old word as a suffix; reconstruct
from the base value in reverse order. Charge the full size of the
argument and returned value at every level. Only iteration counts
may be unary. This is intended for digit arithmetic, including the
quotient and remainder needed by reduced rational operations.

**Result.** [Fast.recur](ThreeBody/BlockRecur.lean) proves both
loops using actual TM2 steps. The [GCD](ThreeBody/BlockDivide.lean)
executes two guarded reductions per bit of the first operand.
[Fraction.normalize](ThreeBody/BlockReduce.lean) returns canonical
`Wire.rat` words. [R16-learn §11](research/R16-learn.md#11-binary-arithmetic-and-the-scalar-tests)
covers the launch stencil and scalar tests, including negative dates
and failed trials. The source comparison above remains relevant:
fixed products and `Fast` arithmetic alone do not justify contractions
over input-dependent dimensions. See TB-70 comment 6582.

**Variable dimensions, before implementation.** The pinned
[List.ofFn](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/List/OfFn.lean)
relates finite tables to lists, including empty tables. The
[PTime codec](https://github.com/jfearnley/PTime/blob/17678e5384544a6d274309a77775f9b37f8bca88/PTime/Encoding/List.lean)
uses constructor tags and suffix cancellation. Its
[fold rule](https://github.com/jfearnley/PTime/blob/17678e5384544a6d274309a77775f9b37f8bca88/PTime/IL/Graph/ResourceFold.lean)
uses an accumulator reserve and a callback invariant. Neither gives a
TM2 transformation on our unary-length lists. The foundation pin
`dcfa48c` supplies no such machine proof. Use `Fast.recur` on successive
tails, storing the row results as lists. Establish a uniform bound for
every suffix of a matrix product by clearing denominators and bounding
the magnitude separately as in [Fold.suffix](ThreeBody/BlockFoldBits.lean).
Compare with the actual [Net.fold](ThreeBody/BlockTrain.lean), including
depth and width zero. A polynomial bound per matrix-vector operation
alone would not give a polynomial bound through arbitrary depth.

**Result.** [Dense.fold_fits](ThreeBody/BlockContract.lean) strengthens
the planned grid argument: multiply denominators once per layer and
use each layer's encoded length to bound the increase in both exponents.
The vector bound is quadratic in the suffix input length even on ragged
lists. [Reads](ThreeBody/BlockExpand.lean) expands the shared dimensions
using only encoded counts. [Trial.roundedReadout](ThreeBody/BlockReadout.lean)
now charges the full sampling path, including parsing. The contraction
result for given matrices does not supply the verifier's matrix-building
algorithm. See [§12](research/R16-learn.md#12-exact-sampling-from-compact-arrays)
and TB-70 comment 6599.

**Network tests, before implementation.** [TT-Toolbox dot](https://github.com/oseledets/TT-Toolbox/blob/a8a27cca54a7dc8090d1395575c2f74d3004ea38/%40tt_tensor/dot.m)
contracts two supplied trains, with optional QR; see also the Oseledets
comparison below. [Net.contract_eq and Net.read_times](ThreeBody/BlockTrain.lean)
identify the exact rational inner product. [Poly.test](ThreeBody/BlockPolynomial.lean)
needs the square of a *sum* of equal-power terms. Expand this bilinearly
over ordered term pairs, masking each factor. Keep all cross terms,
even on failed trials. Use the pinned [ofFn_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/List/OfFn.lean#L65-L77)
for the product index order and [dedup_cons'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/List/Dedup.lean#L45-L46)
for the distinct-key count. These identities and the foundation pin
provide no binary execution bound. Prove agreement with the existing
checker and cost the construction of the digit sums before `Dense.run`.

**Result.** [Models.test_eq](ThreeBody/BlockGram.lean) proves equality
including the exact cardinality factor, repeated keys and cancellation.
[Sites.passes](ThreeBody/BlockNetworks.lean) now charges all six sites
on the parsed query and candidate. This is exact rational contraction;
the optional QR of the numerical routine is unnecessary. The producer
of the arrays is still required. See comment 6615.

**Array assembly, before implementation.** [TT-Toolbox plus](https://github.com/oseledets/TT-Toolbox/blob/a8a27cca54a7dc8090d1395575c2f74d3004ea38/%40tt_tensor/plus.m)
uses rank addition with special boundary cases. Here `Flat.add`
packs the sum type at both boundaries, including depth zero. The pinned
`finSumFinEquiv` uses `castAdd` followed by `natAdd`; `List.ofFn_add`
and `List.ofFn_mul` give the orders for dense blocks. Use concatenation
and explicit zero padding for sums, and reuse the product program
from §13. [LineOK.collect](ThreeBody/BlockArrayBits.lean) bounds actual
heights, not the full execution. Establish an additive bound on the
dimensions and row lengths during the sum fold, then charge the fixed
cofactor expansion and removal of redundant headers. No machine theorem
for this format is supplied by the foundation pin.

**Result.** [Span.sums](ThreeBody/BlockSpan.lean) bounds the whole
fold, even for ragged lists. [Trial.from_traces](ThreeBody/BlockProduce.lean)
charges the finite differences, repairs, Jacobian, cofactor inverse,
outer products and compact serialization given the compiled columns.
See comment 6624.

**Trace execution, before implementation.** Rechecked the pinned
`TM2.stepAux` above. Unlike the shrinking arithmetic recursion,
`Plan.run` calls twice with the second input depending on the first
return. Use tagged stack frames, with the waiting book and left
result as suffixes. Bound the local input and return words by
`run_grid` and `trace_grid`, and charge the transitions to `calls`.
Keep dual rows, saved endpoints and stamps only; the remaining label
values and primal rows in the correctness proof are unnecessary for
control. Build the two finite entrance vectors and layer banks for each
output by recursion, adding lower layers at a fork. No implicit word
table is evaluated. For the rows, [finFunctionFinEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Fin.lean#L577-L609)
uses division by a positional power followed by remainder. The pinned
[`jetcoeffs!`](https://github.com/PerezHz/TaylorIntegration.jl/blob/9f64c6a057096f74dff2df40d5aa94deeb6d3fc9/src/integrator/jetcoeffs.jl)
also grows a Taylor prefix one order at a time. Its scalar arithmetic
does not establish binary cost. Use `Cell.table_grid` on every prefix,
`sum_antidiagonal_eq_sum_range_succ` for convolution and exact reduced
rational operations. None of these sources or the foundation pin
implements the adaptive computation on the specified input.

**Result.** [Routines.walk](ThreeBody/BlockTraversal.lean) matches
the two dependent recursive calls, charging each local prefix including
the parent and two returned graphs. [Trial.implementation and
Binary.launch_only](ThreeBody/BlockComplete.lean) give full binary
execution, including rejected trials. The conclusion uses Mathlib's
finite TM2 and the TB-69 encoding and checker. The comparison with
TaylorIntegration and TT-Toolbox concerns component algorithms; their
numerical accuracy and costs are not premises. The mathematical
promise on the motion is still required. See [§14](research/R16-learn.md#14-the-launch-only-machine).

## TB-69 · From a compressed residual to an ordinary arc

**Before implementation, 17 December 2026.** Can the undamped signed
test of [R16 §§1–2,5](research/R16.md) imply ordinary existence,
uniqueness and an 18-coordinate Euclidean bound even if the date is
outside the interval on which existence was initially known?
[Dolgov §3.4](https://arxiv.org/abs/1403.8085) uses residuals in
tensor-train sweeps. [CAPD `OdeSolver`](https://github.com/CAPDGroup/CAPD/blob/99f53fd7a6fb9087c9f83f7e1ce15c2fbcc138bb/capdDynSys/include/capd/dynsys/OdeSolver.hpp)
encloses one step. The pin's [SpatialFormula.spatial_series](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
gives a clock and conditional ordinary velocity readout. These do not
check an arbitrary pair of compressed arrays on the physical interval.
[BitBlocks.verify](ThreeBody/BitBlocks.lean) needs an existing error
path. [ClippedDomain](ThreeBody/ClippedDomain.lean) supplies a maximal
ordinary interval; its openness alone cannot include a finite endpoint.

**Decision.** Use [distance_deriv](ThreeBody/Dynamics.lean) to lift
each ordinary prefix exactly. The first-exit inequality bounds positions
and reciprocal lengths there. Choose a loose scaled separation band
and use [Auxiliary.Bounds.flow](ThreeBody/ClippedExistence.lean) and
strict improvement on prefixes to prove continuation. Then apply
[Arc.reverse and Arc.unique](ThreeBody/ClippedState.lean). Use the
TB-70 interface: true physical velocity, both time signs, rational
MSB-first products for state and paired kernel, repaired joins and
component budgets `1/(10·2^p)` each for tracking and rounding. The
finite check must derive the residual bounds by contractions, without
visiting the mesh. Its cost is a separate obligation.

For the finite format, the constructor can supply the **repaired**
columns and an arbitrary candidate linearization `A`. Check joins
exactly on neighboring sources, and bound the coefficients of
`σf(Y+rX)−Y′−rAX` for `‖X‖∞≤1`. The terms of degree at least two
in `X` give the polynomial remainder majorant directly. All terms,
including constant and linear errors, must pass. This also requires
checking `K′+KA` for that same `A`. See TB-70 comments 6481 and 6484.

**Result, 18 December 2026.** [R16-check](research/R16-check.md)
links the complete Lean implication [BlockCheck.sound](ThreeBody/BlockCheck.lean).
Acceptance is its sole premise. The [KAM-dev square-root checker](https://github.com/scottnarmstrong/KAM-dev/blob/b6af80d73f92877f6320683c2a85987b5d765b6b/KAM/Certificate/Model/SqrtWitness.lean)
uses an anchor and residual on a complex strip. Here, for a real
launch, two squared inequalities and a sign check enclose each
reciprocal. The new check validates supplied rational products by
square contractions and exact joins, independently of how they were
found. [BlockCheck.accepts](ThreeBody/BlockSlack.lean) gives sufficient
coefficient bounds, and [local_acceptance](ThreeBody/BlockStart.lean)
gives successful inputs of both signs for every ordinary rational
launch and precision. Neither proves the long-time construction or
bit cost. Those are TB-70.

## TB-73 · Spatial coefficients for TB-79

[Chierchia–Pinzari](https://www.mat.uniroma3.it/users/chierchia/REPRINTS/Invent11.pdf)
(7.17) divides balanced quartic monomials by nonzero frequency differences
and takes a Hamiltonian flow. (B.31–32) distinguishes two mixed terms and
the pure vertical term. (8.6–7) is an asymptotic determinant calculation,
not a checked identity for `RPS.quartic` in the unit chart. LeanPool
`44167a3` `PlanarTorsion/NormalForm/Taylor.real_lie_taylor` uses two
slow pairs and an actual flow. Its `Hamiltonian/Algebra` fixes the sign
`Ω(v,X)=dH(v)`. Foundation `dcfa48c` `SpaceNewtonRibbonMinimum` uses a
midpoint for residual estimates, not canonical normalization.

**Division of work.** TB-79 is implementing the exact midpoint
generating map ([Hairer, lecture 2](https://www.unige.ch/~hairer/poly_geoint/week2.pdf),
Thms 3–6). Here address the inputs from `Ray.coeff`. LeanPool's
`OrbitJet.orbit` gives a fourth-order jet of a unit planar position;
`Quartic.qe_fix_jet` and `Asymptotics.asymptotics` concern the horizontal
block only. `SecularForm.ParameterIntegral` and Mathlib
`ContDiffOn.parametric_integral` justify regularity on a compact cell.
The foundation does not supply a spatial potential jet.

**Plan before implementation.** Write `d,D` for planar and tilted
distances, `C` for `relativeCoeff`, `P` for the product of projections,
`W=C P`. With `aᵢ=Iᵢ−s²Jᵢ` and `K` the inclination action, split
`C=C₀+s²L` exactly, where
`L=Σ Jᵢ/(2Iᵢaᵢ)−K/(4a₀a₁)`. Rationalizing a second time gives
`quotient = C₀P/d³ + s²(LP/d³ − 2W²(D+2d)/(D d³(D+d)²))`.
Take the mean first, then two ray derivatives. This leaves the
eccentricity Hessian of a **planar** projected kernel, the known
first harmonic, and a circle integral with fifth-power denominator.
Evaluate the last by simultaneous rotation (fourth moments), then
compare the three new torsion entries in the hierarchical limit to
CP (8.6–7). No calculation on a planar launch substitutes for the
identity on all three slow pairs.

**Vertical result and mixed plan.** `Ray.spatial_correction` proves
the split on the full separated window. `fifth_average` gives exactly
the modes 0 and 2 with weights 1 and 1/2 in LeanPool's convention.
`Ray.vertical_limit` gives `−3/4` at actions `(r,1)` after dividing
by `r²`. After merging TB-79 we use `Gram.Limits.determinant` in
place of the parallel proof in `83c8de3`. It uses the pinned planar
`asymptotics` theorem; the two remaining limits are 3 and
9/4 at scales `r²` and `r³`. The determinant limit is conditional.

Before extracting mixed terms: Mathlib `ContDiffOn.parametric_integral`
gives smoothness up to `∞`, not analyticity. LeanPool
`SecularForm.Analytic.perturbation_analytic` handles the inverse
distance, without the two numerator projections. Its `exists_radius`,
`separationC_slit`, `planetC_inclusion` and `e_param_cslow` apply to
the same unit chart. For a fixed real pole use the holomorphic
product of projections times the cube of the inverse square root,
restrict back to real arguments and differentiate twice in the
eccentricity directions. This should give analytic coefficient
functions for the mixed Gram terms of CP Remark B.2. The separate
limit at the degenerate axis cannot follow from this positive-axis
neighborhood alone.
`Projected.analytic_hessian` checks this argument. For the Gram
identity use LeanPool `poincare_rotate`, `poincare_reflect`,
`cell_integral_add` and `cell_integral_neg`: they apply on the real
Poincaré domain and recover exactly the same pole after rotating
the projection. Rotate the pole onto the first axis. Reflection then
separates the Hessian into two real quadratic forms; polarizing in
the two horizontal body indices yields the six mixed Gram terms
without a general invariant theory lemma.

**Mixed limits, before implementation.** `2d8e5cc` verifies the full
seven-coefficient identity and analyticity, using that reflection and
rotation argument. For the last column we need only the sum of the
parallel and perpendicular Hessians (`Projected.last_eq`). CP (B.41)
expands both Cartesian projections, then (8.6) gives the expected
constants. Use their *trace* instead. LeanPool `44167a3` provides
`integral_keplerLong_comp`, `planeLength_poincare_fst`, `quad_integral`,
`integral_cell_two` and the projector bounds `as_pi`. Its `circleMean_jet`
controls a radial mean with a sixth-order bound, whereas we need only
two derivatives. Neither its planar torsion nor the fixed positive
radius in `Projected.analytic` controls the vanishing inner action.

Use unit orbits `x,y` with signed horizontal Poincaré coordinates
`u,v`, actions `(r,1)` and axis ratio `a=r²`. Remove the dipole
`(x·y)/|y|³` whose mean vanishes (in eccentric longitude integrate
the derivative of `sin F/(1−e cos F)` and its companion). Rationalize
`(x·y)(|a x−y|⁻³−|y|⁻³)/a` *before* differentiating. This extends
smoothly to `a=0` with value `3(x·y)²/|y|⁵`. Compact parameter integration
gives a continuous eccentricity Hessian. At zero ratio one circular
orbit reduces either diagonal to `3/2` times the mean of `|x|²` or
`|y|⁻³`. After Kepler substitution the means involve the Jacobian
to powers `3` and `−2`, both giving second derivative `3` at zero.
Thus the diagonal Hessians are `9/2`; no cross value is needed since
the projector off-diagonal is `O(a^(5/4))`. Restore the inner
`1/√r` coordinate scale and the explicit `firstMode` drift. The two
limits should be `9/4 + 3/4` and `9/4`. All uses of periodic Kepler
orbits here concern a coefficient of the general spatial normal form.

**Verified, 18 December 2026.** [SpatialTorsion](https://github.com/stefan-ernst/three-body/blob/108193a3634a5c1b22dbb42c3e10bf343f10eaf4/kam/SpatialKAM/SpatialTorsion.lean)
proves the two limits, the determinant limit `−27/16`, `Nonempty
QuarticStep` and the physical five-torus conclusion. The calculation
matches CP (8.6–7) after scaling; no asymptotic in the planetary mass
is substituted for the required fixed-unit identity. The zero-ratio
argument needs only a continuous Hessian. The analytic coefficients
at the chosen separated action use the actual complex chart.

[TB-70 `79fe84d`](https://github.com/stefan-ernst/three-body/blob/79fe84dc57c06a72a1be09b6d4363f655865a1b0/ThreeBody/BlockComplete.lean)
now constructs `Trial.traces` at the existing wire types. Composing
`Trial.from_traces` with the readout and verifier discharges the last
program obligation, including search failures. Thus
[`PredictionTarget.r16c`](https://github.com/stefan-ernst/three-body/blob/108193a3634a5c1b22dbb42c3e10bf343f10eaf4/kam/Prediction.lean#L183-L198)
is closed through `2^⌊B/5⌋`. This is an existence theorem for one
fixed mass triple, cube, fraction and polynomial. It does not give an
explicit fraction, practical polynomial or the longer R16d horizon.
The [audit](kam/KAMAudit.lean), adapted from TB-79 `2bd37a1`, rejects
LeanPool's unproved `Challenge` module and checks the transitive axioms
of 4,242 visible declarations from 274 modules, including `r16c`.
Only `propext`, `Classical.choice`, `Quot.sound` are needed.

## TB-79 · Realizing the spatial quartic generator

**Before implementation, 18 December 2026.** Does the homological
equation at the level of a scalar generator suffice for the actual
analytic canonical map required in [R16-kam](research/R16-kam.md)?

- [CP](https://www.mat.uniroma3.it/users/chierchia/REPRINTS/Invent11.pdf)
  (7.17) divides the balanced non-action monomials and takes a time-one
  flow. (B.31–32) separate the mixed and pure inclination terms;
  (8.6–7) predict nonzero spatial torsion for separated axes. They do
  not give a Lean identity for the unit-Kepler `Ray.coeff` at μ=0.
- [LeanPool](https://github.com/LeanPool/lean-pool/tree/44167a341e1a72c107bf50790045832b41a12247/LeanPool/FixedSunPlanetaryKAM/Planetary/PlanarTorsion)
  `homological`, `flow` and `NormalForm.lie` use `Phase 2`, four real
  polynomial variables, two-index divisors and a Lie remainder along
  the flow. The pinned foundation `dcfa48c` has a flyout homological
  recurrence for proposals, not this spatial secular construction.
- [Hairer, Lecture 2](https://www.unige.ch/~hairer/poly_geoint/week2.pdf),
  Thms 3 and 5: implicit midpoint is symplectic and preserves quadratic
  first integrals. Here we need an **exact change of coordinates**,
  not an approximation to the time-one flow. Use the equations
  `z = m − X(I,m)/2`, `z' = m + X(I,m)/2` with cubic slow field
  `X`, and add the action gradient of the generator at `(I,m)` to
  the two fast angles. Prove the differential identity by Hessian
  symmetry and deficit conservation by polarization. Mathlib
  `ContDiffAt.to_localInverse` at order ω applies at a single separated
  action and zero slow variables. Restrict both signs to local injectivity
  domains and shrink to a closed box and discs, keeping angles free.
  The third derivative on a ray must be `6 X(I,z)` by homogeneity.
  This avoids any integration or flow evaluation cost. It leaves
  construction of the scalar polynomial and the determinant test.

**Homological reduction before implementation.** CP Remark B.2 and
(B.33) use rotation, reflection and the inclination degrees. LeanPool's
`Characters/Defs.p11cNR4` requires *all* nonzero two-index divisors,
which would fail for three indices by Herman's relation. Its `Beta`
computes the rotated planar quartic as a Gram polynomial. For three
pairs write `A,B,C` for squared norms and `D,E,F` for dots `01,02,12`.
Test the spatial correction against the seven terms `AC,BC,CD,E²,F²,EF,C²`
in the rotated frame. Together with the six planar coefficients these
give six action terms and seven real parts of balanced monomials
`uᵢ conj(uⱼ) uₖ conj(uₗ)`, `u=p+iq`. Differentiate the corresponding
imaginary parts directly, divide only by the seven checked divisors
and read off the symmetric matrix. The coefficient identity for the
Newtonian integral and the determinant at one action must still be
proved; this algebra does not assume the symmetry argument suffices.

**Determinant plan.** LeanPool `PlanarTorsion.Asymptotics.asymptotics`
gives relative `O(α²)` for the three entries of `p11cBeta` at axes
`(α,1)` and the **planar** determinant `−117/16` after scaling. Match
the Gram matrix's upper block via `p11c_projector_eq_frame`. At unit
masses take actions `(√α,1)`. Divide the spatial matrix on both sides
by `diag(√α,α,√α)`. CP (8.6–7) suggest last-column limits `3,9/4,−3/4`.
Check by determinant continuity that these three limits suffice, with
the full scaled determinant `−27/16`. This would leave three limits
for the actual integral, without assuming any relative error rate.

**Version 6 result.** [Generator.realization](kam/SpatialKAM/Generator.lean)
constructs the actual canonical change, including the fast angles, on
a smaller closed tube. [Modes](kam/SpatialKAM/Modes.lean) solves the
seven balanced harmonics and [Gram](kam/SpatialKAM/Gram.lean) recovers
the horizontal coefficients and the symmetric matrix. Lean checks
the three horizontal limits, and [SpatialLimit](kam/SpatialKAM/SpatialLimit.lean)
proves the determinant implication with `α=t²`. The third column
limits and the analytic Gram expansion were the remaining hypotheses.

**Completion.** The [integrated proof](research/R16-integration.md#version-8-closing-the-proof)
discharges both hypotheses. [TB-79 version 9](https://github.com/stefan-ernst/three-body/blob/f1d33d259bcd14465f641adb8bdf53da771177b6/research/R16-kam.md)
also proves `Nonempty QuarticStep` and the physical family. It uses
LeanPool's compact complexification and holomorphic parameter integral
on a fixed-projector quotient. Retaining the two spin factors in
the regularized mean gives a jointly analytic Hessian at zero axis
ratio. TB-73 separates their derivatives and needs only a continuous
Hessian there. Both derive `3,9/4,−3/4` from the fixed unit-Kepler
integral. The optional build now enforces the transitive axiom audit;
the [challenge placeholder](https://github.com/LeanPool/lean-pool/blob/44167a341e1a72c107bf50790045832b41a12247/LeanPool/FixedSunPlanetaryKAM/Challenge.lean#L26)
is outside the imported proof. See [R16-kam](research/R16-kam.md#reproduce).

## TB-71 · From the cylinder theorem to spatial five-tori

**Before implementation, 18 December 2026.** Which part of the
planetary input to [R16d v2](research/R16d.md) follows from a checked
KAM theorem without assuming a torus?

- [Chierchia–Pinzari](https://www.mat.uniroma3.it/users/chierchia/REPRINTS/Invent11.pdf)
  (2.1), (4.3)–(4.7), (5.1)–(5.3) keep the same Hamiltonian on every
  leaf, with one passive pair. At two planets (7.28)–(7.30) give three
  oscillator actions and a sixth-order remainder; §8.1 and Prop. 8.1
  give full torsion for separated axes and **positive** small μ.
  Thms 11.1–2 give five frequencies; 11.3 after full reduction gives
  four. The Kepler masses, action boxes and chart in this presentation
  depend on μ. Pointwise nonvanishing alone is insufficient at μ=0.
- [LeanPool `44167a34`](https://github.com/LeanPool/lean-pool/blob/44167a341e1a72c107bf50790045832b41a12247/LeanPool/FixedSunPlanetaryKAM/Frozen/Planetary/Theorems/ProperlyDegenerateKAM.lean)
  delegates via `Provider` to `Planetary.PGAssembly.Main`. Its type
  needs fixed H₀, a fast inverse on a neighborhood, a boundary collar,
  three **discs** inside the secular ball, joint analyticity through
  zero, integrable fast average and little-o including zero, symmetric
  torsion uniformly bounded away from singularity. `IsCylinderTorus`
  uses period one over a 2π fast lattice, and differentiates in actual
  time. `IsCylinderKolmogorovSet` gives a measurable union with
  torus-dependent real Diophantine exponents and volume in one cell.
- [KAM-dev `b6af80d7`, planar assembly](https://github.com/scottnarmstrong/KAM-dev/blob/b6af80d73f92877f6320683c2a85987b5d765b6b/KAM/Planetary/PlanarAssembly/Main.lean)
  and `MovingKolmogorovSet` already reconstruct moving-Sun orbits in
  the plane (Lean 4.35); that application has `b=2`. Use its fixed
  Kepler split: with unit base masses, absorb `μ |y₁+y₂|²/2` in the
  perturbation. Verify the extra self averages depend only on fast
  actions and check the spatial jet in this fixed chart. Neither
  numerical continuation (TB-65) nor
  [the pin's spatial_series](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  supplies such a chart: the latter gives a series and clock per launch.

**Decision.** Isolate the 4.36 import, convert fixed analytic secular
data to the actual theorem input, choose a radius before a positive
rational scale, and transport via a periodic local coordinate map with
the moving-Sun vector field identity. Vary both passive variables and
use local inverse bounds for ambient volume. Check spin in the chart.
No orbit or frequency is an input. TB-68/69/70 concern approximation,
checking and cost downstream; the Bounemoura–Farré normal form around
each resulting torus is a separate theorem.

**Result.** [R16-kam](research/R16-kam.md) records the exact remaining
input. [Secular.cylinders](kam/SpatialKAM/Secular.lean) reuses the
fast inverse and collar from LeanPool's planar **boxes** (both concern
only the two Kepler actions), proves the averaged estimate and uniform
bound and applies the frozen theorem. The optional [check](kam/Check.lean)
inhabits this secular interface with a polynomial; no physical chart
for that example is claimed. [spatial_five_tori](kam/SpatialKAM.lean)
proves the lift from one fixed chart with a pointwise differential
identity. It uses the Jacobian on the half-open cell, recovers the
moving Sun and proves `ThreeBody.Solves` in physical time. Still
missing in Lean: a common spatial RPS chart and the actual normalized
Newtonian jet. CP (8.7) controls the separated limit; its estimate
must be justified in the fixed Kepler coordinates, including μ=0.

**Next step before implementation, 18 December.** Can we recover the
two inclination pairs analytically even at zero, without assuming
the spatial chart has full rank? CP (4.3), (4.7)–(4.8), Remark 4.2
and Appendix A (A.19)–(A.27) give the rotations and angular deficits.
LeanPool's [Poincare](https://github.com/LeanPool/lean-pool/tree/44167a341e1a72c107bf50790045832b41a12247/LeanPool/FixedSunPlanetaryKAM/Planetary/Poincare)
`Chart`, `Symplectic`, `Bijective` and `Product` already prove planar
analyticity, the angular momentum `Λ−Γ`, the lattice fibers and
nondegenerate differential through zero eccentricity. They take no
inclinations. The foundation's `SpatialFormula` reads physical motion
but has no such coordinate input. Use the planar map at fixed unit
masses. Factor the inclination part through two planar physical
states. With positive orbital momenta `a,b` and mutual action `r`,
write `G=a+b−r`. Use a common transverse coefficient for the two
opposite tilts so their spins sum to `G e₃` before the passive tilt.
Recover `a,b,G` by norms, read the passive pair from total spin,
undo that rotation and read the mutual pair from the first spin.
Check the inverse and differentiate it on an open domain. No node
angles, division by inclination or orbit samples are needed.

For the domain and Hamiltonian, use `poincare_elements` rather than
LeanPool's planar circular-tube comparison: the latter bounds planar
distances, whereas each inclined radius is unchanged and the two
rotations need not coincide. At unit masses the energy and determinant
give `Gᵢ² ≤ 2rᵢ` and `rᵢ ≤ 2Iᵢ²` (Gram inequality and vis-viva).
Thus `4u₀ < l₁` and `R² < l₀` suffice even on the closed cylinder.
Apply the common rotation to the momentum sum and position difference
in CP (2.1) to eliminate the passive pair exactly before averaging.

**Differential plan.** CP §4(iii–iv) uses symplectic polar coordinates
off the exceptional set and extension by regularity. LeanPool's
`delaunay_liouville` and `delaunay_symplectic` calculate planar columns;
`poincare_symplectic` handles the planar origin. None covers the
inclination differential. Instead use the antisymmetric primitive
`p·dq−q·dp`. For two frozen states with total spin `G e₃`, changing
their common rotation from `T(w,c,s)` to `T(w',c',s')` contributes
`G (cc' w·w' + ss') (w₂ w'₁ − w₁ w'₂)` to the polarized primitive.
At coincidence its coefficient is `2Gc`. Apply this separately to
the two inner rotations and jointly to the outer rotation. The inner
coefficients add to one; the outer coefficient is one. Differentiate
the primitive again and antisymmetrize using Mathlib's
`ContDiffAt.isSymmSndFDerivAt_of_omega`. This avoids singular angles
and a density argument; it is a proof of the raw-chart differential,
not a normal-form computation.

**Vector field.** LeanPool `hamiltonianVectorField_moving` uses
two components per planet and `hasFDerivAt_inv_planeLength`. Adapt
the inverse-radius differentiation to `ThreeBody.dot` in three
components. Test `dH` on arbitrary directions against `canonicalField`
using the actual `ThreeBody.accel`. Then use LeanPool's
`symplecticForm_hamiltonianVectorField` on the five active pairs,
the raw symplectic identity and equal finite dimensions to obtain
the pointwise push. This calculation must precede the degree-four
canonical normalization.

**Version 2 result.** [R16-kam](research/R16-kam.md) now checks
the unnormalized spatial construction through both zero nodes, the
closed-window estimates, full canonical differential and exact
Hamiltonian and field identities for every μ. The Cartesian proof
recovers CP's passive independence without appealing to a singular
chart. [Assembly](kam/SpatialKAM/Assembly.lean) uses LeanPool's
`apply_linearField_comp_of_symplectic` to construct the normalized
`Chart` from a ten-dimensional canonical change and matching averaged
jet. Its `Normalization` requires the specific Newtonian `P ∘ ψ`;
the polynomial check cannot supply it. CP §§7–8 still require a
fixed-splitting average, normalization and torsion proof in Lean.

**Average plan before implementation, 18 December.** Can the
`Normalization.sixth` test be stated using just the Newtonian
potential on two planar Kepler ellipses? CP §6 n.37 and Appendix B
(B.18)–(B.26) use the relative rotation, whose upper left block
is `1−c uuᵀ`, with `c=(2(a+b)−r)/(4ab)` for the two orbital
momenta `a,b`, mutual pair `u`, `r=|u|²/2`. CP's split has no self
terms. LeanPool `44167a34` (adapted from KAM-dev `b6af80d7`)
[SecularForm/Momentum](https://github.com/LeanPool/lean-pool/blob/44167a341e1a72c107bf50790045832b41a12247/LeanPool/FixedSunPlanetaryKAM/Planetary/SecularForm/Momentum.lean)
proves Féjoz's Lemma 64 for the planar chart, including circles.
`identification` deals with a single plane. Use `lemma64` for the
planar squared sum, `integral_pmom` and `avg_two` for the extra
projected product at unequal inclinations. Guard every sum of
integrals by continuity on the compact angle cell. The foundation's
`SpatialAverageSquare` concerns a radial collision profile, not these
two longitude means. Prove the exact spatial relative block by
composing our tilts; use it for both distances and momenta.

For the change of variables CP (7.23)–(7.30) shifts the longitudes
by a slow-dependent constant. LeanPool `SecularForm/Symmetry` has
`cell_integral_add` for arbitrary lattice-periodic integrands. Derive
continuous translation equivariance from the canonical differential
and preservation of fast actions (`Hamiltonian/Algebra`, transport
of a linear field), then use cell translation. Thus only the slow
map at zero longitude enters the potential average, and the self
correction changes only the constant coefficient. The intended test
must still concern a three-pair spatial jet with nonzero torsion.

**Remainder plan.** CP (7.24)–(7.30), especially n.49, uses
commutation with the rotation flow, evenness and a sixth-order
remainder. LeanPool `SecularForm/Symmetry` proves `poincare_antipode`
and `iteratedFDeriv_odd_eq_zero`; its averaged symmetry is planar.
Derive simultaneous slow sign reversal from the preserved oscillator
sum: transport its linear Hamiltonian field, compare the two rotated
solutions and evaluate at π. Combine both planar antipodes with the
relative block and translation of the averaging cell.

LeanPool `PlanarTorsion/NormalForm/Remainder.p11cN_remainder_bound`
requires an analytic remainder in two slow pairs and a vanishing
five-jet. Its line derivative lemma works in any dimension.
Mathlib `ContDiffOn.parametric_integral` needs joint finite-order
smoothness around a compact integration cell. Use it on the actual
composed perturbation, with a tube around the **closed** slow domain
for each fixed action. Bound the sixth derivative there and use
`taylor_mean_remainder_bound` on each ray. Only equality of the
constant, quadratic and quartic terms at zero should remain as input;
the result must cover the full three-disc domain in `Secular.sixth`.

**Version 3 result.** [RelativeTilt](kam/SpatialKAM/RelativeTilt.lean)
and [Average](kam/SpatialKAM/Average.lean) check the spatial correction
and its mean. CP §6 n.37 now holds with exactly the extra fast-only
constant required by the fixed split. [Longitude](kam/SpatialKAM/Longitude.lean)
and [Parity](kam/SpatialKAM/Parity.lean) derive the two symmetries
from the preserved actions and deficit, including the real shift in
CP n.49. [Remainder](kam/SpatialKAM/Remainder.lean) uses the generic
line derivative result and a sixth derivative bound at each action.
The adjusted [Normalization](kam/SpatialKAM/Assembly.lean) takes no
periodicity, constant coefficient or error estimate as input. Its
`EvenJet` still needs the diagonal quadratic and quartic identities
in every direction for the explicit averaged mutual potential after
the canonical change. Neither the planar torsion theorem nor parity
supplies those identities or nonsingular spatial torsion.

**Eigenframe and divisors plan.** CP (7.17), (7.19)–(7.24) and n.48
lift an action-dependent orthogonal frame by a compensating longitude
shift. LeanPool `PlanarTorsion/Frame.p11c_rotationLift_chart` already
checks the shifted map, but for two fast and **two** slow pairs.
`SpectralAdapter` proves the literal fixed-Sun quadratic identity and
the strict ordering of two negative eigenvalues; `Quartic.quartic_explicit`
computes only the planar quartic. Neither that code nor the pinned
foundation supplies the mixed inclination terms. Identify the restriction
of our potential to zero mutual inclination pointwise before taking jets.
Extend the planar lift by the identity on the third pair, split the
symplectic form, and use the preserved sum of actions to bound the
image of smaller discs. This gives a concrete first `Change`.

In oscillator units the horizontal frequencies are twice the two
eigenvalues `x/2 < y/2 < 0`. Test the predicted vertical frequency
`−x−y` separately from its identification with the potential Hessian.
For zero-sum indices of length at most four, reverse sign so `k₂ > 0`
when possible. Then `k₀ ≤ k₂` and the divisor is
`(k₂−k₀)(y−x)−3k₂y ≥ −3y`; when `k₂=0` use the spectral gap.
Thus one explicit positive lower bound should work on each compact box
by continuity. This uses no all-orders nonresonance assertion.

**Inclination coefficient plan.** CP (B.31)–(B.32) expands the
inverse distance before averaging. For two planets the exact relative
block allows a divided difference instead: on a ray `s w` write
`D = d² + 2 s² L`, where `d` is the planar distance at the same
eccentricities. The potential difference is exactly
`s² 2L / (√D d (√D+d))`. At zero the quotient is a projected product
on two circles divided by the cube of their separation. LeanPool
`SecularForm/CrossJet/Selection` proves `torus_reduce`, `quad_integral`,
`inv_cube_sep2` and the *second* Fourier-mode integral for a planar
cross Hessian. Use the same reduction with the **first** harmonic
and match the negative trace in `PlanarTorsion/SpectralAdapter.p11cQ`.
The planar code does not differentiate the inclination quotient. Use
joint analyticity at zero over the compact cell, Mathlib's parametric
integral and `iteratedDeriv_mul` to isolate its mean's second derivative
as the entire remaining spatial contribution at degree four.

**Version 4 result.** The [lift](kam/SpatialKAM/Frame.lean) and
[horizontal restriction](kam/SpatialKAM/Horizontal.lean) check the
planar comparison including the longitude shift. [Circle](kam/SpatialKAM/Circle.lean)
and [PolarRay](kam/SpatialKAM/PolarRay.lean) give the first Laplace
harmonic and identify the vertical frequency with `−2 trace(p11cQ)`.
[SpatialJet](kam/SpatialKAM/SpatialJet.lean) proves CP (7.21) in the
fixed chart in every direction, plus an exact quartic formula with
the spatial correction equal to half the second derivative of the
smooth quotient mean. [Spectrum](kam/SpatialKAM/Spectrum.lean) proves
the uniform finite divisor estimate for these frequencies. This
checks the denominators of (7.17), not the quartic transformation
itself. The remaining coefficient extraction, canonical change and
torsion estimate must include the inclination correction.

**Composition plan before integration.** CP (7.16)–(7.17) uses the
time-one map of a quartic Hamiltonian. LeanPool's planar
`PlanarTorsion/NormalForm.real_lie_taylor` assumes an analytic
Hamiltonian, a two-pair flow and a second bracket integral. Our
three-pair potential mean is proved C⁶ locally; only the cubic
displacement of an odd near-identity change affects the fourth term.
Use Mathlib `IteratedDeriv/FaaDiBruno.iteratedDeriv_vcomp_eq_sum_orderedFinpartition`
and `OrderedFinpartition.extendEquiv` directly on each ray. For even
`F` and odd `g` tangent to the identity, only the all-singletons
partition and four `(3,1)` partitions survive. Polarize the Hessian
using `ContDiffAt.isSymmSndFDerivAt`. Thus the final equation should
be `H₄(z) + DQ(z)[g₃(z)] = JᵀβJ/2`, with `g₃` the third directional
derivative divided by six. Compose the supplied second change with
the checked frame on a larger window and deduce `Normalization`
and the physical result. This will leave the construction of the
second map and torsion, not a jet identity for an unknown composed
Newtonian average, as the next research problem.

**Version 5 result (TB-71).** [Fourth](kam/SpatialKAM/Fourth.lean)
checks the fourth-order composition rule and
[QuarticStep](kam/SpatialKAM/QuarticStep.lean) constructs the matching
`Normalization`, proving the physical conclusion from an analytic
canonical change tangent to the identity in the slow variables,
its cubic displacement equation and symmetric nonsingular torsion.
The conditional bridge needs neither an analytic flow for the
generator nor the planar Lie remainder. [TB-79 and TB-73](research/R16-kam.md)
subsequently constructed the map and proved nonsingular torsion.

## TB-1 · Publication priorities after the compressed check, 18 December 2026

The [second review](paper/publication-review-2026-12-18.md) compares
[main `058b9a8`](https://github.com/stefan-ernst/three-body/tree/058b9a85bb2b074906a8a340e8ae665d62681ae9)
and the separate [integration reduction `849cd2d`](https://github.com/stefan-ernst/three-body/blob/849cd2d54f9d2ecbb1307d9aa37730a36a9a5d0c/kam/Prediction.lean).
Lead the formal paper with the signed physical-time checker. [Birrell,
Thm 6](https://arxiv.org/abs/1410.0785) already validates a piecewise
polynomial Green operator; [Dolgov–Vejchodský](https://arxiv.org/abs/1905.08572)
already bound errors in tensor trains for elliptic problems; [Immler](https://doi.org/10.1007/s10817-017-9448-y)
already verifies ODE enclosures in a proof assistant. Compare the exact
contractions over cell pairs and the passage from a rational test to
ordinary Newtonian continuation. `BlockCheck.sound` quantifies over all
candidates; `Trial.Verifier` prices the generated ones in trial input
length. The branch reduces the shorter planetary theorem to normalization
and binary column construction. It does not prove the longer horizon.

Keep the finite rank bound separate from Gao's continuous theorem and
the long-return fraction separate from the detector. For the short
mechanics note, the review gives a conditional calculation of constants
at minima from the pin's slow periodic profile and the draft torque
orders. Realization of each geometry needs separate evidence. These are
publication recommendations and source checks, not new Lean results.

## TB-1 · GitHub follow-up for the integrated proof, 18 December 2026

The [v3 reduction](https://github.com/stefan-ernst/three-body/blob/ff508b83c8fae35fd1f889b503706a44cd8f921b/kam/Prediction.lean#L62-L82)
asks for stability on **every** physical torus. Is it enough to prove
it only for the specific suspended cylinder tori? Armstrong and
Komargodski's [IsCylinderTorus](https://github.com/LeanPool/lean-pool/blob/44167a341e1a72c107bf50790045832b41a12247/LeanPool/FixedSunPlanetaryKAM/Frozen/Planetary/Defs/IsCylinderTorus.lean)
already includes the zero symplectic pairing of the five tangent
columns in the ten active coordinates. [Chart.lift](https://github.com/stefan-ernst/three-body/blob/b248089ba1f5a8fe4d86bb437de6d305e9fbe556/kam/SpatialKAM.lean#L102-L108)
forgets it. Use `Chart.suspend` for positive volume, then recover
the reduced witness at each preimage from the same Kolmogorov set.
Test that this suffices for `of_stable` with the original `R16c`
conclusion. It would let the linear transport proof work in the
reduced chart with a constant passive pair. The active variational
estimate, its transfer through the chart and the complex restart
estimate still need proof. No change to the dynamics or the algorithm.

* **TB-73.** Tau Ceti's [local extension and identity theorem](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Analytic/Complexification/Basic.lean),
  [chart and inverse](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Analytic/Complexification/Chart.lean)
  and [open-set gluing](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Analytic/Complexification/Neighborhood.lean)
  are available at the **exact** Lean 4.36.0 / Mathlib `fc4f59e5`
  pins. Test these on the existing dependencies. The domains are
  finite coordinate spaces; flatten products before using the lemmas.
  Compactness and periodicity are needed for a uniform strip.
* **TB-70.** CSLib Frontier at `7eac41b3` (Lean 4.36.0-rc2,
  Mathlib `bbff2954`) has Reitwiessner and Schlesinger's
  [normalized rational arithmetic](https://github.com/cslib-community/cslib-frontier/blob/7eac41b3aac7cc522411eccfd900b870b1174334/CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Rat.lean),
  Schlesinger's [polynomial-time elimination](https://github.com/cslib-community/cslib-frontier/blob/7eac41b3aac7cc522411eccfd900b870b1174334/CslibFrontier/Computability/PolyTime/LinearAlgebra/RationalElimination.lean)
  with unary dimensions and Demaine's [transfer to TM2](https://github.com/cslib-community/cslib-frontier/blob/7eac41b3aac7cc522411eccfd900b870b1174334/CslibFrontier/Computability/Machines/Turing/TM2/Reverse/Transfer.lean).
  Source comparison only. The [compiler](https://github.com/cslib-community/cslib-frontier/blob/7eac41b3aac7cc522411eccfd900b870b1174334/CslibFrontier/Computability/Machines/Turing/TM2/Reverse/Program.lean)
  uses `Option Bool` work symbols and a whole-machine halt. First
  price an operation with our rational framing, binary stacks and
  arbitrary suffix restoration before considering a port. Solving a
  system alone does not implement adaptive dual updates.

**Checks and decision.** With the built TB-71 `b248089` and TB-73
`82a203d` modules, `lake env lean --stdin` accepted `of_cylinder_bounds`
with the original conclusion. [TB-73](https://live.windshift.dev/workspace/TB/item/73)
comment 6587 contains the complete standalone proof. This reduces
the scope of the bound, **not** the number of hypotheses discharged.
[TB-76](https://live.windshift.dev/workspace/TB/item/76) targets the
reduced physical transport estimate. In isolation the six Tau Ceti
modules compiled unchanged, then imported alongside `SpatialKAM` and
`PredictionOrbit`. Both `exists_complexification_pi` theorems,
`eventuallyEq_of_eventually_real`, `exists_eqOn_of_forall_real`,
`OpenPartialHomeomorph.exists_complexification` and the new reduction
reported only `propext`, `Classical.choice`, `Quot.sound`.

The [LeanPool changes since the KAM pin](https://github.com/LeanPool/lean-pool/compare/44167a341e1a72c107bf50790045832b41a12247...9504d6adfaeb62ecc14af523c53a188f58b55bd3)
do not touch that application. The [additional HHT certificates](https://github.com/cosmooslee/three-body-hht6-kam/tree/3fc0aa4dfb3e6357bb83a2c3297772df9e3654f8)
concern selected planar orbits. [RadiiPolynomial's Fourier system
theorem](https://github.com/IlPreteRosso/RadiiPolynomial/blob/2968137118645d753c444c1bf726d4f9d7d0d97f/RadiiPolynomial/Certification/Fourier/System/Certify.lean)
certifies a local zero of specified coefficient equations from a
checked record. Neither supplies a spatial secular chart or a
polynomial-cost Newtonian prediction algorithm on the dyadic grid.

## TB-1 · GitHub comparison for the R16d proof, 17 December 2026

Source inspection, not a local build of the other projects. Compare
[R16d v2](https://github.com/stefan-ernst/three-body/blob/a0d5773c70a54090ef54f174f2c41b8f3cbb8564/research/R16d.md)
on one rational launch and date, counting bits of the actual date and
the requested precision. The [11 upstream changes since the pin](https://github.com/flyryan/three-body-lean/compare/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec...421224c29672263f69e7c91c346b84d564590b78)
are the previously reviewed collision, encounter and publication changes.

* **TB-71.** The October KAM-dev exploration cited below predates
  [the moving-Sun theorem](https://github.com/scottnarmstrong/KAM-dev/blob/b6af80d73f92877f6320683c2a85987b5d765b6b/KAM/Frozen/Planetary/Theorems/PlanarTwoPlanetKAM.lean#L47).
  Its [conclusion](https://github.com/scottnarmstrong/KAM-dev/blob/b6af80d73f92877f6320683c2a85987b5d765b6b/KAM/Frozen/Planetary/Defs/MovingKolmogorovSet.lean)
  includes physical reconstruction, clearance and positive-measure
  coverage by analytic Diophantine four-tori **in the plane**.
  LeanPool's [properlyDegenerateKAM](https://github.com/LeanPool/lean-pool/blob/44167a341e1a72c107bf50790045832b41a12247/LeanPool/FixedSunPlanetaryKAM/Frozen/Planetary/Theorems/ProperlyDegenerateKAM.lean)
  is generic despite the folder name and matches Lean 4.36 and Mathlib
  `fc4f59e5`. Test two fast and three slow pairs. Still needed: the
  spatial Newtonian chart, joint analyticity, averaged expansion and
  torsion hypotheses, physical lift and ambient measure. This is the
  CP11 Theorem 11.1 step, not 11.2 or the later Bounemoura–Farré estimate.
* **TB-69/70.** [PTime's certificate](https://github.com/jfearnley/PTime/blob/17678e5384544a6d274309a77775f9b37f8bca88/PTime/TM/Certificate.lean)
  matches both pins and bounds a machine on every valid encoding. Its
  [Horner example](https://github.com/jfearnley/PTime/blob/17678e5384544a6d274309a77775f9b37f8bca88/PTimeTests/Frontend/Downstream/Followup/HornerLeft.lean)
  uses naturals. Try a bounded rational readout with explicit precision
  budget of length proportional to `p`. Success on the selected grid,
  the cost of finding a successful branch and acceptance soundness
  remain separate obligations. [Polytime2's Smith reduction](https://github.com/mmaroti/polytime-lean/blob/88ad0c71f5f1dd2f737a16fb0938c183961f8ac7/Polytime2/Matrices/IntegerSmithReduction.lean)
  returns both integer bases; a rational solve needs denominator
  handling and the project uses Lean 4.35.
* **TB-67/72.** [Gao R4.2, Theorem 1, (1), (4)–(7)](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/temporal-rank.tex)
  and [Corollary 1](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/three-body.tex)
  claim linear growth in the number of shared time curves at small
  fixed error on confined families of uniformly positive volume.
  A single TB-67 cell has volume `2^(-12B)`; a separately constructed
  readout per launch need not share any time curves. Test whether
  R16c's uniform tubes transfer the bound to a table of successful
  dyadic launches by extending corner values over their cells.
  This would limit a representation, not the cost of one prediction.

## TB-65 · Exact mesh launches near planetary tori

**Question before implementation, 17 December 2026.** For some fixed
rational masses, does a positive fraction of a twelve-dimensional
dyadic grid admit one uniform polynomial bit bound for certified
prediction out to `2^(cB)` at arbitrary precision? `B` is grid depth.

- [Pinzari, Thm A, §3 (47), Thm 3.1](https://arxiv.org/abs/1310.0181v3)
  gives positive measure and analytic Diophantine five-tori for the
  spatial three-body problem with small planetary masses and separated
  axes (`n₁=2,n₂=3`). For bounded domains and the precise lift use
  [Chierchia–Pinzari, §§2,4–5, Prop. 8.1 and Thm 11.2](https://www.mat.uniroma3.it/users/chierchia/REPRINTS/Invent11.pdf).
  At `n=2` the same positive ten-dimensional measure set is suspended
  over two constant canonical variables. Vary both; invert the analytic
  coordinates with the moving Sun and the original clock. Condition
  (11.1) permits a fixed positive rational mass scale. Thm 11.3 gives
  four frequencies after full reduction; Remark 11.2 warns that a
  reconstructed rotation can resonate. [Féjoz, Thm 63 and pp. 60–61](https://www.ceremade.dauphine.fr/~fejoz/Articles/Fejoz_2004_Arnold.pdf)
  gives the ambient measure argument but states `C∞`, insufficient
  by itself for the common complex strip.
- [KAM-dev `b6af80d7`, G1](https://github.com/scottnarmstrong/KAM-dev/blob/b6af80d73f92877f6320683c2a85987b5d765b6b/KAM/Frozen/Theorems/AposterioriKam.lean)
  uses supplied embedding and frequency; its [planetary comparison](https://github.com/scottnarmstrong/KAM-dev/blob/b6af80d73f92877f6320683c2a85987b5d765b6b/docs/explorations/planetary-and-nekhoroshev.md)
  distinguishes the degenerate planetary theorem from nondegenerate
  KAM. [Figueras–Haro](https://arxiv.org/abs/2403.10152) numerically
  continue translated tori and refine a planar solution;
  [NAFFlib `tune`](https://github.com/xsuite/nafflib/blob/9421088e4ab30f31759043556407510514096ea9/nafflib/naff.py)
  uses sampled signals. Neither provides the proposed exact-grid cost.
- [Pouly, Thm 7](https://arxiv.org/abs/1608.00135) charges polynomial
  IVP length. At `dcfa48c` [AT](foundation/three-body-lean/docs/drafts/forecast_probability.md)
  uses continuous laws with bounded density; [AL2–3](foundation/three-body-lean/docs/drafts/intrinsic_length.md)
  charge a size clock of order `H` under uniform confinement and
  separation. These are different from a grid fraction with cost
  polynomial in `log H`. [R16 §§1–5](research/R16.md) and
  [R16a §§1,3–6](research/R16a.md) supply the block and Green tests,
  linear transport and fourth-order approximation on a fixed torus.
  [TorusBlocks](ThreeBody/TorusBlocks.lean) and [BitBlocks](ThreeBody/BitBlocks.lean)
  cover transport, gluing, contractions and verification separately.

**Decision.** Use countable uniform budgets and outer measure to avoid
selecting tori measurably. Damp just the graph and center. Compare the
exact rounded lift to a nearby torus on a complex normal disk of radius
`a H⁻³`; its drift should cost `O(H 2⁻ᴮ)`, leaving room for `c<1/4`.
Expand to variable normal order on fixed phase charts before polynomial
gluing. Audit the same successful search branch, including variable
launch radicals and both signs, and count intersected mesh cells.
The nearby torus will be neither the answer nor an algorithm input.

**Result.** [R16c](research/R16c.md) proves the positive-fraction
claim on paper for every fixed `0 < c < 1/4`. CP Thm 11.2 supplies the
real family, not rational tori. Countable budgets and outer measure
give uniform witnesses; the actual rounded solution stays in restart
range. Cauchy in the scalar displacement parameter gives error
`O(2⁻ᑫ)` at order `q` with only `O(q log(2H))` log size on a fixed
chart. R16's finite test checks the exact launch at every precision.
Eleven [Lean results](ThreeBody/PlanetaryBlocks.lean) include the
grid implication and the two Taylor estimates. The assembly and
cost proof remain on paper. This counts launches at each depth,
without averaging the work or obtaining one infinite-time example.

## TB-75 · Reference residuals in coefficient norm

**Before implementation, 18 December 2026.** Target
[`Form.Local`](ThreeBody/BlockReference.lean) for the actual
`Cell.data` and `Cell.slope` of [R16-cell](research/R16-cell.md),
with height at most `2^(a(n+1))` for fixed `a`, uniformly in the
cell index, sign and all larger orders. Compare TB-73's
[JetLaw](https://github.com/stefan-ernst/three-body/blob/634e533b9bb3342df4b31b5d732267bcb61e1ae1/ThreeBody/PredictionPhysical.lean).

- [Walawska–Wilczak, (1), Algorithm 1 and Lemma 2](https://arxiv.org/abs/1509.07388)
  enclose state and variation on one step from a rough enclosure.
  [CAPD `BasicOdeSolver`](https://github.com/CAPDGroup/CAPD/blob/99f53fd7a6fb9087c9f83f7e1ce15c2fbcc138bb/capdDynSys/include/capd/dynsys/BasicOdeSolver.hpp)
  computes state and matrix coefficients starting with a supplied
  derivative. Sequential propagation or an endpoint enclosure does
  not bound the collected coefficients of the source-inverse defect.
- [Jaquette–Lessard–Takayasu, Taylor–Fourier product after (11)](https://arxiv.org/abs/2109.00159)
  and [van den Berg–Breden–Lessard–Murray, Lemma 8](https://arxiv.org/abs/1702.07412)
  give the algebra principle. Here the time variable is one-sided,
  the weights are `2^j`, and a first derivative must be paid for.
  [BlockVolume](ThreeBody/BlockVolume.lean) proves the graph inverse
  along a differentiable fundamental matrix. [BlockNear](ThreeBody/BlockNear.lean)
  handles polynomial perturbations but assumes a reference. Pinned
  flyryan `dcfa48c` [SpaceJet](foundation/three-body-lean/ThreeBody/SpaceJet.lean)
  covers scalar products of analytic germs. Checked upstream `421224c`,
  branches, issues, PRs and visible forks alongside CAPD and this project.
- Mathlib [SmoothSeries](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Analysis/Calculus/SmoothSeries.lean)
  permits differentiation on an open interval under summable derivative
  bounds. Its [absolute Cauchy product](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Analysis/Normed/Ring/InfiniteSum.lean)
  transfers polynomial identities to endpoints. The [formal derivative](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/RingTheory/PowerSeries/Derivative.lean)
  permits coefficient induction independently of convergence.

**Plan.** Differentiate the actual one-cell coefficient recurrence
on the launch line. Use the summable bounds from R16-cell to identify
the tangent at the next start. Propagate the graph and volume identities
in formal series and pass them across the seam by absolute convergence.
Differentiate the inverse identity to obtain backward transport.
Match the finite polynomials through order `D`, losing one order at
differentiation. Apply a weight-two first-jet bound to the remaining
terms, using the order-uniform `4⁻ʲ` state and variation bounds.
Control the nonlinear remainder separately by the product rule.
No orbit enumeration or numerical experiment is needed.

**Result.** [R16-jet](research/R16-jet.md) proves the entire reference
contract. [Cell.local_jets](ThreeBody/JetUniform.lean) chooses `a` before
the launch, order and tube witnesses. The time derivative costs one
order, and dilation by two converts the remaining cancellation to a
`2⁻ᴰ` factor in the collected coefficient norm. The inverse uses the
original launch and the undamped reciprocal graph. Neither a general
matrix inverse bound nor a numerical enclosure of a tangent endpoint
supplies this identity. Checked the specialization to TB-73's `JetLaw`
against its compiled Lean interface. The physical tube construction and
the machine cost of the algorithm remain separate. On checking the PDFs
again, the Taylor–Fourier algebra is after (11), before Lemma 2.1;
(18) concerns a trapping region.

## TB-74 · Local polynomial data for the undamped lift

**Before implementation, 18 December 2026.** Can one derive the
local hypotheses of [Setup.Data.Analytic](ThreeBody/BlockState.lean)
from a bounded real solution of the signed polynomial field on just
one cell, uniformly in the order and in off-graph starts?

- [Graça–Pouly, Props. 1, 4–5](https://arxiv.org/abs/1202.4407)
  bound recursive derivative polynomials in the derivatives of the
  field. [Pouly–Graça, §IV, Thms. 5, 7](https://arxiv.org/abs/1409.0451)
  give a sharper local geometric tail and Taylor cost. Their global
  stepping costs depend on elapsed time or curve length. Here the
  learner needs actual polynomials in the **unscaled input**, bounds
  on their coefficients and Lipschitz constants, and agreement with
  the [formal recurrence](ThreeBody/BlockTaylor.lean).
- [TaylorIntegration.jl `jetcoeffs!`](https://github.com/PerezHz/TaylorIntegration.jl/blob/9f64c6a057096f74dff2df40d5aa94deeb6d3fc9/src/integrator/jetcoeffs.jl)
  computes increasing orders by feeding truncated series to the
  field. At pinned flyryan `dcfa48c`, [SpaceJet](foundation/three-body-lean/ThreeBody/SpaceJet.lean)
  proves the product convolution for analytic scalar germs, and
  [SpaceTaylorUnique](foundation/three-body-lean/ThreeBody/SpaceTaylorUnique.lean)
  identifies supplied disk expansions. These do not supply the
  constructor's uniform launch-polynomial bounds. Checked upstream
  `421224c`, visible branches, issues, PRs and forks alongside the
  constructor and integration branches.
- Mathlib [mkDerivation](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Algebra/MvPolynomial/Derivation.lean)
  and [PowerSeries.derivative](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/RingTheory/PowerSeries/Derivative.lean)
  provide the two Leibniz rules. Use the derivation `L` of the
  step-scaled field. Form `P_j = L^j X / j!`. Prove the generating
  series map preserves products by induction on the coefficient of
  its formal derivative. Bound the one-norm of `L p` by degree times
  field mass times polynomial mass. Division by `j+1` cancels the
  linear growth in degree. Choose one dyadic step for the whole box.
  Along a bounded solution `z`, differentiate the sum of
  `(1-t)^j P_j(z(t))` through order `D`: every term but the last
  cancels. Use the same derivation estimate along a straight segment
  for the observation Lipschitz bound. No time stepping experiment.

**Integration decision.** The long-flow Lipschitz constant also
follows from TB-68: use [Chart.derivative_bound](ThreeBody/ChartDerivative.lean)
at order one and Mathlib's [convex mean value inequality](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Analysis/Calculus/MeanValue.lean)
on the inner half of a complex ball. Both endpoints must use the
same tracked graph center. This costs at most `2^(3n+2m+1)` in
the chart notation, independent of the order of the local polynomials.
For the launch stencil use the same inequality on complex inputs,
then Cauchy twice and [HasDerivAt.real_of_complex](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Analysis/Complex/RealDeriv.lean).
Requiring the cell box to contain the crude complex bound `2^m`
would make the step choice circular (`depth ≤ m`). Instead shrink
the launch disk so that flow values stay within one of the real
mesh. The local box can be fixed before choosing the step.

**Result.** [R16-cell](research/R16-cell.md) proves both
`Setup.Data.Analytic` and `Setup.Data.Variation` in
[Cell.learner](ThreeBody/CellVariation.lean) from bounded one-cell
solutions, the real flow identities, TB-68 tubes and scalar margins.
The local order-`j` polynomial has degree at most `5j+1` and coefficient
one-norm at most one. A disk of radius `4δ`, `δ = 2^(-3n-2m-4)`,
gives a true launch derivative bound `R 4⁻ʲ/δ`, including for
off-graph perturbations. This fills the local and stencil premises
of the existing program without adding a Taylor oracle. As in the
comparison above, a local Taylor bound alone gives no fast long-time
prediction theorem. [TB-75](research/R16-jet.md) subsequently proved
[Form.Local](ThreeBody/BlockReference.lean). The physical source of the
tubes and the bit cost of the trial program remain separate.

## TB-68 · From two analytic radii to a common block polynomial

**Before implementation, 18 December 2026.** Use the TB-70 interface:
sup norm in `BlockArc.Z`, inputs divided by a fixed `2^box`, one
vector of real multivariate polynomials per launch, sign, duration,
horizon and precision, shared over the entire union of eligible balls.
Only the bounds and coordinate scale are uniform across launches;
[R17](research/R17.md) explains why that order matters.

- [R16a §5](research/R16a.md), [R16c §4](research/R16c.md) and
  [R16d §§5–6](paper/recenter.pdf) give the two-radius proof on paper.
  [Recenter.normal_tail](ThreeBody/Recenter.lean) and
  [PlanetaryBlocks.chart_bound](ThreeBody/PlanetaryBlocks.lean) treat
  one line at a time. [TorusBlocks.glue](ThreeBody/TorusBlocks.lean)
  assumes the weight tails. [Mathlib Bernstein](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Analysis/SpecialFunctions/Bernstein.lean)
  uses variance for qualitative convergence; inverse degree error
  would not pay for exponentially large values far from a chart.
- [On the rates of pointwise convergence for Bernstein polynomials,
  Theorem 1](https://arxiv.org/abs/2411.10135) uses binomial tails
  for functions constant on an interval. [Pelekis–Ramon–Wang](https://arxiv.org/abs/1503.02284)
  develop the exponential moment method. Here the local data depend
  on the evaluation point: evaluate each node's *polynomial* there.
  Only uniform exponential concentration at a fixed radius is needed.
- [TaylorModels.jl](https://github.com/JuliaIntervals/TaylorModels.jl/blob/master/src/constructors.jl)
  stores `TaylorModelN` with a domain, center and interval remainder.
  Reviewed visible branches, forks and recent PRs/issues for related
  work. The [pin](foundation/three-body-lean) uses Bernstein bounds
  on one interval (`checks/src/closed_window.py`). Lean code searches
  for Bernstein/Hoeffding and Cauchy/MvPolynomial found concentration
  and integration work, not this shared union theorem. Mathlib's
  `Analysis/Calculus/FDeriv/Analytic`, `Analysis/Analytic/IteratedFDeriv`
  and `Analysis/Complex/CauchyIntegral` supply the local calculus.

**Decision.** First prove tensor concentration, polynomial degree
and coefficient one-norm control and the local-to-global reduction.
For each component use Taylor coefficients in the scalar normal
direction: a small disk for analytic dependence and growth, radius
two only at required arguments. Then truncate the analytic sum on
the fixed ambient box, expanding multilinear forms in coordinates.
Even a quadratic log-height loss from repeated Cauchy estimates is
affordable. Compose explicit natural polynomial budgets and check
the TB-70 promise. Deriving the input tubes from celestial mechanics
is separate; no chart hypothesis should supply the approximants.

**Sharpening.** Instead of spending only `r/2^D` per derivative
and discarding the Taylor factorial, spend `r/(D+1)` and keep it.
Mathlib's [`Real.sum_le_exp_of_nonneg`](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Analysis/Complex/Exponential.lean)
then bounds the entire translated coefficient mass by
`2^b exp((2 dim/r)(D+1))`.

**Result.** [R16-P](research/R16-P.md) proves the implication in
[Lean](ThreeBody/ChartPromise.lean), including `q.natDegree ≤ 2`
for the common degree and log-height budget. Tensor localization
uses a finite signed-bit exponential tilt; the bit strings may
repeat a node. The normalized coefficients and all cube values
are controlled by the same one-norm. `Chart.physical` covers
recentered tracking; `Chart.mesh_promise` uses only the original
`O(H 2⁻ᴮ)` tracking through `H = 2^floor(B/5)`. Both give the exact
[TB-70 promise](ThreeBody/BlockPromise.lean), and the rational feature
row box bound follows from the charts. The exponential sum is a
proof of existence. Neither the constructor nor its bit complexity
is inferred from enumerating those terms. The physical supply of
uniform tubes remains an independent hypothesis.

## TB-72 · Shared time curves on the successful grid

**Before implementation, 18 December 2026.** Does a single library
of time curves need linear dimension on the very launches where
[R16c](research/R16c.md) gives fast individual prediction?

- Gao, *Incompressibility without chaos*, R4.2,
  [Theorem 1, (1), (4)–(7)](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/temporal-rank.tex),
  [three-body grouping](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/three-body.tex),
  [B3, B8–B16](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/appendix-b.tex)
  and [D1](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/appendix-d.tex)
  give a continuous volume/time estimate, even after allowing two
  one-sided terms. A Jacobi position component has velocity derivative
  nonzero almost everywhere. Extend the finite table over cells and
  time slabs for a direct corollary without those terms. This uses
  no regularity of the proposed entries. The [figure code](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/artwork/generate.py)
  uses quadrature and eigenvalues for cosines. Main only, no visible
  forks, PRs or issues at inspection.
- [Arbes–Greif–Urban, Thm 4.7](https://arxiv.org/abs/2305.00066)
  use Fourier subspaces for a translated profile with half-wave
  symmetry. We need neither an optimal space nor exact translations
  of one common waveform. Mathlib's finite `ZMod.dft`, orthonormal
  bases and Bessel inequality cover the finite linear algebra.
  The [pinned foundation](foundation/three-body-lean) and Lean code
  search did not locate this grid result. Our [Koopman](ThreeBody/Koopman.lean)
  obstruction concerns an exact evolution law, not arbitrary columns.
- [Chierchia–Pinzari Thm 11.2](https://www.mat.uniroma3.it/users/chierchia/REPRINTS/Invent11.pdf)
  gives a positive-volume family. [Bounemoura–Farré Thm 1](https://arxiv.org/abs/2105.01297)
  (3.1)–(3.3) give a complex normal form at **every** small radius.
  Use [R16d](research/R16d.md) with radius proportional to mesh for
  a spectral comparison at all dates, keeping its query-dependent
  radius for the algorithm's cost.

**Decision.** Seek an independent finite proof with RMS rank
`Ω(min(H,2^B))` through the R16d horizon. Select a uniform visible
line, dilate in time at common rates, separate the base witnesses so
rounding is injective at each rate. Check distinct Fourier bins for
each witness and sum the projection budget of a common time subspace.
This proposed extension must pay for the frequency shift at the
new action; a small position error relative to the old torus cannot
be assumed on long windows.

**Jacobi transfer.** Rechecking [Gao A.1](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/appendix-a.tex),
one can keep both free terms in the short-window corollary. Use
disjoint smaller boxes rooted on the *Jacobi* lattice. Rational masses
give a common fixed denominator. The projected coordinates are rounded
separately, and the unused space is harmless if the total occupied
volume stays bounded below. This avoids transferring free terms through
rounding in coordinates that mix the two groups.

**Result.** [R17](research/R17.md), [draft §§2–4](paper/shared-curves.pdf)
uses both injections and the mesh-radius normal form to prove the
proposed RMS bound on paper. The frequency change is `O(2⁻ᴮ)`; the
error after using that new frequency is uniformly `O(2⁻ᴮ)` by
integrating the exponentially small remainder twice. Only the finite
retained modes need gaps. The bound levels off at inverse mesh because
the proof can no longer separate finer scales. [Lean](ThreeBody/SharedCurves.lean)
proves `spectral` from finite row models and incidence hypotheses,
including rounding, demodulation and normalization. The Newtonian
witness construction and cost remain paper proofs. Draft §§5–6 give
the Gao corollary with free terms through a small multiple of inverse
mesh, and the shorter scale-averaging argument without them. For
`H = 2^floor(B/5)` the original R16c first-exit estimate suffices
for that transfer. Neither argument rules out short bit-address
products or nonlinear prediction.

## TB-66 · Recenter after frequency drift

**Before implementation, 17 December 2026.** At mesh `2⁻ᴮ`, can the
finite-horizon question of TB-65 reach `exp(c 2^(aB))` in time
polynomial in the *actual date bit length*, `B` and output precision?

- [Chierchia–Pinzari](https://www.mat.uniroma3.it/users/chierchia/REPRINTS/Invent11.pdf)
  (2.1), §§4–5, Prop. 8.1 and Thm 11.2 give a common reduced
  Hamiltonian, two passive variables and analytic Diophantine
  Lagrangian five-tori on a positive-measure set for two planets.
  Use partial reduction: Rem. 11.2 warns against inferring the
  fifth frequency from Thm 11.3. [Berti–Bolle Thm 1](https://web.ma.utexas.edu/mp_arc/c/14/14-61.pdf)
  uses an isotropic graph. Use the relative Moser construction
  directly in the analytic leaf, without a graph assumption.
- [Bounemoura–Farré Thm 1](https://arxiv.org/abs/2105.01297)
  (3.1)–(3.3) give a **complex** finite Birkhoff normalization
  with remainder `exp(−c r^(−1/(τ+1)))`. Their real angle estimate
  (1.3) by itself gives neither arbitrary precision nor estimates on
  general lifted variations. Their Thm A goes much longer on an
  open subset, whose small exceptional volume alone would not control
  a prescribed lattice. Use only Thm 1, for *every* nearby action.
- [Caracciolo–Locatelli](https://arxiv.org/abs/2102.05959) use
  rigorous majorants for stability near elliptic equilibria.
  [Birkhoff.py](https://github.com/yonesuke/Birkhoff.py/blob/2027b619a363af293c20ebb2f4240ad66160c452/Birkhoff.py)
  implements symbolic Lie transforms (main only, no visible forks,
  issues or PRs at check). The Lean [decorated trees](https://github.com/google-deepmind/formal-papers-2025/blob/main/arxiv/2505.04547/Papers/arxiv_2505_04547/MainTheorem.lean)
  and [normalization operators](https://github.com/google-deepmind/formal-papers-2026/blob/main/arxiv/2605.02839/Papers/arxiv_2605_02839/Normalization.lean)
  concern formal expansions. The [pin's AT](foundation/three-body-lean/docs/drafts/forecast_probability.md)
  prices work under continuous input laws. These comparisons do
  not supply a checked endpoint algorithm on this mesh.

**Decision.** Take action radius comparable to `(1+log H)^(−τ−1)`.
Freeze the *new* action of the input, retaining the passive pair.
Prove that the actual polynomial flow from its complex phase graph
is bounded on an ambient `H⁻³` tube: `w⁻²−distance²` is conserved
even off graph, so the error enters as a small forcing and costs
two time factors. Check uniform charts, all orders in the tube
and the [R16](research/R16.md) construction with varying inputs.
The normal form must serve only to prove the cost of this search.

**Result.** [R16d](research/R16d.md) extends the [R16c](research/R16c.md)
date scale from `2^(cB)` to `exp(c 2^(B/m))` on paper. The first
normal form suffices. With angle drift `O(H⁻¹)` on the full complex
tube and `O(H⁻¹⁸)` on its central graph, R16c's variable-order
estimate now applies around a moving reference instead of the old
torus. Use the existing `PlanetaryBlocks` tail and grid proofs.
The high fraction is obtained by choosing a smaller fixed box;
the all-actions normal form, not the zoom, gives the longer time.
The [Lean components](ThreeBody/Recenter.lean) check individual
implications, not the full analytic construction or complexity.

**Physical-torus follow-up, before implementation.** Does the local
estimate require the planetary chart? [Guillemin–Jeffrey–Sjamaar,
Thm 2.5](https://arxiv.org/abs/math/0101159) describes a symplectic
cross-section and its group saturation. For `SO(3)` use just the
positive momentum ray; compare [CP §2 and Remark 5.1](https://www.mat.uniroma3.it/users/chierchia/REPRINTS/Invent11.pdf)
on the vertical leaf. [TauCeti `3777c6a`, cross-section embedding](https://github.com/TauCetiProject/TauCeti/blob/3777c6a468d492b6097421881649945511866ae7/TauCeti/Geometry/Symplectic/Hamiltonian/MomentMap/CrossSection/Submanifold.lean)
checks the smooth submanifold result under a nondegenerate Kirillov
pairing. The pin's [angular_constant](foundation/three-body-lean/ThreeBody/SpatialReserve.lean)
is conservation on a regularized run. Neither provides the analytic
product chart for the complex restart estimate. [Pinned torus §2](paper/pinned-torus.pdf)
projects dual columns for linear transport, but the projected columns
need not be isotropic. Correct their skew pairing before applying
relative Moser. Use a local analytic rotation depending on spin direction
to restore the two passive parameters; only the leaf must be canonical
for Bounemoura–Farré Thm 1. Verify the frame algebra and the passage
from the logarithmic budget to `exp(2^(δB))` on the closure in Lean.

**Result.** [R16d v2](research/R16d.md#the-local-result-for-a-physical-five-torus)
derives the local estimate for any fixed ordinary analytic embedded
Diophantine five-torus of nonzero spin. The angular momentum bracket
gives a ten-dimensional symplectic section without fixing spin magnitude.
The half-skew correction makes its dual columns isotropic, and the
analytic rotation inverse transfers the complex perturbation estimate.
This meets BF (1.1) on the section. CP is still the positive-measure
input. Five additional Lean checks cover the frame algebra and the
grid implication for every `0<δ<1/m`, including the horizon floor.

## TB-56 · Correcting short extensions on the time interval

**Question before implementation, 17 December 2026.** For the
remaining pair in [R14c](research/R14c.md), can we recover the
state under just polynomial real growth and certify it when the
pair rotates in an analytic metric, without solving for that angle?

- [Erdélyi, Theorem 2.3](https://arxiv.org/abs/1602.02315) bounds
  the sup of an exponential sum by `πk/2` times its interval RMS
  for `k` arbitrary real frequencies. [Zhang, Theorem 1.1](https://arxiv.org/abs/2607.10501v2)
  gives sharp extrapolation rates and algorithms using observations.
  Only a relative extension of order `1/k²` is needed here. Absorb
  the added interval in the first inequality. Include polynomial
  modulation by coalescing frequencies in the proof, never numerically.
- [He–Li–Ekici](https://arxiv.org/abs/2512.13631) lift to torus
  collocation. [Blessing–Mireles James](https://arxiv.org/abs/2306.16597)
  estimate rotation and Fourier data from sampled invariant circles.
  [R11](research/R11.md) needs a spectral promise for window readout;
  [R9](research/R9.md) uses quantitative divisors to identify a
  pinned branch. Instead fit the *time interval*, move the same
  initial condition into each linearized least-squares solve, and
  use the computed endpoint with coarse character observables only
  to keep carrier errors below a fraction of a turn. The true
  trajectory should compete in this space to exponentially small
  error. Check that every extension resets the error, including
  coefficient regularization, moment evaluation and rounding.
- [Tobenkin–Manchester–Tedrake](https://arxiv.org/abs/1010.3013)
  verify polynomial funnels around approximate trajectories.
  [SumOfSquares.jl](https://github.com/jump-dev/SumOfSquares.jl/blob/e1ade10febe2f1a11c8dc4e399f53f25898f9a36/src/gram_matrix.jl)
  represents polynomial Gram matrices; compare [issue 252](https://github.com/jump-dev/SumOfSquares.jl/issues/252)
  and [PR 488](https://github.com/jump-dev/SumOfSquares.jl/pull/488)
  on trigonometric problems and forced zeros. Branch, visible fork
  and Lean searches did not locate the interval argument. The pin's
  [BJ, separation and precision](foundation/three-body-lean/docs/drafts/polynomial_collapse.md)
  supplies a rounded ellipsoid analysis. Use approximate Gram
  identities with strict slack in RMS rather than exact coefficient
  matching. [Date metric §§3,7](paper/date-metric.pdf) supplies
  the energy test and flag weights. Need short square factors for
  the two positive matrices even when their condition numbers grow
  with the horizon. No invariant metric may enter as advice.

**Rotation comparison.** [Avila–Fayad–Krikorian Thm 1.1](https://arxiv.org/abs/1001.2878)
gives analytic conjugacy to rotations for positive-measure energies
in a near-constant, one-frequency setting. [Bochi–Navas §1](https://arxiv.org/abs/1301.5464)
compares adapted norms and isometries for vector-bundle maps.
Here an analytic isometry on the actual quotient is a hypothesis,
not a consequence of a perturbation or a parameter theorem. Check
the distinction from [R16a](research/R16a.md)'s complex product
bound by a variable-speed rotation with very small divisors. Also
check the metric obtained from any nonreal invariant complex line
without a global choice of vector. The concurrent [R16b](research/R16b.md)
recovers the slice by finite jets at maximal rank; here only the
embedded state and the polynomial slice field are used.

**Result.** [R14d](research/R14d.md) and the [draft](paper/interval-reset.pdf)
use the interval inequality for the *difference* of the old trial
and an accurate competitor. At each extension the linearized solve
with the original launch row restores exponentially small error.
Only real polynomial growth enters candidate recovery; this alone
gives eventual correctness with no known threshold. A preserved
analytic metric gives two short approximate Gram identities and a
polynomial-time finite check, even without a real invariant line.
Unlike the supplied-trajectory and sampled-frequency methods above,
the search starts from the launch. Section 10 gives an abstract
Hamiltonian isometry failing the earlier transport strip condition;
it is not an obstruction to prediction. The ten [Lean components](ThreeBody/IntervalReset.lean)
use the interval inequality as an input where needed. The global
analysis and bit cost are paper proofs.

## TB-56 · A distance torus without frequency separation

**Question before implementation, 17 December 2026.** Can the
divisor-free [R16a](research/R16a.md) argument use only an analytic
torus of squared distances, even if the full flow is not known to
be quasiperiodic? [R14b](research/R14b.md) divides by base frequencies
twice. Neither division is licensed under mere rational independence.

- [Albouy §1, (5)](https://perso.imcce.fr/alain-albouy/Albouy_Nankai09_2004.pdf)
  gives the skew variable in the derivatives of the speed products
  and its own rate from distances. [Dullin–Montgomery §§2,6](https://arxiv.org/abs/2504.01272)
  give the matrix equations. [Foundation `SpatialSideTransport`](foundation/three-body-lean/ThreeBody/SpatialSideTransport.lean)
  compares exact initial data including the skew. Recover the skew
  analytically on an open set where the force matrix is nonscalar,
  then translate that germ using its known rate. Handle an identically
  scalar force separately. No quantitative bound on visit times
  should enter an existence proof for the atlas.
- [Budanur et al. (6)–(8)](https://arxiv.org/abs/1405.1096v2)
  project the vector field along a group tangent and integrate its
  speed, with a possible slice border. [Fassò et al. §§1,3](https://arxiv.org/abs/1411.7976v3)
  distinguish relative tori from quasiperiodicity upstairs. Use
  R14b's nonvanishing marker in place of a Fourier mode, keep
  physical time, and add an inverse marker coordinate. Fix *all*
  angular momentum components on the slice: the additional term in
  the linearization should then disappear from symplectic pairings.
  Compare [Figueras–Haro Prop. 2.9](https://arxiv.org/abs/2304.10205);
  here the slice field is not ambient Hamiltonian.
- [R16 §§2–5](research/R16.md) constructs cell polynomials from
  actual starts. R16a §§3–6 gets a common approximation by extending
  phase jets. Apply it on the slice, not to the exponential of the
  integrated angle. [TT-Toolbox `sum.m`](https://github.com/oseledets/TT-Toolbox/blob/a8a27cca54a7dc8090d1395575c2f74d3004ea38/%40tt_tensor/sum.m)
  contracts an existing tensor against ones. Use that elementary
  contraction with a prefix mask after fixed-degree multiplication;
  charge the phase error through the full horizon. The toolbox
  branches, sum change and visible forks provide no launch certificate.
- [Avila–Fayad–Krikorian Prop. 3.1](https://arxiv.org/abs/1001.2878)
  controls analytic circle sums at selected denominator scales.
  [Date metric §7](paper/date-metric.pdf) uses Fourier division for
  a real invariant line. Instead interpolate the *logarithm of
  length* from a real bound to the crude complex bound at arbitrary
  horizons, using [ReturnBoxes.thin_strip](ThreeBody/ReturnBoxes.lean).
  Check nonorientable lines and the return from the quotient.
- Targeted Lean and software searches: [formal-papers-2024, JacobiCoordinates](https://github.com/google-deepmind/formal-papers-2024/blob/ddfd8d4fc6153b3db68d4d48a269a10cba85e6a3/arxiv/2405.05233/Papers/arxiv_2405_05233/JacobiCoordinates.lean)
  treats the kinetic split and Jacobi coordinates. Flyryan main
  remains `421224c2`, Euler ejection branch, one visible fork and
  the commutation pull. No matching signed slice algorithm found.
  Reuse [TorusBlocks](ThreeBody/TorusBlocks.lean) for the affine
  bound, [BitBlocks](ThreeBody/BitBlocks.lean) for the checker and
  [ShapeDrift](ThreeBody/ShapeDrift.lean) for the marker.

**Result after comparison.** [R14c](research/R14c.md) and the
[draft](paper/slice-blocks.pdf) replace both Fourier divisions.
The local observation in Albouy's system extends by translation;
the slice equations have polynomial cofactors and their linearization
preserves the pairing on fixed momentum variations. This supplies
R16a's estimates at maximal distance rank. For the spatial normal
pair with an invariant real line, three-lines on integrated log
stretch at relative depth `1/(m+1)` suffices through `2ᵐ`, assuming
uniform real polynomial growth. The fixed-degree speed is summed
on the checked compressed history before the final rotation.
There is no inference of reducibility, a short product for the
rotated outputs at all addresses, or a bound for an arbitrary
rotating normal pair. Ten [Lean components](ThreeBody/SliceBlocks.lean)
support the paper proof.

## TB-64 · Learn the section and integrate the rotation

**Before implementation, 17 December 2026.** Do three planar or four
spatial independent analytic squared-distance frequencies suffice for
polynomial fixed-launch state cost, without a quantitative divisor
condition or an inertial torus?

- [Dullin–Montgomery, Thms 1, 3–4 and Lemmas 5–6](https://arxiv.org/abs/2504.01272)
  reduce by the full Gram matrix, distinguish orthogonal from oriented
  reduction and relate momentum rank to local freeness. The input here
  only specifies the launch; even in the proof only the position block
  is initially known on the torus. [R14b §§2–4](paper/shape-drift.pdf)
  recovers the skew product and flattens the angular rate by two
  Fourier divisions. [Fassò–García-Naranjo–Giacobbe, Thms 1–3](https://arxiv.org/abs/1411.7976v3)
  relate reconstruction on tori to commuting lifts and reducibility.
  A section by itself does not give a constant drift.
- [Marsden–Weinstein reduction](https://doi.org/10.1016/0034-4877%2874%2990021-4)
  ([Marsden–Ratiu, Prop. 3.2 and Thm 3.3](https://www.cds.caltech.edu/~marsden/bib/2009/13-MaRa2009/MaRa2009.pdf))
  gives the restricted form modulo the momentum stabilizer. Check the
  slice by its Poisson matrix and use `H−rate·(J_axis−h)` as a local
  Hamiltonian extension on the level. The polynomial field actually
  learned must preserve its graph and section even before damping.
- [TT-Toolbox `sum`](https://github.com/oseledets/TT-Toolbox/blob/a8a27cca54a7dc8090d1395575c2f74d3004ea38/%40tt_tensor/sum.m)
  contracts a supplied tensor with ones; [FLINT `arb/sin_cos.c`](https://github.com/flintlib/flint/blob/47cfcea9a83321df209941d24016b7aef43c7440/src/arb/sin_cos.c)
  propagates interval error for trigonometric readout. Neither supplies
  a rate tensor nor bounds its accumulated error from launch.
  [Pinned `dcfa48c`](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  gives exact disk readout; [draft AR](foundation/three-body-lean/docs/drafts/geometric_phase.md)
  treats planar horizontal lift at zero momentum, without this cost.
- [Reduced](ThreeBody/Reduced.lean) evolves all ten Gram entries;
  [ShapeDrift](ThreeBody/ShapeDrift.lean) proves the marker and skew
  rate. Mathlib `Analysis/Analytic/Order` connects analytic vanishing
  order to iterated derivatives. [TorusBlocks](ThreeBody/TorusBlocks.lean)
  gives shear and damping; [BitBlocks](ThreeBody/BitBlocks.lean) checks
  paired contractions and Green inequalities.

**Decision.** Form an analytic equation `d·skew=F` from differentiated
velocity products. Differentiate and subtract the known skew rate;
compactness should give a finite family with no common zero unless
the coefficient matrix is scalar. Use R14b's sign cover and marker,
check the reduced symplectic transport and [R16a](research/R16a.md)
hypotheses, then integrate only the requested prefix by a comparison
mask. Account for winding, absolute error and both signs.

**Concurrent work and refinement.** [R14c](research/R14c.md) landed
as `07edd11` during TB-64. It already proves the requested date
theorem by translating the observation patch and adjoining `1/x`
on the slice. Reuse [its Lean proofs](ThreeBody/SliceBlocks.lean).
[Albouy (5)](https://perso.imcce.fr/alain-albouy/Albouy_Nankai09_2004.pdf)
gives the skew rate and kinetic observation. The pin's
[fifth-order argument](foundation/three-body-lean/ThreeBody/SpatialSideOrder.lean),
[history theorem](foundation/three-body-lean/ThreeBody/SpatialSideFive.lean)
and [uniform exception](foundation/three-body-lean/ThreeBody/SpatialSideUniform.lean)
already settle order five for comparison of two ordinary launches.
They do not give an analytic inverse on the torus. Differentiate
both coefficients separately through order two, exclude simultaneous
zeros by the equilateral invariant subsystem, and test whether these
jets give an embedding modulo the distance periods. Keep the
reciprocal-norm gauge and an explicit winding budget for the readout.

**Result.** [R16b §1](research/R16b.md) gives a single analytic
Gram formula on the distance jet image: order four in the plane,
five in space, with constant launch skew for the scalar case. The
jet embeds the torus modulo its distance periods. Unlike comparing
two launches, the formula must stay analytic at every limiting phase.
The common scalar central equation rules out a denominator zero in
the nontrivial case. §§2–6 verify R14c's maximal-rank date conclusion
with the invariant denominator and a checked final error budget.
Twelve [Lean results](ThreeBody/ShapeBlocks.lean) include the general
finite observer and local identities. The fixed orders and global
cost proof remain on paper. No estimate for the general spatial
normal pair follows.

## TB-56 · Count the distance frequencies first

**Question and decision, 17 December 2026.** In [R14a](research/R14a.md),
can the absolute rotation be removed *before* estimating the phase
width of the products? In particular, do two independent frequencies
of the squared distances suffice for three frequencies of the physical
state, with no arithmetic condition on the additional rotation?

- [Dullin](https://arxiv.org/abs/1207.5883) and
  [Dullin–Montgomery §§2,5–6](https://arxiv.org/abs/2504.01272)
  give the Gram reduction, rank strata and the distinction between
  orthogonal and special orthogonal quotients. Our
  [closed equations](ThreeBody/Reduced.lean) use relative instead
  of normalized Jacobi columns. Need the reverse implication from
  analytic distances to a global analytic choice of phase-space
  representative on a finite angle cover. The rank here includes
  velocities. A triangle normal alone fails at syzygy.
- [Montgomery §1.1](https://arxiv.org/abs/dg-ga/9510005) reconstructs
  rotation between similar triangles; [Kuang](https://arxiv.org/abs/2106.15106)
  treats individual vectors and different endpoint shapes.
  [Foundation AR](foundation/three-body-lean/docs/drafts/geometric_phase.md)
  uses the planar horizontal lift and curvature at zero momentum.
  [Xiao–Chang–Niu (1.11)](https://arxiv.org/abs/0907.2021) and
  [Azimifard](https://arxiv.org/abs/2609.29577) illustrate why one
  cannot assume a periodic phase on a general line bundle. The latter
  concerns eigensections over translations, with additional dominated
  hypotheses for the analytic discharge. Instead, in rank three use
  the *axial phase-space row* to give a nonvanishing transverse marker
  by a four-dimensional symplectic determinant identity.
- [Fassò–García-Naranjo–Giacobbe Thms 1–3](https://arxiv.org/abs/1411.7976v3)
  give reconstruction, possible finite coverings and reducibility
  criteria for relative tori assuming commuting lifts or equivalent
  structure. [Liang–Xia–Zhou](https://arxiv.org/abs/2610.10101)
  study variational persistence of rotating loops, not a prescribed
  rational launch. [Figueras–Haro Prop. 2.9](https://arxiv.org/abs/2304.10205)
  use a completed Lagrangian frame. Our search has an extra unknown
  drift column even *without* a complete frame. Check the launch,
  close exact identities under rotations in the independent case,
  and keep the resonant case separate. Test maximality using only
  the distance tangents and rotation.
- [Avila, Appendix A, Thm 10](https://arxiv.org/abs/0905.3902)
  gives the complexified almost Mathieu exponent. The critical example
  of [Return boxes §§7–9](paper/return-boxes.pdf) suggests an obstruction
  even to the *wider strip* in §5, after adjoining passive frequencies.
  Check finite products by their extreme coefficient and check that
  the enlarged translation still satisfies the polynomial lattice
  bound ([Khanin–Lopes Dias–Marklof §2.4](https://arxiv.org/abs/math-ph/0509007)).
  A larger abstract Hamiltonian system is not a Newtonian example.
- Software and formal comparison: [LeanPool's rotating ellipse](https://github.com/LeanPool/lean-pool/blob/1da3f88c3b4a400282d2cac172fce4d9d9f5c356/LeanPool/PoincareThreeBody/RotatingEllipse.lean)
  treats the planar restricted perturbation. [TauCeti's magnetic
  Hopf reduction](https://github.com/TauCetiProject/TauCeti/blob/a82025074c51f06b7a4f5f7abe59070f25edd379/TauCeti/Geometry/Symplectic/Hamiltonian/Reduction/Cotangent/Magnetic/Hopf.lean)
  proves curvature and nonexactness on the full sphere; this module
  is absent at the compatible pin. Targeted branch, issue, pull,
  fork and Lean code checks did not locate the marker or the
  fixed-launch search. Flyryan main remains `421224c2`, other
  visible branch on Euler ejections. Use local `dot_deriv`,
  `PinnedTorus.secular` and the existing return verifier.

**One direction at a time.** [Huguet–de la Llave–Sire, Algorithm 1](https://arxiv.org/abs/1102.2461)
costs `k C(N)` for `2^k` iterates at chosen resolution `N` and
discusses the stability question. [Krishnaswami–Vishnu, (63) and
Appendix D](https://arxiv.org/abs/2004.05791) give the endpoint
derivative of a transition matrix for a flat connection.
[Formal-papers-2025, LaxAndMCYBE](https://github.com/google-deepmind/formal-papers-2025/blob/c35046c6f54f42487dcdc813a46d326f771723eb/arxiv/2505.22589/Papers/arxiv_2505_22589/LaxAndMCYBE.lean)
concerns exact zero curvature in sigma models. No comparable
finite error or cost proof found in the pin. For the three-angle
shape problem try an approximate endpoint identity in just one
section coordinate. Prove a product bound by stopping at twice
the real bound; retain that coordinate on a whole interval in each
node, allowing an extra period per level for translations. This
would avoid assuming that the launch supplies a symmetry or a
change of frame, but the small derivative defect must still follow
from a mathematical hypothesis.

**Signed dates.** [Pinned torus §3](paper/pinned-torus.pdf) and
[Mathlib `SymplecticGroup.coe_inv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/SymplecticGroup.lean#L193)
use the symplectic adjoint for an invertible map in a fixed space.
Here the ambient matrix representing a quotient map has a kernel.
Use the restricted two-form and its inverse on the orthogonal
representatives, both extended by zero, at the two endpoints.
Check that the adjoint gives exactly the backward product on that
bundle. Transfer the strip itself, without differentiating an
inverse or reversing the damping.

**Result.** [R14b](research/R14b.md) and the [draft](paper/shape-drift.pdf)
derive the marker (opposite quarter turns on positions and momenta),
the moving-frame solve and the maximal rank tests. The independent
rotation is fitted without including its angle in the small divisors
or return labels. §8 gives the abstract obstruction with an added
passive frequency; §§9–11 prove the one-direction criterion even
with a scale-dependent approximate correction. Only forward products
on the quotient are needed: the symplectic adjoint transfers their
strip bound and the invariant flag restores the full kernel bound
for both signs. The joint isotropic
strip is therefore too strong in general. No implication from real
polynomial growth to the directional criterion in the remaining
Newtonian pair has been proved. [Lean](ThreeBody/ShapeDrift.lean)
checks fourteen component statements, not the global or cost theorems.

## TB-57 · A computer or a prescribed tape?

**Before implementation, 17 December 2026.** For [R6](research/R6.md)
fix *all* rational data once, with an ordinary future. Can binary
integer dates alone select PSPACE-hard, constant-gap pair distances?

* [Doron-Arad–Mossel v1, p. 7](https://arxiv.org/pdf/2612.22767v1#page=7)
  explicitly vary the mass ratio and leave this quantifier order open.
  [Moore, (2), Lemma 0 and Theorem 4](https://sites.santafe.edu/~moore/nonlinearity-gs.pdf)
  allows local writes and variable shifts, and distinguishes periodic
  cylinders from periodic points of nonzero net displacement. His
  piecewise affine realization does not identify a Newtonian section.
  [Bennett, (11)](https://cs.princeton.edu/courses/archive/fall04/cos576/papers/bennett73.html)
  records transitions on a fresh tape. Use the forward stage indefinitely,
  charging a cell per tick. Check what happens on the closure of **one**
  run with arbitrarily long readout sweeps, not arbitrary unused tapes.
* At `dcfa48c`, [AJ](foundation/three-body-lean/docs/drafts/fixed_orbit.md)
  schedules by hypothetical completion; [AX](foundation/three-body-lean/docs/drafts/inertia_alphabet.md)
  uses two corrective letters and (AX1) to hold phase for every symbol.
  Their polynomial cost is in the number of velocity places, with the
  answers used to construct the name. AX's rational finite records use
  **nearby** data. Check the exact [AW1](foundation/three-body-lean/docs/drafts/exact_words_check.md)
  side lengths against the energy before searching for rational words.
  Square-root independence is classical (see [Aymone et al., §1](https://arxiv.org/pdf/2609.14161));
  here two positive terms permit elementary elimination, even after
  squaring the centered kinetic energy to allow spatial similarities.
* [AW](foundation/three-body-lean/docs/drafts/exact_words_check.md)
  and [AZ](foundation/three-body-lean/docs/drafts/word_clearance.md)
  propose a two-sided full shift with alternating sign **modulo rotation**.
  [verify_lineup.py](foundation/three-body-lean/checks/research/verify_lineup.py)
  checks local enclosures and synchronization inequalities;
  [verify_word_boxes.py](foundation/three-body-lean/checks/research/verify_word_boxes.py)
  concerns the AZ boxes. These are research drafts and software.
  [InitialLineup](foundation/three-body-lean/ThreeBody/InitialLineup.lean)
  concerns a first alignment at zero spin; [PassageWords](foundation/three-body-lean/ThreeBody/PassageWords.lean)
  proves combinatorial erasure identities. Neither proves this return
  conjugacy. [TB-42](ThreeBody/ReturnPrefix.lean) needs a substitution
  and variation bounds as inputs.

**Decision.** Give an answer-independent binary schedule and a quantitative
clock test. Compare the continuum of idle limits on this run with the
countable periodic points available at positive return counts. Separately
test rationality at the specified launch and convert AX timing to a single
pair test. Neither comparison can exclude an accidental hard rational
word elsewhere, lossy readout, or computation in additional variables.

**Result.** [R15 §§1–4](research/R15.md) gives the reversible local
update, exact timer and two obstructions. [Lean](ThreeBody/FixedTape.lean)
rules out a faithful signed shift given the adjacent limits, and checks
irrationality of the squared kinetic energy at AW1 and the scaling
contradiction. The machine and limit construction are on paper.
Under AX's draft bounds, `d₁₂(6k+1)` separates the two letters by a
margin of `.15` about `1.19`. Lean checks the phase induction step
and pair inequality. AX's nearby rational finite records are compatible:
the arithmetic obstruction is at the printed data, and the return
obstruction concerns full configurations, not output traces. No
fixed-rational hardness or upper bound follows.

## TB-56 · Two returns and a local certificate

**Question and decision, 17 December 2026.** Does polynomial real
growth force the [R14](research/R14.md) Fourier width for *arbitrary*
analytic variational equations? Can we verify the variation-of-constants
bound instead, without supplying the frequency or using a trajectory?
The comparisons below motivate two separate arguments. A restriction
on the certificate language would leave Newtonian realization open.

- [Koch, author's version](https://web.ma.utexas.edu/users/koch/papers/skewunivers/skewunivers4.pdf),
  Thms 2.2–2.3, (2.4), (3.1)–(3.7), (3.12)–(3.16), Lemma 3.1,
  §5.2 and Thm 6.3: at zero energy, critical coupling, inverse golden
  mean and the anti-reversible phase, the even renormalizations of
  the almost Mathieu pair converge locally in rescaled phase, with
  orthogonal fiber changes. This is a computer-assisted theorem.
  Use the commuting **signed** words (3.2), keeping track of which
  time is negative, rather than identifying both positive Fibonacci
  products with positive translations. Only the zero parameter is
  needed. The fixed point is in the domain of (3.14): the centered
  symmetric factor cannot be scalar. This is stronger information
  than nonconstancy of the functions. Checked the author's
  [Ada archive and logs](https://web.ma.utexas.edu/users/koch/papers/skewunivers/)
  (`SkewUnivers-Section9.tgz`, SHA256
  `391a1d90c879067e0c8e2cd321fbc48c7678f5c61ff40a722f9bf425a85b2354`):
  `taylors1-skews2.adb` uses the square root and divides by it in
  `RotParam`, and `Equalize` rotates both matrices. The fixed-point
  log enables this normalization. No independent interval rerun.
  Derive the all-phase polynomial bound by joining nested visits,
  then test a putative short form at **two** centered returns.
  These implications are not the Lyapunov exponent statement §6.
- [Avila–Krikorian §§4–5](https://annals.math.princeton.edu/wp-content/uploads/annals-v164-n3-p04.pdf)
  develop the commuting action and renormalized bounds assuming
  square-integrable conjugacy to rotations, at almost every center.
  We need a particular center and no such conjugacy. [You–Zhou
  Thm 1.1 and Cor. 1.1](https://arxiv.org/abs/1202.2911v2) give
  analytic embeddings near constants and for additional classes.
  Do not assume subcriticality at critical coupling. For this explicit
  transfer use time convolution of an equivariant frame; a section
  gauge suffices because its derivatives have fixed bounds.
- [Khanin–Lopes Dias–Marklof §2.5](https://arxiv.org/abs/math-ph/0509007)
  give the bounded-type lattice criterion and dual Diophantine
  formulation. Their renormalization concerns KAM linearization and
  invariant tori. Use bounded bases (also allow polynomial growth in
  the scale index) to cut *forward* products, including dissipative
  ones. No search through exponentially many denominators is needed.
  [Breden–Gonzalez–Mireles James](https://arxiv.org/abs/2409.20457)
  validate Feigenbaum fixed points by Chebyshev interpolation and
  operator estimates. Compared the [Julia transforms](https://github.com/joluigonza/renor/blob/27de995fbdb5eaee996d1f504e5a3d7e1fdc23cd/renor_code_submit/general_renor_functs_final.jl);
  the visible fork has the same main, no other upstream branches,
  issues or PRs found. Our check needs finite real product residuals
  on boxes, not a fixed point theorem for a renormalization operator.
- [PaperLib's renormalization](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Dynamics/Torus/CompactCocycle/Renormalization.lean)
  includes group-general `CocycleAction.cfStep_commutes`; the
  compact-group estimates do not control noncompact stretches.
  [TauCeti](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/DiophantineApproximation/ContinuedFractions/Basic.lean)
  supplies scalar convergent estimates. The Dani–Sahasrabudhe
  formalization (formal-papers-2025, 2512.06937) concerns complex
  continued fractions. No corresponding return certificate located
  in the pinned three-body foundation. Use [Mathlib's three-lines
  theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Hadamard.lean)
  to pass from real bounds to strips of width proportional to inverse
  product length. In one transverse phase these strips match the
  return scale; more phases generally need wider strips. Verify the
  DAG size, error amplification, cost of obtaining the base maps and
  stability at a rational trial before claiming a fixed-launch result.

**Result.** [R14a](research/R14a.md) and [the draft](paper/return-boxes.pdf)
give the forward construction and trial checks in §§2–6. Three-lines
is enough for two frequencies. The extra higher-dimensional scale
is unresolved. §§7–9 derive a separate abstract width obstruction
from Koch's signed pair convergence. The first generator at even
scales runs backward; use its inverse for the forward stretch.
This closes neither Newtonian realization nor fixed-launch hardness.
[Lean](ThreeBody/ReturnBoxes.lean) checks eight supporting statements;
the renormalization input and global derivations are not formalized.

## TB-56 · Supporting proofs for the date metric

**Repository check, 17 December 2026.** Which existing Lean proofs can
replace steps in [R14](research/R14.md), and do their hypotheses fit?
Following [flyryan's Floquet imports](https://github.com/flyryan/formal-papers-2026/blob/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2607.17339/Papers/arxiv_2607_17339/FloquetODE.lean)
led to [PaperLib v4.36.0](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86)
and [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0).
Their release chain uses our Mathlib commit `fc4f59e5`. The two-time
propagator and the strip Fourier estimates are direct candidates;
the periodic Hill theorem needs a trace integral and a strict
discriminant bound. The analytic KAM existence theorem does not pin a
specified launch. Poznanski's two three-body solutions target older Lean.

**Check protocol.** Try the unmodified source closures in isolation
against our Lean and Mathlib for the propagator, parameter dependence,
Fourier solver, density, jets and Hill test, plus the two `Solution`
projects. Stop at the first failed prerequisite per chain or after the
selected theorem axiom checks, capping the external library slice at
160 modules. Missing imports or elaboration failures rule out immediate
reuse of that checkout as tested. This is a compatibility check, not a
numerical experiment. No change to the foundation pin.

**Proposed reuse before implementation.** Apply
[Wronskian, lines 116–135 and 197–201](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/ODE/Wronskian.lean#L116-L201)
to the continuous path `B` on the trial line. This supplies the
homogeneous solution through every vector at any time. Avoid selecting
eigenvectors in §3: set `Y=P[u,u]`, `N=‖u‖²`, `d=a+2J`. Then
`Y′≤aY−N/2`, `N′≥−2JN` give `D′≤aD` for `D=2dY−N`. Pull
nonnegativity back from unbounded future returns, first for `Y`, then
for `2Y+(T−t)D` on `t≤T`. If `D` were negative, a sufficiently late
return `T` would contradict the latter bound. This gives the same
constant without compactness of the unit sphere. Check an optional
PaperLib specialization separately from the Mathlib-only proof.

**Checked result.** The [reuse guide](research/proof-reuse.md) maps
17 audited external declarations to their proof obligations. All 120
modules in the selected PaperLib/TauCeti closure compiled after using
package-specific options for the failed determinant chain. The
[optional bridge](CheckPaperLib.lean) removes the solution premise from
[`periodic_lower`](ThreeBody/DateMetric.lean). All 18 checks use only
standard axioms. The uniform bound follows from a **semidefinite**
one-phase check; the strict differential deficit does the rest.

**Other matches, inspected at source level.**

- [AnalyticFlow](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/ODE/AnalyticFlow.lean#L690-L703)
  gives a common analytic launch neighborhood along an existing
  ordinary compact arc, a better fit for R1–R2 than a globally
  Lipschitz flow. Reverse the field for negative times.
  [VariationalTube](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/ODE/VariationalTube.lean#L402-L405)
  bounds the Taylor defect by `L‖e‖²` in a smooth tube. For R13 the
  [Green identity](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/ODE/NonautonomousDichotomy/Green.lean#L689-L696)
  assumes a global bounded solution; it cannot supply the missing
  finite-date branch selection.
- [TorusFourier](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Dynamics/Hamiltonian/TorusFourier.lean#L1391-L1405)
  proves isotropy for a smooth Diophantine invariant graph over all
  angles. [KamTori](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Dynamics/Hamiltonian/KamTori.lean#L642-L662)
  assumes a nondegenerate integrable part and small perturbation.
  R9–R14 allow lower rank and require the specified launch. The
  [converse Lyapunov theorem](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/ODE/ConverseQuadraticLyapunov.lean#L444-L452)
  starts with exponential decay and yields a smooth function **bounded
  by quadratics**, not an affordable phase-dependent quadratic form.
- Poznanski's non-default branches are particularly relevant:
  [Cubic.dualExists](https://github.com/atp89/lyapunov-degree/blob/ec9557938c1eb7f28ab8961e9fed157ebddf910f/Dual.lean)
  turns failed scalar residual feasibility into positive moments;
  [CollisionDegree.minimum_degree](https://github.com/atp89/lyapunov-degree/blob/b2192d251ac5f7f2613ed542febb58e84f106f87/Solution.lean#L58-L76)
  gives logarithmic versus inverse-damping degree costs for specified
  planar angular profiles. These are leads for the R14 row obstruction,
  not a counterexample: Cartesian polynomial degree couples radial
  and angular powers, unlike a free Fourier matrix on a torus.
- **Port needed.** Tested the `Solution` sources, not `Challenge`
  placeholders. [NBody.three_bounds](https://github.com/atp89/planar-three-body-order/blob/f651c449637b78189ca92971796cfe168d960858/Solution.lean#L620-L622)
  includes a spatial order-nine polynomial law on an open family,
  not an inverse from nine observations. The `4.35.0-rc2` file fails
  on `4.36.0` at lines 823 and 878 (strict derivative API and induction
  case). [Partial rigidity](https://github.com/atp89/three-body-partial-rigidity/blob/4147d6822996cca0c3c8e45da97f56a6fc0761a5/Solution.lean#L96)
  treats one distance constant over an interval in any real inner
  product space. Its `4.35.0` chain stops at `Solution/Selection.lean`
  lines 136 and 447 (sum simplification and induction case). Neither
  failure assesses the proofs under their own pins.
- **Critical almost Mathieu check.** [Bellissard](https://github.com/xiaruizhan/critical-aa-bellissard/blob/ab85768701583609f874a5a7fbf8f4ac3b32aa8e/CriticalAA.lean#L67-L105)
  gives the operator recurrence and a dimension reduction.
  [Ten Martini](https://github.com/facebookresearch/atlas-lean/blob/9802562c38ac4a20b2568d66289e692b840771b4/WantedExt/Analysis/TenMartiniWanted.lean)
  is a target. [MaxCoeff](https://github.com/akuncu/MaxCoeff/tree/a7cce4764e2eea3d5055534ccaa362e66c5764d1)
  controls largest coefficients, not products at a fixed rotation.
  The [Fibonacci return](https://github.com/Chacha-Mafu/fibonacci-amo-gap-width-asymptotics/blob/11049f368f95393a8698860a2bc5405744f939e9/paper.pdf)
  and [bounded-type moment](https://github.com/Chacha-Mafu/critical-amo-bounded-type/blob/779376d87923a874ee7164b08ba4eb652782be12/24_49AMO1211_ver5.pdf)
  drafts use finite chiral Jacobi matrices and sine products. A
  phase-family spectral identification does not give uniform bounds
  on every nonsingular transfer product. [Douglas–Mghirbi](https://github.com/Apsiape/almost-mathieu-exact-transport/tree/f6bcf00d8abc4256ce30eaadbca8e3ad2f276b4b)
  assume supercritical coupling. None of these comparisons establishes
  the real-growth premise and failure of the R14 budget together.

Checked the foundation's [11 changes since the pin](https://github.com/flyryan/three-body-lean/compare/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec...421224c29672263f69e7c91c346b84d564590b78):
collision orders, reading recovery and publication changes. The Euler
branch adds paper files. Retain the pin. Reviewed visible branches,
issues, PRs and forks on the relevant projects (sampled large lists;
MaxCoeff pulls endpoint returned 404). The newer [TauCeti Hill work](https://github.com/TauCetiProject/TauCeti/pull/52177)
uses a scalar π-periodic convention; the checked release's PaperLib
matrix theorem accepts our `2π` period directly.

## TB-63 · Full rank without frequency separation

**Before implementation, 17 December 2026.** Can we drop even
subexponential divisor control for the [R12](research/R12.md)
equality case, for certified state cost at one fixed rational launch?

- [Figueras–Haro, Prop. 2.9, (2.10–11)](https://arxiv.org/abs/2304.10205)
  gives triangular reduction for an invariant torus with ergodic
  frequency and a Lagrangian completion using commuting integrals.
  This step precedes the small-divisor solves. Our transverse spin
  generators do **not** commute. [Pinned torus §2](paper/pinned-torus.pdf)
  removes their symplectic plane; [launch rows §§2–3](paper/launch-rows.pdf)
  gives the more general rank count. [Date metric §§2,4,7](paper/date-metric.pdf)
  gives damping, finite strip bounds as a hypothesis, and a flag.
  Its pinned search still uses divisors. [R14a §§2–6](paper/return-boxes.pdf)
  pays for checked lattice bases and a Fourier trial even in dimension two.
- [Oseledets §2](https://doi.org/10.1137/090752286) relates train
  widths to unfolding ranks; the [TT-Toolbox dense constructor](https://github.com/oseledets/TT-Toolbox/blob/a8a27cca54a7dc8090d1395575c2f74d3004ea38/%40tt_tensor/tt_tensor.m)
  reshapes and factors the input. [Lindsey Props. 2,5,13](https://arxiv.org/abs/2311.12554v3)
  builds from function values with smoothness on a fixed interval;
  a growing physical horizon need not preserve those constants.
  [tAMEn](https://github.com/dolgov/tamen/blob/2179572837184fad0d1dfbb7f4837c011142e7e7/tamen.m)
  allows adaptive time slabs and sweeps, without our count.
  [Awerbuch–Kleinberg Prop. 2.5](https://www.cs.cornell.edu/courses/cs683/2007sp/papers/OLSP.pdf)
  uses an optimization oracle. [R16 §§1–6](research/R16.md) instead
  splits actual starts; it needs a *common* thin-tube approximation.
- The [pin `dcfa48c`, SpatialFormula](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  proves exact series, inverse and disk tail, without a date-length
  bound. [PaperLib](research/proof-reuse.md) gives qualitative density
  (`denseRange_pos_smul_torusMk`) and linear transport, not a strip
  budget. [LaunchRows](ThreeBody/LaunchRows.lean) checks capacity,
  pairing and phase cancellation; [BitBlocks](ThreeBody/BitBlocks.lean)
  checks exchange, prediction, contraction and the Green test.

**Decision.** Bound the shear by elapsed time before Fourier division.
Use conserved rows for general rank equality, continue the projected
estimates on the actual polynomial lift, then extend ambient jets
along phase only. Check immersion, coefficient growth on shrinking
charts and the entire recursive cost before inferring state prediction.

**Result.** [R16a §§1–5](research/R16a.md) proves (P) on paper at
full Poisson rank, including five frequencies with nonzero centered
spin. Density gives constant ranks and translation fibers. The
conserved rows give linear growth on a fixed complex phase strip.
The polynomial field is damped in all 21 coordinates after centering,
with the graph and center rows included. A shrinking real normal
tube suffices. Unlike the supplied-data constructions above, the
bounded polynomials are existence witnesses for [R16](research/R16.md).
§§6–7 audit the recursion and finite test through signed rational
dates and all integer addresses. The finite complex alternative of
date metric §4 works too: charge inverse strip width in the chart
degrees and log heights. With larger guard budgets even that strip
bound alone suffices, without the original real-growth assumption.
This does not obtain the strip from real growth, nor assume just
[R14b](research/R14b.md)'s distance torus or one wide direction.
[Lean](ThreeBody/TorusBlocks.lean) checks the rank implication,
transport, graph, moving projection, fiber and gluing lemmas. The
analytic construction and cost theorem are paper proofs for review.

## TB-61 · Learning blocks from their starts

**Before implementation, 17 December 2026.** For one bounded,
separated rational launch, can bit-addressed products certify the
whole state through `2^m` in work polynomial in `m+p`? Start with
uniform polynomial forward variation on the constrained directions.

- [Oseledets, Thms 2.1–2.2 and §§3–4](https://users.math.msu.edu/users/iwenmark/Teaching/CMSE890/TENSOR_oseledets2011.pdf)
  ([DOI](https://doi.org/10.1137/090752286)) relates train widths to
  unfolding ranks, gives Frobenius error control and arithmetic on
  supplied tensors. TT-SVD on a table would already cost the horizon.
  [Dolgov §3.4, Alg. 1](https://arxiv.org/abs/1403.8085) and
  [`tamen.m`](https://github.com/dolgov/tamen/blob/2179572837184fad0d1dfbb7f4837c011142e7e7/tamen.m)
  solve space-time systems by alternating sweeps with adaptive time
  splitting. Neither sweep counts nor the number of time slabs come
  with our bit bound. [Dolgov–Khoromskij](https://doi.org/10.1137/120864210)
  also quantize time globally for parabolic problems; their structured
  potential/solution estimates do not cover this nonlinear IVP.
- [Williams–Kevrekidis–Rowley §§2–3](https://arxiv.org/abs/1408.4408)
  use observables and snapshot pairs to estimate a Koopman operator.
  [Awerbuch–Kleinberg Prop. 2.5, Fig. 2](https://www.cs.cornell.edu/courses/cs683/2007sp/papers/OLSP.pdf)
  exchange columns to get bounded interpolation weights using a linear
  optimization oracle. Use that determinant argument online instead:
  small dummy columns, split only on an actual large coordinate,
  recursively build the new label. No global optimizer or trajectory
  data. [Mathlib `det_updateCol_sum`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L461-L467)
  is the exact exchange identity.
- [ReturnPrefix `Fixed.fromPrefix`](ThreeBody/ReturnPrefix.lean) needs
  a fixed substitution, context accuracy and prefix data; [R11](research/R11.md)
  uses clustered spectra. [R14 §2](paper/date-metric.pdf) damps the
  complement of invariant variations but gives no bit ranks. The
  [pin's spatial series](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  gives exact evaluation and a disk tail, not short time products.
  [Draft AJ](foundation/three-body-lean/docs/drafts/fixed_orbit.md)
  permits arbitrary E records at integer multiples of a fixed spacing
  via a computable **real** velocity. Neither rationality nor polynomial
  tangent growth is provided.
- [Lindsey Prop. 2 and §4](https://arxiv.org/abs/2311.12554v3)
  control interpolation from smoothness on a fixed interval with
  function values available. Rescaling a growing horizon can lose
  that control. Test the variation-only inference on a rational
  polynomial oscillator with decreasing frequency: frequencies on
  aligned blocks may span many orthogonal rows even at fixed error.
  This tests the proof strategy only, outside Newtonian mechanics.

**Decision.** Check the lifted residual, joins and a paired-address
backward Green kernel by exact square contractions. Integrate the
error against the trial kernel up to first exit. Try to build both
arrays by determinant exchanges on monomials of the rounded block
start. Need quantitative polynomial approximation of the forward
maps on thin tubes about the actual starts; test whether growth alone
pays for that, including the derivative needed for the kernel.

**Result.** [R16 §§1–6](research/R16.md) gives a conditional
launch-only constructor, not just a test of supplied ranks. Approximate
each duration map on the union of thin balls at mesh starts by one
polynomial of affordable degree and log height. Its existence suffices:
finite differences cover the transports; only the feature rows are
computed. A determinant exchange pays for each recursive split and
only split blocks enter the dictionary. This avoids both the snapshot
assumption and optimization over future starts. The kernel branches
into two single-address products only once. The finite check repairs
source joins and charges the full pair count. Unlike the exact
[PaperLib transport](research/proof-reuse.md), a trial row can have
a residual. [Lean](ThreeBody/BitBlocks.lean) checks the contraction,
exchange, prediction error and first-exit inequalities; construction
and costs are paper arguments.

The common polynomial bound remains open for the stated Newtonian
class. [§7](research/R16.md#7-why-a-proof-using-only-polynomial-variation-cannot-work)
forces width `Ω(T^(1/4))` at fixed tolerance in a bounded polynomial
ODE with linear variation growth. [§8](research/R16.md#8-what-the-pinned-real-velocity-construction-would-imply)
obtains an exponential split conditional on AJ with real velocity via
Hadamard signs. Neither obstruction has both required hypotheses.

## TB-56 · A date-dependent quadratic form

**Before implementation, 17 December 2026.** Can one certify a
recurrent launch without finding invariant columns or normal
frequencies, if the remaining variations grow polynomially? This
is the oscillatory alternative to the R13 hyperbolic case. The
Euler control motivates the question; its finite data are not a
hypothesis or evidence about long-time growth in general.

- [Bochi–Navas Thm 1.1](https://arxiv.org/abs/1301.5464) get
  adapted continuous norms for uniform subexponential growth and
  note the distortion issue. [Giesl Thm 3.1](https://arxiv.org/abs/1808.02691)
  represents a contraction metric by integrating a projected
  variational flow for an exponentially stable periodic orbit.
  [Zhao et al. Thm 1](https://arxiv.org/abs/2109.04453) and
  [code](https://github.com/boranzhao/robust_ccm_tube/tree/f28723f44773d71ddffaf5e46381cd7476811d43)
  synthesize feedback and tubes via metric inequalities. Our flow is
  fixed, possibly shearing, and the horizon is binary. Need analytic
  width, size and a launch-only way to compute a form, not just
  existence. [Fourier validation Thm 3.4](https://arxiv.org/abs/2403.18566)
  validates a nearby hyperbolic torus for a prescribed skew product;
  here the unknown frequency and initial point must agree together.
- [Avila–Jitomirskaya Thm 6.3](https://arxiv.org/abs/0805.1761)
  gives a real polynomial bound for a class of Schrödinger cocycles.
  [Avila](https://arxiv.org/abs/1006.0704) distinguishes subcriticality
  and almost reducibility. Neither definition alone is a polynomial
  strip estimate. Compare the adjacent resonance scales and strip
  losses in [Ge–You–Zhou v2 Prop. 3.2, (3.4)–(3.9), Prop. 6.1](https://arxiv.org/abs/2407.05490v2).
  Check what those quantitative bounds would buy for a two-dimensional
  section return with determinant one, without assuming such a
  normal form for Newtonian tori.
- [Pin BJ](foundation/three-body-lean/docs/drafts/polynomial_collapse.md)
  prices convex matrix tests for a different boundary problem.
  [Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/PosDef.lean)
  has positive forms. Compare
  [the observable Lyapunov proof](https://github.com/SHENMR-web/mo-487334-lean-proof/blob/85735fd9a93938f795e3cf710029781aac8f979d/proofs/mo-487334.lean)
  `lyapunov_psd` for a constant decaying system. Checked the two
  software projects and flyryan `421224c2` including branches, issues,
  PRs and visible forks.

**Decision.** On an R12 cofactor branch add `−κGᵀG` to the
variational equation only, to damp the complement of `ker G`.
For the proof form a discounted Gram integral with discount of
order `1/(1+|T|)` and bound it on a phase strip. Recover it by
a rectangular Fourier solve, checking positivity at one phase
and a strict differential inequality everywhere. Use recurrence
to transfer positivity and exact identities to bound the price of
the artificial term on the nonlinear error. Compare real-only and
complex growth carefully. No simulations.

**Second construction before implementation.** The discounted
equation fixes its right side unnecessarily. If some analytic
subquotients preserve a positive form, their complex propagators
need not be small. Search the inequalities instead, adapting the
rational rounded ellipsoids in [pin BJ, separation and precision](foundation/three-body-lean/docs/drafts/polynomial_collapse.md)
and [Basu Thm 2.27](https://arxiv.org/abs/1409.1534). Separate at
an individual phase and real unit vector, using a fixed slack gap
so only polynomial bits of the witness are needed. Quantify the
obstruction by the closest convex combination of the coefficient
rows to zero. Also compare [Ge–You–Zhou v2 Prop. 3.1](https://arxiv.org/abs/2407.05490v2)
for the cost of a single resonance step. No inference of a Newtonian
normal form from their Schrödinger examples.

**Result for review.** [Date metric](paper/date-metric.pdf) §§2–4
separate two costs. A real polynomial growth bound on the constrained
variations suffices for the pinned left estimate. Finite analytic
strip control gives a cheap discounted Gram witness and an independent
linear solve for it. Unlike the stable periodic-orbit result above,
only the artificial complement is made contracting. Positivity at one
trial phase propagates by periodic return in the proof. The verifier
requires no growth promise.

Sections 5–7 give an alternative via separation of a convex hull
of coefficient rows. This adapts BJ's coefficient-space search to
phase and direction cuts with fixed slack. Analytic isometric
quotients suffice, even without a known frame. Section 8 uses
explicit adjacent-scale bounds of the type in Ge–You–Zhou, not
qualitative almost reducibility. Neither those bounds nor the
existence of a qualifying higher-rank rational torus are inferred
from the Euler control. [R14](research/R14.md) asks whether real
growth alone forces affordable rows; the expanding case of R13
is separate. [Lean](ThreeBody/DateMetric.lean) checks seven components.

## TB-56 · Finite check of the Euler separation mechanism

**Protocol before running, 17 December 2026.** The requested supporting
simulation tests [launch relations §§6–7](paper/launch-rows.pdf)
and [restartable tubes §9](paper/restart-tube.pdf). In the compact
massive problem, does one linear return predict when exact same-level
perturbations reach a fixed vertical size in the nonlinear equations?

- Re-read [Hu et al. (7.9)–(7.12), §7.4](https://arxiv.org/abs/2308.00338)
  and [Misquero](https://www.ugr.es/~ecuadif/files/ResonanceMisquero.pdf):
  use the negative-hyperbolic band, not a general inference from
  eccentricity. [Santos (1)–(6)](https://arxiv.org/abs/2501.03517)
  supplies the physical embedding. The [pin AA](foundation/three-body-lean/docs/drafts/fast_forecast.md)
  treats oracle accuracy; [Lean](ThreeBody/LaunchRows.lean) checks
  the conic and cone implications, not a numerical return.
- Rechecked flyryan HEAD `421224c2` and the [software comparison](#tb-56--exact-launch-relations-versus-rounded-windows)
  below. The cited C++ model prescribes Kepler primaries, whereas
  here every mass responds. Compare the Python force sum and local
  `cmd/keplercert` rational bounds. Use separate equations for the
  two checks: rationalize (7.12) by quadrant half-angles, bound each
  polynomial transfer by its exact defect, and independently evolve
  all three bodies in Cartesian coordinates for a finite comparison.

**Limits and rejection criteria.** Fix eccentricity 4/5 and launch
at true anomaly π/2. Screen only β=b/1000, b=40,…,320, minimizing
one-turn trace (1024 RK4 steps). Require an exact-arithmetic trace
upper bound below −2 and nonzero upper-right entry for the winner;
use the smallest absolute screened trace as an elliptic comparison,
requiring a trace enclosure inside (−2,2). Stop if either fails.
Use only the launch conic `s=2^−n`, n=16,24,…,64. Compare at integer
reference periods, measuring `hypot(z/k,ż)` with `k=1/β`. Stop each
trajectory on first reaching 0.001 or at 512 periods, RK4 with
16384 and 32768 steps/period. Reject agreement if a hyperbolic
crossing is missing or differs from the linear prediction by more
than one period, if step halving changes its period, if the endpoint
vertical vector differs from linear by over 1%, or if normalized
energy or spin drifts by over 10^−7. Run the elliptic control only
at n=16 through the longest observed horizon; a crossing or excessive
drift also fails the check. No parameter retries. This tests a local
mechanism, not the full-ideal hypothesis or direct evaluation cost.

**Failed run and correction, before replay.** The [first output](cmd/eulercheck/failed-fma.txt)
fails even the elliptic control at the coarse step. An independent
force test on mirrored positions `(±1,±1/2,0)` exposed a nonzero
in-plane acceleration of the axial body, about `−7.07e−18` in x.
The arm64 build used FMADDD: one opposing contribution was rounded
before subtraction and the other was not. [Go specification](https://go.dev/ref/spec#Floating-point_operators)
allows this and specifies how to require product rounding. Repeat
the identical protocol **once** with both products explicitly rounded
and check symmetry throughout. Preserve both outputs; no extension
of the horizon. The trace already predicts that the two smallest
perturbations will miss the cutoff. Keep those as failures to
demonstrate crossing even if their terminal vectors agree.

**Result.** The [integer calculation and Cartesian replay](cmd/eulercheck/README.md)
instantiate the negative-hyperbolic return of Hu et al. at
`β=59/500`, `e=4/5`, including transversality of the specified speed
perturbation. This is an explicit instance of the existing mechanism.
Both step sizes and the linear return agree on all five observed
crossing periods: 75, 176, 277, 378, 479. The two smallest launches
did not cross by 512, so the all-seven criterion failed. The elliptic
control stayed below threshold. [Raw results](cmd/eulercheck/results.txt).
No further runs. The exact ellipse has Kepler identities; it does
not witness the full-ideal hypothesis of R13.

## TB-56 · A surviving hyperbolic pair

**Before implementation, 17 December 2026.** In R12, can the
rectangular Fourier solve still find the orbit when the residual
bundle has one contracting and one expanding line? Can the result
be checked by a polynomial-size tube valid on restarting from any
admitted state at any intermediate time?

- [Fontich–de la Llave–Sire §8.6, Prop. 8.18](https://arxiv.org/abs/0903.0311)
  solve the two hyperbolic equations by opposite time directions.
  Use this on R12's quotient over a *proof-only* interval. Need a
  pinned left estimate, not a nearby torus theorem. Separately,
  [Majumdar–Ahmadi–Tedrake (6)](https://arxiv.org/abs/1210.0888)
  specifies restart invariance for funnels. Their controllers and
  sampled relaxations are not part of our autonomous prediction model.
  Compare [OnlinePlanning](https://github.com/psiorx/OnlinePlanning/blob/2013e2ff5c42bbb4a0ee328a256bb9cdbbcdc00c/FunnelLibrary/sampledFiniteTimeReach.m)
  and [PRoTECT](https://github.com/Kiguli/PRoTECT/blob/149298f5982e29fb02b6a75d441e8ed9e42a31d3/src/functions/ct_DS.py)
  on polynomial barriers. Rechecked those repos and flyryan `421224c2`
  including branches, issues, PRs and visible forks.
- [Gabrielov Thm 3](https://arxiv.org/abs/math/9702229),
  [Binyamini Cor. 1](https://arxiv.org/abs/1406.1858) and
  [Lemma 5](https://arxiv.org/abs/1510.00120) bound finite contact
  order by a polynomial in degree at fixed dimension, even in the
  presence of identities. A local estimate suffices; compare
  [Binyamini–Salant](https://arxiv.org/abs/2609.24148) on global
  zero counting under additional hypotheses. [Basu Thm 2.27](https://arxiv.org/abs/1409.1534)
  prices fixed-variable elimination. Use algebraic Taylor coefficients
  to turn finite order into a common sign margin at one early date.
- [Pin, observation order](foundation/three-body-lean/docs/drafts/finite_observation_order.md)
  uses analytic prime kernels and separants. Compare [Stacks 056V](https://stacks.math.columbia.edu/tag/056V)
  for generic smoothness over a field, and Mathlib `Analysis/Analytic/Order`
  for local order. The pin's [AA](foundation/three-body-lean/docs/drafts/fast_forecast.md)
  uses an unstable branch for input precision. [Hu et al. Thm 2.9(ii)](https://arxiv.org/abs/2308.00338)
  gives the R11 compact Euler example. Neither alone addresses a
  certificate built with access to the exact fractions.

**Decision.** Treat exact atoms separately. Project the joint
algebraic closure with trial clock circles to the physical closure.
Lift a backward-asymptotic perturbation near recurrent regular points,
then transport the phase error isometrically. This should preserve
even resonant identities. Compare the resulting sign margin with
exponential separation for restartable tubes, including those of
empty interior. Also check the relative-interior version on the
known Euler launch. Distinguish a good search branch from recognizing
it. No experiments or novelty claim.

**Result for review.** [Restartable tubes](paper/restart-tube.pdf)
§§2–4 combine two-sided hyperbolic control with the secular variation
of R9. The search is eventually correct for each qualifying fixed
launch. The selection step is [Gold's identification by enumeration,
§7](https://www.jeffreyheinz.net/classes/25F/materials/Gold--1967--LanguageIdentificationInTheLimit.pdf):
earlier incorrect branches eventually fail a checkpoint. It gives
no computable stopping certificate in this argument.

Sections 5–8 show a power-of-time lower bound on the specified
polynomial/harmonic restart format if an expanding direction survives
in the full algebraic closure with the stated splitting. In contrast
to AA's oracle bound, even exact input is allowed. We have no rational
Newtonian witness for that full hypothesis. Section 9 applies the
relative-interior variant on the actual R11 Euler family, where thin
tubes do succeed. Neither bound proves hardness of state evaluation.

Sections 10–11 revisit [Figueras–Haro, Prop. 2.9](https://arxiv.org/abs/2304.10205).
Extra neutral columns can complete an isotropic frame, as in
automatic reducibility. Here the frame is unknown. Solve for the
entire analytic constrained kernel using a subset of point rows,
then select a maximal isotropic subspace. This gives a finite check
under a different hypothesis from the hyperbolic case.
[Lean](ThreeBody/RestartTube.lean) checks seven components.
[R13](research/R13.md) asks how to certify a branch without granting
arbitrary restarts.

## TB-56 · Exact launch relations versus rounded windows

**Before implementation, 17 December 2026.** Can a finite calculation
certify the predicted state in the presence of transverse instability?
Compare two inputs: bounded-error R11 data versus explicit rationals.

- [Chesley, (4)–(6)](https://doi.org/10.1017/S025292110007264X)
  gives the bounded region for the massive isosceles system (see also
  his 1998 thesis cited there). [Santos, (1)–(6)](https://arxiv.org/abs/2501.03517)
  gives the spatial equations. [Misquero, Thm 1 and (14)](https://www.ugr.es/~ecuadif/files/ResonanceMisquero.pdf)
  identifies open negative-hyperbolic intervals in the linear equation.
  Crucially, [Hu–Liu–Ou–Salomão–Yu, (1.2), Thm 2.9(ii), §7.4](https://arxiv.org/abs/2308.00338)
  already put hyperbolicity **inside the compact region**. Use this
  directly. Compare [recent work on the same energy surfaces](https://arxiv.org/abs/2602.24025).
- The [pin AA, final argument](foundation/three-body-lean/docs/drafts/fast_forecast.md)
  already obstructs low-precision launch oracles via a circular Euler
  orbit and a real unstable branch through a finite horizon.
  [Vasiliev–Pavlov](https://arxiv.org/abs/1704.08762) use restricted
  Sitnikov motion and oracle inputs. [Viswanath–Liang–Serkh](https://doi.org/10.1137/110824772)
  treat prediction from history and entropy. Here require rational
  alternatives on the very same compact energy and spin level, and
  allow noisy queries even to integrals extending to infinity.
- For a stronger test of the promise itself compare
  [Avdonin–Ivanov, (4) and Thm 2](https://arxiv.org/abs/math/0103160)
  and [the weakened-gap Ingham–Beurling theorem, §3](https://arxiv.org/abs/0903.3361).
  Use exponential divided differences and a smooth Gram bound uniform
  over **varying finite** spectra after rescaling by the date. Compare
  early and late squared integrals without recovering any line.
- [Boreale, §4, Thm 1 and Cor. 2](https://arxiv.org/abs/1708.05377)
  recovers all polynomial identities in each template and eventually
  the whole ideal, without a given sufficient degree. [Platzer–Tan,
  §4.2](https://arxiv.org/abs/1802.01226) give the vectorial differential
  invariant rule. Use the polynomial reciprocal-length lift but take
  gradients on the physical graph. [Figueras–Haro, Prop. 2.9](https://arxiv.org/abs/2304.10205)
  use automatic reducibility; [whiskered KAM](https://arxiv.org/abs/0903.0311)
  establishes nearby tori. Neither result on its own pins the specified
  launch or gives the desired finite-date bit bound.
- Rechecked flyryan `421224c2`, branches, issues, PRs and visible fork.
  Compared [TuriMath's statement](https://github.com/TuriMath/floquet-theorem/blob/c7f3fe7ed669c031463f6bd1901c7b4a1579b139/Theorems/FloquetTheorem/A.lean)
  on periodic linear systems, Mathlib `RingTheory/Polynomial/Basic`
  on Noetherianity, [KeYmaera X / Pegasus](https://github.com/LS-Lab/KeYmaeraX-release/blob/2753f99b53cea5f946386998a39faded05ede677/keymaerax-core/src/main/resources/Pegasus/Primitives/LZZ.m)
  on Lie derivatives, and [Sitnikov simulation](https://github.com/IlgamF/Sitnikov_problem/blob/8d84d5484473f5d07de071ff99dc128d95f3e1ca/model.py)
  and [section code](https://github.com/AlejandraTM/HamiltonianDynamicalSystems-SitnikovProblem/blob/b3e0631ac6928caa2d316bd81a16475be5188bd8/Cods/RungeKutta.cpp).
  Checked branches, issues, PRs and visible forks (first 100 per list).
  These provide components or simulations, not the two input comparisons.

**Decision.** Perturb radial and vertical velocities on a rational
energy conic. Prove finite nonlinear separation and gamma-tail bounds.
For exact input test whether the torus tangent is maximal isotropic
inside the kernel of the launch identities. Combine their gradients
with the symplectic tangent rows, add the identities to R9's rectangular
solve and bound the phase drift directly. The intended certificate
checks a finite date, not infinite quasiperiodicity. No experiment or
priority inference.

**Result for review.** [Launch relations](paper/launch-rows.pdf)
§§2–5 use the differential invariant rule for exact input, with a
launch-specific Poisson rank test. On an analytic immersed torus
with subexponential divisor loss, rank `12−2d` suffices to certify
the state independently of transverse instability. The proof controls
the prescribed launch by a finite-date inequality rather than by
existence of a nearby torus. [R12](research/R12.md) asks about the
directions left over when the rank is smaller.

Sections 6–8 use the existing compact hyperbolicity theorem, not a
new stability calculation. A rational energy conic and return cone
give rational alternatives with the same masses, initial positions,
energy and spin on a common compact ordinary level. Unlike the AA
launch-oracle argument, even noisy infinite gamma integrals of bounded
order and inverse rate can hide departure. The divided-difference
inequality gives a separate obstruction on the true signals:
`W ≥ c_b T` at error `1/T` even without bounds on frequency size
or total amplitude. The launches vary; this does not obstruct reading
the exact rationals or prove fixed-launch hardness. [Lean](ThreeBody/LaunchRows.lean)
checks seven components. The global results remain paper arguments.

## TB-56 · Contractions before spectral extrapolation

**Before implementation, 17 December 2026.** Can the R10 contractions
be made *inside the launch series*, then evaluated without the R9
assumption about growth of nearby orbits? In particular, can we avoid
recovering the individual frequencies of a nearly resonant cluster?

- Rechecked flyryan `421224c2`, branches, issues, PRs and visible fork.
  The pin's [BA](foundation/three-body-lean/docs/drafts/zero_momentum_words.md)
  uses returns up to rotation in an existence problem. It does not
  recognize such a return from a specified rational launch. Compare
  [LeanPool ActionPoisson](https://github.com/LeanPool/lean-pool/blob/b272996dbfa17da5df40e600a380972882730250/LeanPool/PoincareThreeBody/ActionPoisson.lean)
  for canonical pairings and [LaunchVariation](ThreeBody/LaunchVariation.lean)
  for tangent pairings. Poisson invariance and iterated Leibniz are
  classical. [Biscani–Izzo](https://arxiv.org/abs/2105.00800) and
  [heyoka nbody](https://github.com/bluescarni/heyoka/blob/5aefa82e08c495c28d1c378b549b4e71889c1bbd/src/model/nbody.cpp)
  concern Taylor integration. Use the one-sided [coefficient cells](paper/capped-date.pdf)
  instead, now with a boundary functional.
- [Laskar, Thms 1–2](https://arxiv.org/abs/math/0305364),
  [Luque–Villanueva, Remark 2.3 and Prop. 2.4](https://doi.org/10.1016/j.physd.2022.133344),
  [Tong–Li, Cor. 3.5](https://arxiv.org/abs/2205.09496) and
  [Daubechies–Lu–Wu](https://arxiv.org/abs/0912.2437) compare windowed
  recovery, refinement from a sample, averaging and reassignment.
  Rechecked NAFFlib branches, issues/PRs and visible forks;
  [Prony.jl](https://github.com/IlianPihlajamaa/PronyMethod.jl/blob/2a132488dffee18f9db43313f8881a6725b8510e/src/Prony.jl)
  fits exponential bases on an equidistant sample. Here neither a
  signal sample nor an initial line estimate is given.
- [Batenkov et al., Def. 3.1 and Thm 3.2](https://arxiv.org/abs/1809.00658)
  bound Fourier matrix conditioning with an intra-cluster separation.
  [Batenkov–Yomdin](https://arxiv.org/abs/1306.1097) use decimated
  samples for Prony inversion. We need only one smooth functional of
  the local measure, not node recovery. [Basu, Thm 2.27](https://arxiv.org/abs/1409.1534)
  prices real quantifier elimination at fixed dimension and degree.

**Decision.** Use gamma windows of consecutive orders to get local
rational moments. Absorb the common power into unknown complex weights.
Find any bounded feasible list by fixed-size polynomial tests.
Interpolate the requested date times a smooth partition on the union
of true and candidate nodes. Divided differences should charge date
length times cluster size, without inverse internal gaps. Derive the
spectral assumptions for relative returns and compare with R9; keep the
cost of establishing an infinite-tail promise distinct from checking
the finite calculation. No inference of novelty from the search.

**Result, for review.** [Cluster window](paper/cluster-window.pdf)
§2 moves each bracket inside the ordinary Lie series. Sections 3–7
derive a polynomial cost under quantitative compactness and spectral
bounds. For `d=2b−1` the local date loss has power `d`, independent of
within-cluster gaps; finite differences show this power is necessary
for these moments at fixed window order. This is not a lower bound
on Newtonian prediction. The filter integrals are absolutely convergent
boundary sums in a one-sided launch disk. The auxiliary coefficients
encode window information even though no trajectory samples are used.
[Lean](ThreeBody/ClusterWindow.lean) checks iterated contraction,
off-window suppression and the moment test under Newton coefficient
bounds. The analytic estimates and cost are paper arguments.

In §8 relative returns with a promised period upper bound require
at most nine local lines, without knowing the actual period or angle.
Analytic Diophantine tori with quantitative bounds allow arbitrary
transverse growth. In contrast to the R9 finite-date verifier, a fit
here cannot certify the tail promise. That missing step is
[R11](research/R11.md).

## TB-56 · Recovering the frequencies through a prescribed point

**Before implementation, 17 December 2026.** Can a finite calculation
from the launch certify the state and its derivatives on a bounded
quasiperiodic orbit, without even sampling a short trajectory? The
frequency, embedding, torsion and a truncation schedule are not inputs.

- Rechecked flyryan HEAD `421224c2`, branches, issues, PRs and visible
  fork. The pin's [AA, last section](foundation/three-body-lean/docs/drafts/fast_forecast.md)
  derives Euler's growing shape mode for a sensitivity argument;
  compare [Zhou–Long](https://arxiv.org/abs/1510.06822). Check its
  projection on the **single** R1 observable with fixed rational data.
  The [lift](foundation/EscapeLift.lean) needs transport from launch.
  Compare [Xiao–Chang–Niu, §§I–II](https://arxiv.org/pdf/0907.2021)
  on phase, curvature and cutting the torus.
- [Luque–Villanueva, §§2–4](https://web.mat.upc.edu/jordi.villanueva/publications/freqanal.pdf)
  extract and refine frequencies from iterates. [Tong–Li, Cor. 3.5](https://arxiv.org/abs/2205.09496)
  give stretched exponential convergence for weighted averages.
  [Ruth–Kulik–Burby](https://arxiv.org/abs/2505.08715) start without a
  guess but use a trajectory, lattice recovery and least squares.
  [NAFFlib](https://github.com/xsuite/nafflib/blob/9421088e4ab30f31759043556407510514096ea9/nafflib/naff.py)
  windows a sample and refines an FFT estimate. No samples are supplied
  here. [Fourier Methods for CAPS](https://github.com/esandivi9/Fourier-Methods-for-CAPS-of-Invariant-Tori)
  validates a fiberwise hyperbolic skew product.
- [Figueras–Haro, Prop. 2.9 and Thm 2.18](https://arxiv.org/abs/2304.10205)
  give automatic triangularization and an a posteriori theorem with
  commuting integrals. Their [planar application, §§2–3](https://arxiv.org/abs/2403.10152)
  continues and refines prescribed frequencies. Rechecked KAM-dev
  `b6af80d7`, branches, issues, PRs and public forks.
  [G1](https://github.com/scottnarmstrong/KAM-dev/blob/b6af80d73f92877f6320683c2a85987b5d765b6b/KAM/Frozen/Theorems/AposterioriKam.lean)
  fixes frequency; [8](https://github.com/scottnarmstrong/KAM-dev/issues/8)
  and [9](https://github.com/scottnarmstrong/KAM-dev/issues/9) distinguish
  numerical confinement and spectral support from proof. Even an exact
  nearby torus need not contain the specified point.

**Decision.** Pin phase zero to launch and free the frequency. Bound
the *left* inverse on finite sections by separation on a proof-only
time interval; try dyadic seeds and refine by rectangular least squares.
Independently verify finite-time errors via the symplectic adjoint.
In twelve centered dimensions test rank five using the two transverse
rotations as a symplectic plane. For R6 use a polygon in the universal
cover, so no global section is assumed. Separate existence of an
efficient solver on such tori from exhibiting rational points on them.

**Recheck and R1 consequence.** [Pinned torus](paper/pinned-torus.pdf)
§§1–8 use only subexponential divisor loss and do not require a twist
inverse. The proof-only interval controls the rectangular Jacobian;
the finite-date residual, not a guessed Diophantine constant or an
empirical fit, certifies an answer. The rank-five condition concerns
an exact immersion through this launch. No rational example of such
rank is established. [Lean](ThreeBody/PinnedTorus.lean) checks components
of the left bound and the nonlinear first-exit test. Section 9 applies
AA's instability to explicit derivative **output** on one fixed rational
launch rather than precision in varying inputs.

**Before changing the decoder interface.** Reuse the TB-55
[moment comparison](#tb-55--one-distance-as-a-function-of-launch):
Nara–Ando, El Badia–Ha-Duong, Mathlib Vandermonde, the pin and
[SourceMoments](ThreeBody/SourceMoments.lean). Their inversion step
does not supply small launch partials. Keep canonical bracket values
and differentiate the *whole* symmetric mass tag `Σ(M−m₂)x` at a
tie. Its identity `(m₁−m₂)x₁` kills the potentially large derivative
of the moving node. Compare the resulting output cost with the state
itself; leave construction without prior state information open.

**Result.** [§10](paper/pinned-torus.pdf) prices the contracted list
in both directions with guard bits logarithmic in endpoint size and
inverse separation, at fixed launch. The tag is requested only after
certifying the projection. This is an equivalence, not an independent
algorithm. `PinnedTorus.tag` checks differentiation after factorization;
`growing` and `two_dates` check the algebra of the separate §9 barrier.

## TB-56 · One solve over the turn indices

**Question before implementation, 17 December 2026.** Can a single
coefficient equation, without fitted cycle samples or a chain of block
initial conditions, supply the fixed-date jet in [R7](research/R7.md)?
Can the same argument cover the chart and meter needed by R6 even
without a uniform inner clearance?

- Rechecked flyryan `421224c2`, branches, issues, PRs and visible fork.
  The pin's [AA9–13](foundation/three-body-lean/docs/drafts/fast_forecast.md)
  already gives the spatial oscillator, a uniform complex one-turn
  bound and geometric Newton tails. It actually computes first cycles
  for differences and carries states between long steps.
  [AL3](foundation/three-body-lean/docs/drafts/intrinsic_length.md)
  already prices physical positions and extrema in escaping systems.
  [OrbitPrediction](foundation/three-body-lean/ThreeBody/SpaceFlyoutCoulombOrbitPrediction.lean)
  gives a limiting periodic displacement, including a radial case;
  it does not supply finite-date launch derivatives.
  [SpaceClifford](foundation/three-body-lean/ThreeBody/SpaceClifford.lean)
  and [EscapeLift](foundation/EscapeLift.lean) fix the gauge conventions.
- [Calvo et al., (18)–(19), (30)–(31)](https://beta.sanzserna.org/wp-content/uploads/2011/01/285_APNUM2512.pdf)
  normalize the Kepler period and use multirevolution maps.
  [Gelfreich–Vieiro, (1.1)–(1.4)](https://arxiv.org/pdf/1711.01983)
  interpolate actual iterates, distinguishing formal from analytic
  embedding. [High-order mapping, §5](https://doi.org/10.1007/s10569-018-9859-z)
  differentiates return times and reuses a local map within its accuracy
  domain. Compared [MCPI dissertation](https://hdl.handle.net/1969.1/155745)
  and rechecked [OrbitAR7](https://github.com/OrbitAR7/PicardChebyshevNRHO.jl/blob/cbd5bbdf857a6fc9d9c522b3a6249ffe0372863f/src/mcpi.jl)
  (main, no visible issues, PRs or forks): restricted, segmented,
  carrying state and multiplying transition matrices. Searched GitHub
  for multirevolution and stroboscopic averaging software.
- [Kwapisz, pp. 162–164](https://ftp.icm.edu.pl/packages/EMIS/journals/HOA/JAMSA/Volume4_2/164.pdf)
  uses weighted integral norms to contract Volterra maps. Here try
  discrete block RMS with geometric weights, so orthogonal projection
  is harmless and the weight loss costs logarithmically many bits.
  Aim for an analytic turn displacement of order `1/n` on a full
  neighborhood including the scaled jet. Use AA13 for approximation
  existence only, power sums for construction and an independent
  residual for acceptance. Check outer lift cancellation and the
  physical-clock inverse separately. No experiments or priority claim.

**Endpoint gap comparison.** Rechecked [Chazy 1922, p. 86](https://www.numdam.org/item/ASENS_1922_3_39__29_0.pdf#page=59)
on instantaneous perihelion, and the pin's
[linear escape tests](foundation/three-body-lean/docs/LongRange.md),
`Sixth.lower`, `Frame.eighth`, `Frame.rigid` and `Frame.recurring_iff`.
These give a lower floor of order `(1+t)^(-8)` on an ordinary
positive-speed escape with bounded pair: the alternatives with no
positive coefficient force repeated collisions. In contrast
[SlowPair](foundation/three-body-lean/docs/SlowPair.md) and
`SpaceFlyoutCoulombOrbitPrediction` give a timed displacement at
zero terminal speed with a cusp error. That error does not bound the
true gap below. Searched for parabolic–elliptic minimum separation,
radial limits, angular momentum and collision estimates. Restricted
parabolic escape assumes a different inner dynamics. Try the exact
tidal torque, the eccentricity vector and conservation of total spin:
the first outer direction correction is of order `t^(-1/3)` and the
mass correction of order `t^(-2/3)` in the normalized torque, unlike
the coinciding orders in linear escape. Check symmetry by an integral
inequality on the remaining defect.

**Result, for review.** [Turn index](paper/turn-index.pdf) gives a
simultaneous polynomial coefficient solve with a separate unprojected
residual. On each of the two escaping-binary classes this prices the
state and order-seven jet in polynomial work in date length and
precision for a fixed rational launch. A turn history is compressed,
not eliminated. The outer root's larger partial variation cancels to
first order on a full turn. Removing the singular momentum term and
canceling the inner gap in the meter gives all 26 R6 entries to arbitrary
precision for nonzero spin. The [Lean components](ThreeBody/TurnIndex.lean)
check error budgets, the residual implication and two algebraic
cancellations. The analytic and bit bounds are paper arguments.

For slow escape the exact difference of inverse cubes factors through
`2 e·x + (β−α) r²/ρ`. Integrate the first surviving directed torque,
using the virial integral on `[t,2t]`; if no term survives, a tail
contraction forces radial motion, incompatible with an ordinary ray.
This gives `r ≥ c(1+t)^(-10/3)` (not a sharpness claim). The pin's
[BE draft](foundation/three-body-lean/docs/drafts/prediction.md) already
charges inverse gap only at velocity readouts, but also charges regularized
elapsed time. The remaining question is the gap's bit length at rational
dates on bounded and oscillatory ordinary futures. Energy controls
the output size directly; the upper estimate for one orbit is separate
from varying-input hardness.

## TB-56 · A coefficient formula at the requested date

**Question before implementation, 17 December 2026.** Can the
logarithmic scaling below be used *without* marching in logarithmic
time, even for launch derivatives and a finite ordinary arc? A bounded
polynomial IVP gives a bit bound by [TB-21](#a-published-bound-that-changes-the-baseline).
That theorem allows continuation through intermediate states. The
[R4 proof](paper/coefficient-blocks.pdf) uses only coefficient cells
but assumes a global strip. The rescaled physical solution need not
exist beyond the requested date.

* Rechecked the [R4 comparison](#tb-56--compressed-nonlinear-coefficient-blocks),
  [TB-26 residual methods](#tb-26--certifying-the-rounded-power-log-formula)
  and [TB-39](archive/PRIOR_WORK.md#tb-39--one-residual-certificate-for-a-signed-interval).
  [A posteriori Chebyshev validation](https://doi.org/10.1145/3208976.3209000)
  treats linear problems with work tied to degree; [nonlinear
  validation by domain decomposition](https://doi.org/10.3934/jcd.2021015)
  uses subintervals and a fixed-point test. Rechecked
  [segmented MCPI](https://github.com/OrbitAR7/PicardChebyshevNRHO.jl/blob/cbd5bbdf857a6fc9d9c522b3a6249ffe0372863f/src/mcpi.jl)
  and its branches, issues, PRs and forks: restricted problem, carrying
  states between segments. Mathlib 4.36 `dist_le_of_approx_trajectories_ODE_of_mem`
  requires both paths in a common Lipschitz set; use a first-exit
  argument. None of these comparisons establishes novelty.
* **Decision.** Put a logistic cap just past the date, so a finite
  ordinary interval supplies an infinite forward ray in the new
  parameter. A one-sided logarithm then permits R4's two Cauchy
  estimates. Scale variations before forming a fixed truncated jet.
  Use binomial sums to check the low residual in coefficient norm and
  bound the high residual geometrically. The stability price should be
  polynomial in disk depth in *bits*, even if exponential in amplitude.
  Charge the size of the scaled orbit, including reciprocal distances,
  as a condition parameter to be eliminated only where proved. No
  experiment. The global strip and the condition bound are for proving
  termination, not premises given to the checker.

**Result and comparison.** [R7, §§1–6](paper/capped-date.pdf) gives the
conditioned construction on paper. It solves for coefficient cells
without interior state probes, but still represents the arc. A derivative
loses the last low coefficient: test the residual below `N−1`, not
below `N`, and reject oversized cells before reuse. The first-exit
test and clock identities are [checked in Lean](ThreeBody/CappedDate.lean).
The bound charges the **value** of the largest scaled state and mass.
It is polynomial in date length and precision for each fixed complete
escape launch. As with the earlier polynomial-IVP baseline there is
no bound in input length alone over varying launches.

**Remaining obstruction.** The length of an edge's unit direction
survives every positive rescaling. Compare the pin's
`SpaceFlyoutCoulombSight.sight_deriv` (tangential projection for the
outer direction), [AA6–8](foundation/three-body-lean/docs/drafts/fast_forecast.md)
and [AL2–3](foundation/three-body-lean/docs/drafts/intrinsic_length.md).
AL already proposes a polynomial cost for escaping systems with a
surviving binary via the outer size integral, for positions and extrema.
Its use of multirevolution steps is consistent with the scalar-scaling
obstruction. [R7](research/R7.md) isolates the additional demand for
a coefficient certificate with a full local launch jet.

## TB-56 · Which bits of one fixed prefix carry motion?

**R6 intake, 17 December 2026.** For one nonzero-spin launch with an
ordinary future, at what precision does writing a constant vector stop
being sufficient? How many bits actually suffice for fixed-accuracy
positions? Compare [R6 v1](https://github.com/stefan-ernst/three-body/blob/a6236430ecbd825fe1931634b4f7997e98458beb/research/R6.md),
which used a finite-horizon bound with a large precision multiplier.

- [Sundman, Mémoire (1913)](https://doi.org/10.1007/BF02422379) and
  [Chazy (1922), ch. V, §15, pp. 109–110](https://www.numdam.org/item/ASENS_1922_3_39__29_0.pdf#page=82):
  read the latter's statement of both algebraic launch bounds and
  discussion of their proofs. At nonzero angular momentum two distances
  are always at least a positive length; a body that far from both
  others has bounded speed in the center frame. This is stronger than
  excluding triple collision. Neither gives a minimum for the third
  distance. [Saari (1970)](https://doi.org/10.1007/BF01231138)
  reports at most two-thirds growth in oscillatory motion. The linear
  bound needed here can already be deduced from the two older estimates.
- In `flyryan/three-body-lean` at `dcfa48c4`, `SpatialVariance`,
  `SpatialGrowth` and `SpatialCeiling` convert the spectator bound to
  linear growth of squared raw phase size. `SpatialVirial`,
  `SpatialReserve`, `SpaceKinetic`, `SpatialMeter` and `SpaceMeterFlow`
  give rates in three different clocks. `SpatialHours` instead uses a
  worst-case local cubic inverse. The file `Sundman` treats necessary
  collapse conditions, not the two uniform bounds. Rechecked current
  upstream HEAD `421224c2`, branches, issues, PRs and visible forks.
- Compared [PaperLib's Levi-Civita correspondence](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Dynamics/NBody/LeviCivitaCorrespondence.lean)
  (planar restricted and Hill systems, a different integral clock) and
  [the WP6 checks](https://github.com/jacobrsullivan/3body/blob/5835f650ede6dd9bfc341e76103fbdfff0241e74/validation-external/wp6_dz_feas_qualification.py)
  (lift integrability and special collision certificates). Sampled
  branches, issues, PRs and forks of both projects. These checks do
  not give a coefficient access rule for the normalized spatial field.

**Decision before implementation.** Compare the meter with the
virial primitive `radial − 2 E t`. Multiplying the binding potential
by the edge product cancels the possible small divisor. Seek quartic
and eighth-power bounds, conditional in Lean on the classical data.
Then estimate the displacement in the R5 Hankel transform by initial
field speed. Test whether the raw prefix itself, using two roots and
the two clock entries, can provide positions at integer dates. Count
the precision needed to use only integer levels, including the error
of a physical-time mismatch near a close approach. No experiment.

**Follow-up comparison before extending the argument.** Checked the
[1913 primary text, §§28–31, pp. 165–172](https://zenodo.org/records/2440705/files/article.pdf#page=61):
the size floor gives the two larger distances in §29; §30 and (175)
bound the exterior speed when the remaining edge is small. The
[1929 Chazy paper, pp. 353–354](https://numdam.org/item/JMPA_1929_9_8__353_0.pdf)
explicitly allows a bounded pair at *any* energy. The
[2023 dissertation, Thm 1.1.1](https://doi.org/10.5821/dissertation-2117-402146)
recounts the seven classes. Use the pin's `SpaceFlyoutCoulombReadout`,
`Report`, `ThreeWays`, `Pace` (same prefix) and `SpaceFlyoutTwoReadings`
for precise rates including the negative-energy diameter envelope.
These are limit statements, not a finite classification algorithm.

For complete escape compare [Duignan et al., Thm 4.1](https://arxiv.org/pdf/1910.05871)
(hyperbolic, scattering parameters), the [TB-21 polynomial IVP bound](#a-published-bound-that-changes-the-baseline)
and [upstream AA](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/fast_forecast.md)
(physical positions, not the phases of the lifted series). Try all
edge exponents 2/3 and 1 in logarithmic time. A correct scaling keeps
the relative positions, velocities and reciprocal lengths bounded.
To obtain **all 26 entries**, transport each horizontal root from launch
by `Lt(root, edge velocity)/(2 distance)` and eliminate the common
momentum shift using `SpaceData`, `SpaceRadii`, `SpaceClifford` and
`SpaceSeparation`. Integrate a rescaled meter alongside them. This
would remove the completely escaping classes from R6 at arbitrary
precision. Count sequential log-time continuation as such: it would
prove a bit bound, not a nonsequential formula for R2.

**Result.** [§§7–10](paper/capped-date.pdf) establish this reduction
for complete escape and derive the seven pole rates. The true envelope
uses a virial integral, not minimum clearance. For the other four
classes a bounded shortest edge forces at least quintic meter growth.
Two observed roots and the two clock entries with leading precision
multiplier `2/5` and a logarithmic guard suffice for fixed-accuracy
positions. The contour displacement bound uses the actual field speed;
the clock, lift and pole files in `foundation/` cover the parts listed
in §10. The anonymous asymptotic constants are not advice to a decoder.
Prefix access on these four classes remains open.

## TB-56 · What does an unweighted prefix encode?

**Intake, 17 December 2026.** [R5](research/R5.md) requests signed
moments through a binary-encoded level. Can a single sum with order
zero already reveal the normalized state at that level? Does the
physical three-body hardness theorem apply to this different problem?

- [Flajolet–Odlyzko, Thm 1, (2.8)](https://algo.inria.fr/flajolet/Publications/FlOd90b.pdf)
  deforms a coefficient integral around a dominant singularity.
  [Schädle–López-Fernández–Lubich §3](https://arxiv.org/abs/math/0504461)
  use moving contours for sectorial convolution weights. Neither gives
  an inverse state map for a moving, bounded orbit. Compared the Lean
  [Darboux transfer theorem](https://github.com/xiangyazi24/AnalyticCombinatorics/blob/7a1157d76b30c95d646f2e908762702859fb83b8/AnalyticCombinatorics/Ch4/Analytic/TransferGeneral.lean)
  and [Hankel definition](https://github.com/RamanujanMachine/an-infinite-family-of-apery-like-recurrences-for-eulers-constant/blob/240f9d310289dcd96dddb9e060e9166b44066474/lean/ThisWork/ContourDefinitions.lean).
  [Johansson](https://arxiv.org/abs/1802.07942) and [FLINT](https://github.com/flintlib/flint/blob/47cfcea9a83321df209941d24016b7aef43c7440/src/acb_calc/integrate_gl_auto_deg.c)
  cover certified analytic quadrature. [Bournez et al., Thm 2](https://arxiv.org/abs/1202.4407)
  charge polynomial ODE evaluation by the **value** of elapsed time.
  This is useful for local corrections, not jumps to a binary date.
- Reviewed GitHub branches, issues, PRs and visible fork samples for
  those three software projects and flyryan. Compared
  [the pin](https://github.com/flyryan/three-body-lean/tree/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec),
  `SpatialBall`, `SpatialBallFlow`, `SpaceMajorField`, `SpaceComplexDisk`
  and `SpaceExplicit`. The real ball is invariant, including for seeds
  off the physical manifold. The published strip has scaled half-width
  one; to reach both slit banks we must justify a wider strip.
  [Horizon](foundation/three-body-lean/docs/Horizon.md), `SpatialProtection`,
  `SpatialHours` and `SpaceMeterInverse` give algebraic horizon bounds
  and cubic inverse control at nonzero spin, not fast binary-time flow.
- [Doron-Arad–Mossel v1](https://arxiv.org/pdf/2612.22767v1), quantitative
  Lemma 1.3 in Appendix E, gives an additive gap on a polynomial-time
  family of rational, planar, ordinary launches. Check the **centered**
  spin using Appendices B–C, especially the estimates just before
  (211), and the final scaling (471). A multiplicative approximation
  theorem alone would not give the required precision bound. Searches
  for the paper number, authors, TQBF and three-body PSPACE did not
  identify a Lean artifact we independently verified. We use the
  preprint's reduction as an external theorem. Compare the different
  input model of [flyryan draft AJ](https://github.com/flyryan/three-body-lean/blob/421224c29672263f69e7c91c346b84d564590b78/docs/drafts/fixed_orbit.md):
  one program-specified real velocity need not be rational.

**Decision before implementation.** Deform the prefix integral on
both slits. Near one, translate the autonomous flow by `log(2N)/2`;
bound the other slit by `O(1/N)`. Test whether the resulting Hankel
map minus identity contracts on the real ball. Use partial summation
for higher moments. For physical inversion, a probe with very small
height must have passed the protected window. At other probes test
the undivided clock residual and apply the pin's inverse estimate.
Keep the Turing reduction distinct from a fixed-launch time bound.
No numerical experiment or priority claim.

**Refinement after checking the search proofs.** The pin already has
the stronger one-sided test `Shared.prior` in `SpaceSharedSign` and
logarithmic search on a cache in `SpaceSharedCenter`. Use that test:
only an earlier probe needs a height floor. Maintain a bracket with
slack instead of detecting overshoot. The new cost question is how to
supply arbitrary probes without building the cache. `SpatialInitialBudget`
relates its protection constants to physical launch data.

**Result.** [What a three-body coefficient sum reveals](paper/prefix-state.pdf)
§§1–4 gives the moving-center estimate at every integer cutoff `m`,
with error at most `32/m`. The negative slit is essential. Subtracting
the constant kernel gives a displacement with Lipschitz constant
below `4/5`. Invert on the whole real ball, then use partial summation:
one same-sign zeroth prefix suffices for every order at deep levels.
Shallow moments use R4. Unlike a fixed singular expansion the leading
term depends on the translated state; no asymptotic orbit is assumed.
Local flow calls in the transform have time span linear in precision.

Sections 5–6 transfer the external quantitative hardness theorem to
`σ=1, r=0` by polynomial-time **Turing** reduction. This direction
needs neither R4 nor higher moments. The rounded second mass dominates
the first in the centered spin; (471) preserves nonvanishing. The pin
gives algebraic control up to the target; one-sided tests need no
height bound after it. Constant-error positions resolve the additive
gap. [PrefixInverse](ThreeBody/PrefixInverse.lean) checks the scalar
majorants and noisy inversion under a displacement bound;
[PrefixClock](foundation/PrefixClock.lean) checks the direct probe
search from the pinned margins. The analytic transfer, cost accounting
and hardness reduction are paper proofs, not formal complexity results.

**Fixed rational data ([R6](research/R6.md)).** Rechecked the distinction
on p. 7 of Doron-Arad–Mossel and the hypotheses of
[AI](foundation/three-body-lean/docs/drafts/final_motions.md) and
[AJ](foundation/three-body-lean/docs/drafts/fixed_orbit.md). Their
computable-real velocity coding supplies no fixed rational witness.
For a fixed nonzero-spin launch with at most linear growth of pair
distances, §7 combines the stamp derivative with the explicit exponents
in `SpatialHorizonFloor`, `SpatialVariance`, `SpatialMomentum`,
`SpatialGrowth`, `SpatialCap`, `SpatialEnvelope` and `SpaceMeterData`.
Even a single prescribed precision `256 ceil(log₂(2+j))` suffices for
fixed-accuracy positions at nonnegative integer dates. The open step
is access to that sequence for rational data. No claim of optimality
for the multiplier, or of a lower bound for one fixed launch.

## TB-56 · Compressed nonlinear coefficient blocks

**Question and intake, 17 December 2026.** [R4](research/R4.md) asks
for the sum over indices from `2^j` to `2^(j+1)−1` at a given dyadic
disk argument, in bit work polynomial in `j`, precision and input
length. A list of the terms would already be too long.

- [Flajolet–Odlyzko, Thm 1](https://algo.inria.fr/flajolet/Publications/FlOd90b.pdf)
  transfers local analytic bounds to asymptotic coefficient bounds.
  [OTransfer.lean](https://github.com/xiangyazi24/AnalyticCombinatorics/blob/7a1157d76b30c95d646f2e908762702859fb83b8/AnalyticCombinatorics/Ch4/Analytic/OTransfer.lean)
  treats a circle estimate for a singular exponent above one. We need
  constants uniform in the difference order and two possible singular
  points. Mathlib's `shift_eq_sum_fwdDiff_iter` gives the finite Newton
  identity; [Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/8e0c5c98c373868ba8b1426b4bba29228d2af29d/TauCeti/Analysis/Fourier/Hardy/Multiplier.lean)
  studies boundary multipliers. Interior circle Parseval suffices here.
- [Bostan et al., Thm 3](https://arxiv.org/abs/cs/0604101) compute a
  nonlinear system's full prefix in arithmetic complexity tied to
  series operations. [FLINT](https://github.com/flintlib/flint/blob/47cfcea9a83321df209941d24016b7aef43c7440/src/gr_poly/exp_series_newton.c)
  illustrates dense Newton updates. [Schädle, López-Fernández and Lubich](https://arxiv.org/abs/math/0504461)
  compress history for a sectorial convolution kernel but perform all
  steps. [Olver–Townsend §4](https://arxiv.org/abs/1202.1347) analyze
  conditioning for linear ODEs in a function basis, not compression in
  the index. Checked [Ultraspherical](https://github.com/dlfivefifty/Ultraspherical)
  and [Chebfun's solver](https://github.com/chebfun/chebfun/blob/7574c77680d7e82b79626300bf255498271a72df/@chebop/solvebvp.m).
  GitHub review included branch, issue, PR and visible fork samples for
  FLINT, AnalyticCombinatorics, Ultraspherical and flyryan.
- [Pinned strip and field](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpaceExplicit.lean)
  give a bounded continuation farther than the disk needs.
  `SpaceComplexField`, `SpaceComplexSize`, `SpatialTaylor` and
  `SpaceSeriesTerm` supply the local field bounds and exact coefficients.
  `SpaceSearchErrors` uses a coefficient oracle and a prefix;
  `Meter.clock_rate` in `SpaceMeterFlow` and `SpatialRead`
  give the clock derivative and endpoint readouts.
  [Current upstream draft AA](https://github.com/flyryan/three-body-lean/blob/421224c29672263f69e7c91c346b84d564590b78/docs/drafts/fast_forecast.md)
  uses a different, physical-horizon bound and can describe the whole
  run, including binary-contact positions. It does not require this
  particular disk coordinate to have a short encoding.

**Decision before implementation.** Apply Cauchy twice to
`(1−z²)^k B(z)` to control every parity difference, then Newton's
identity to get small spaces on narrow geometric index cells. Project
the recurrence *before* dividing by the index. Two current factors
start too late, so solve one linear system per cell. For stability
replace the truncated prefix in the multiplier by the full analytic
solution plus prefix error, using equality of low coefficients. Check
rounded rational moment arithmetic, endpoint inversion and the cost
of approaching the disk boundary separately. No numerical experiment.

**Next scale question (R5).** [Kunis–Melzer, Thm 3.5](https://sines.de/data/publications/paper/KuMe14.pdf)
give a discrete Laplace transform estimate relative to the input
one-norm. [Loh](https://doi.org/10.1016/j.jcmds.2023.100082) and
[DLTFast](https://github.com/lohyenlee/flt/blob/5f87b0601dcf27f0a07c7f6ceed7e8a257b4126b/flt.py#L301)
use Taylor moments of supplied data, in the code with logarithms of
positive weights. Reviewed the branch, issues, PRs, visible fork and
Lean moment search results. Here even reading all the weights would
exceed the budget. Test whether a few signed **prefix** moments suffice
for disk evaluation at binary-encoded depth, with no factor linear in
depth even in the precision. The pin's two-endpoint strip estimate
permits a direct coefficient bound to control that loss.

**Result and recheck.** [Block paper, §§1–4](paper/coefficient-blocks.pdf)
answers R4 for the pin: polynomial bit work in the level, precision
and explicit input length for one weighted sum. It uses the nonlinear
field, so the linear recurrence obstruction below does not apply.
The new comparison with a full-prefix algorithm is for an aggregate,
not a faster way to output every term. [ParityBlock.lean](ThreeBody/ParityBlock.lean)
checks the finite Newton estimate given the analytic coefficient bound
and the affine low-coefficient law. The analytic and cost proofs are
on paper. §5 gives a self-terminating ordinary-date procedure with
cost polynomial also in disk depth and endpoint conditioning. Even
a rational circular solution can force depth at least proportional to
the eighth power of elapsed time. This parameter is not the physical
cost parameter of draft AA. §6 reduces a compressed disk query to
[R5](research/R5.md), using signed launch-derived weights at one
level. The known methods with explicit weights do not supply them.

## TB-56 · Can a clock give the scalar a linear recurrence?

**Intake and proposal, 17 December 2026.** A concrete route to R1–R2
would be a univariate D-finite function of an auxiliary clock. Its
Taylor coefficients would satisfy a fixed linear recurrence with
polynomial coefficients in the index, a prerequisite for certain
fast summation methods, not a cost guarantee. Allow different equations
at different launches. Can such a clock traverse the whole real orbit?

- GitHub searches for Kepler singularities, analytic continuation,
  three-body series, Euler variations, D-finite recurrences and
  Harris–Sibuya included the pin and flyryan `421224c2`, branches,
  issues, PRs and visible forks. [The pinned series](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/Series.md)
  uses nonlinear products and a quotient readout. It does not assert
  D-finiteness of an actual Cartesian coordinate.
  [ore_algebra](https://github.com/mkauers/ore_algebra/blob/a9bce94221c11ae142a0e95e26baa8987783d246/src/ore_algebra/analytic/analytic_continuation.py)
  continues a supplied linear equation; [Johansson's Lean formalization](https://github.com/fredrik-johansson/holonomic-sums/blob/1b7e6b27eea01b981952b8538e952c647bb0ab20/lean/ZetaF/Holonomic/ThetaOperator.lean)
  formalizes the operator-to-coefficients rule. Checked their branches,
  PRs, issues and visible fork samples. Neither derives such an operator
  for this flow. [Costin–Dunne Thm 8](https://arxiv.org/abs/2009.01962)
  uses continuation geometry and growth data not given at launch.
- [Flajolet–Gerhold–Salvy Thm 1](https://algo.inria.fr/flajolet/Publications/FlGeSa05.pdf)
  limits the singularities of D-finite germs. Counting critical values
  of the Kepler inverse in physical time would miss a clock that simply
  uses eccentric anomaly. Instead use [Harris–Sibuya](https://doi.org/10.1016/0001-8708(85)90113-6)
  as stated and reproved in [Hillar Prop. 1.1](https://arxiv.org/abs/math/0309124):
  a function and its reciprocal satisfying linear ODEs over a
  characteristic-zero differential field have algebraic logarithmic
  derivative over that field.
- [Zhou–Long §2.1](https://arxiv.org/abs/1510.06822) gives the Euler
  configurations for all masses and studies planar elliptic stability.
  [Chenciner–Féjoz §1.1](https://arxiv.org/abs/0807.0427) derives the
  vertical equation along any planar solution. [Combot's thesis ch. 5](https://www.imcce.fr/content/medias/publications/publications-recherche/theses-habilitations/docs/Combot_These.pdf)
  studies integrability at nonzero angular momentum. Meromorphic first
  integrals in involution, [finite Liouvillian formulas](#tb-49--which-general-formulas-can-be-excluded)
  and a D-finite Cartesian germ after a clock change are different tests.

**Decision before implementation.** Vary the vertical output around a
planar elliptic Euler orbit. The clock variation multiplies zero vertical
velocity. Two rotations supply the phase and reciprocal; two normal
variations supply a second-order equation. After differentiating once
in eccentric anomaly it has a simple pole. Prove that the two solutions
together generate unbounded pole orders if the phase is transcendental
over the clock's algebraic function field. Then check what algebraic
phase implies for real revolutions, and use analytic minors to address
launch-dependent operator bounds. A special ellipse here tests the
general expression class. No numerical experiment or priority claim.

**Quotient recheck.** [Singer Def. 1.3.2 and Prop. 1.3.20](https://arxiv.org/abs/0712.4124)
give simplicity and the torsor description of a Picard–Vessiot ring.
Compared [the Lean PV development](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/FieldTheory/DifferentialGalois/PicardVessiot.lean)
including its simple-ring construction, repository branches and samples
of issues, PRs and forks. [Mityagin Prop. 0](https://arxiv.org/abs/1512.07276)
gives the measure-zero step. A common boost supplies physical time,
so the eccentric anomaly is in the PV field with its phase. Valuations
at height one force the phase and a translate to be units. Applying
Harris–Sibuya twice then forces an algebraic phase. This extra argument
is needed because D-finite germs are not closed under division.

**Result.** [R4 paper, §§1–4](paper/clock-obstruction.pdf) gives a
countable analytic exceptional set bound for each fixed clock family
on the stated domain, including simultaneous D-finiteness of a specified
analytic numerator and denominator. §5 uses the pin's `SpatialSeeds`,
`SpatialSeries`, `SpatialRead`, `SpaceData`, `SpaceMajorBase` and
`SpaceCertificate`: chart and weight choices, finite coefficient
formulas and the quadratic-over-height-squared position readout give a
countable algebraic exceptional set bound for simultaneous P-recursiveness
of the normalized series. This does not classify rational launches or
bound the cost of nonlinear summation. [ClockPole.Pole.independent](ThreeBody/ClockPole.lean)
checks the abstract derivative-pair obstruction of §3.1, not the PV
extension or the full theorem. [R4](research/R4.md) records the
subsequent nonlinear construction. No efficient general physical-date
scalar evaluator yet.

## TB-55 · One distance as a function of launch

**Intake before formalization, 17 December 2026.** At fixed masses and
signed physical date, compare knowing a single squared distance as a
function on *launch space* with knowing its time history for one launch.
These data are different. The object under study is an exact reduction
of observables, not an algorithm for obtaining that function.

- GitHub first: checked flyryan `421224c2` (main and the Euler ejection
  branch, issues/PRs and visible fork), the pin and
  [Poznanski `f651c449`](https://github.com/atp89/planar-three-body-order/blob/f651c449637b78189ca92971796cfe168d960858/Challenge.lean)
  (main, no visible issues/PRs or forks). `jets` and `planar_minimum`
  concern Lie derivatives in **time** and polynomial relations on planar
  patches. The pin's [Sides.inputs](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialSideInputs.lean#L22-L69)
  compares entire distance records using launch invariants. Its
  [geometric phase draft](foundation/three-body-lean/docs/drafts/geometric_phase.md)
  transports a horizontal lift through special zero-spin excursions.
  [LeanPool's Poincaré development](https://github.com/LeanPool/lean-pool/blob/82bdfa302e6a897e679d4e8be3af2cd645bb8641/LeanPool/PoincareThreeBody.lean)
  includes Hamiltonian and Poisson machinery for first integrals.
  Searched GitHub code, repositories and issues for three-body Poisson
  brackets, observability and phase reconstruction.
- [Chenciner §§2–3](https://arxiv.org/abs/1111.1334) and
  [Dullin–Montgomery §§6.2–6.4](https://arxiv.org/abs/2504.01272)
  give the virial identity, Gram variables, their Poisson algebra and
  orthogonal reduction. [Montgomery §1.1](https://arxiv.org/abs/dg-ga/9510005),
  [Kuang Thms 1.1–1.2](https://arxiv.org/abs/2106.15106) and
  [Blaom §2](https://www.maths.tcd.ie/EMIS/journals/DMJDMV/vol-07/18.pdf)
  reconstruct rotations from projected paths or periodic reduced
  motion. The alternative question here is transport across *different
  launches at a fixed date*. Neither the first variation of action nor
  symplectic invariance is new.
- [Koiran–Portier–Tavenas, Lemma 5 and Thm 13](https://arxiv.org/abs/1205.1015)
  and [Binyamini et al., proof of Thm 1.3](https://arxiv.org/abs/2609.02871)
  factor Wronskians of powers of polynomials. We need a local order of
  contact for a particular sum of inverse square roots, not a bound
  on the number of distinct roots.

**Decision.** Examine the conjugate of a canonical dilation of just one
Jacobi pair. Its energy profile has two inverse-square-root terms.
Test whether their singularities recover the other distances, then
recover the remaining rotation via an endpoint variation identity.
Check the calculation for equal masses, collinear data and zero spin.
Keep any assumed access to launch derivatives, global continuation,
phase normalization and cost explicit. No novelty inference from this
search. See the [public question index](RESEARCH.md) for the derivations
and open implications.

**Directional alternative, before implementing its algebra.** A distance
forgets rotations. For one Cartesian component instead, use equivariance
and canonical brackets to obtain the field and its first three spatial
derivatives at the observed body. Searched GitHub for Prony, harmonic
moments, multipoles and inverse point sources, including Lean; checked
the pin, [upstream's forward multipole calculation](https://github.com/flyryan/three-body-lean/blob/421224c29672263f69e7c91c346b84d564590b78/ThreeBody/SpaceFlyoutCoulombImpactMultipole.lean)
and [Mathlib's Vandermonde results](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/LinearAlgebra/Vandermonde.lean).
[El Badia–Ha-Duong, §4, Thm 2](https://doi.org/10.1088/0266-5611/16/3/308)
recover point sources from harmonic moments using a finite recurrence.
[Nara–Ando, eqs. 10–11, 18–23 and 28–31](https://doi.org/10.1088/0266-5611/19/2/307)
already give complex projections, inversion, weighted heights and the
Hankel solve from boundary data. Here the moments start at **one**:
the local potential value is absent. Shift the weights by the projected
node, choose among four planes, differentiate the local inverse for
velocities and use a mass derivative to mark equal sources. Verify the
shifted solve over a field first. The question is how to supply these
moments from a single scalar launch function, not a claim of a new
inverse gravimetry method.

[Sayas Bordonaba's thesis, introduction and Ch. 5](https://hdl.handle.net/2454/16091)
reconstructs invariant tori in perturbative regimes, not a general
fixed-date map. For local dependence compare [Teschl, Thm 4.2](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf):
the same Picard argument works for the finite vector system on complex
polydisks away from the zero squared separations, composing finitely
many local maps along an ordinary compact arc. This supplies regularity,
not an efficient derivative oracle.

**Result and recheck.** [R1](research/R1.md) derives a joint order-seven
jet decoder for one Cartesian component, using a single mass direction
to label equal sources. Three coordinate planes suffice, improving the
initial four-plane argument. [SourceMoments](ThreeBody/SourceMoments.lean)
checks the plane and shifted inversion algebra, conditional on the
moments. This does not supersede the inverse-source results above.
[R2](research/R2.md) gives a fixed-date uniqueness test and scalar
transport equation. [LaunchVariation](ThreeBody/LaunchVariation.lean)
checks the variational pairing and endpoint identity on ordinary arcs.
Integrating the scaling characteristic replays the orbit exactly.
[R3](research/R3.md) derives a sufficient order 36 for the position
Gram up to equal-pair exchange and exhibits a continuous ambiguity
of the local canonical tests at nonzero spin. These are paper
derivations beyond the named Lean results. None supplies efficient
launch derivatives. The next question is to construct an R2 scalar
solution with a direct evaluation rule; compare any such rule with
the [series and clock baseline](#research-priorities).

## TB-51 · A surviving binary from launch

**Before implementation, 17 December 2026.** Look for a persistent
oscillation beyond our total-escape regime. GitHub searches on relative
periodicity, verified choreographies, hierarchical triples, Kepler
error bounds and Lean included source and samples of branches, issues,
pull requests and visible forks. [ldct/choreography](https://github.com/ldct/choreography/tree/e45bb65)
already proves a figure eight and a Fourier approximation for a
constructed periodic solution. [kozai](https://github.com/joe-antognini/kozai/tree/6a133e0)
integrates secular equations and [TRES](https://github.com/amusecode/TRES/tree/7b8a147)
models hierarchical stellar systems. [Naoz §2](https://arxiv.org/pdf/1601.07175)
explains averaging over orbital phase. We need the phase at a specified
physical time. [Moeckel Prop. 10 and Cor. 4](https://arxiv.org/pdf/2602.17506)
discuss hyperbolic–elliptic escape in the isosceles setting, including
regularized motion. Classification does not give a launch-only error bar.

**Closest result.** [flyryan's pinned Kepler proof](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/Kepler.md)
already proves synchronization to a unique limiting binary, with
eventual `O(t⁻²)` error in relative position and velocity. The limiting
elements and error constants are not provided as numerical launch data.
`SpatialTidalEscape` gives global separation from a launch test;
`SpatialTidalTransfer` bounds total work. `SpatialKeplerRates`, `Axes`,
`Alignment` and `Mean` give the rotating coordinates and clock inversion.

**Decision.** Use the instantaneous launch ellipse. Bound its finite-date
phase slip from the work budget, rotate the eccentricity coordinates
back by the launch frequency times time plus their sine-coordinate
change, then invert one monotone scalar equation. Charge the residual
of numerical inversion separately. Seek a long finite interval for
rational inputs, not an estimate that silently assumes a limiting phase.

**Result and recheck.** [Launch.certify](foundation/Survivor.lean)
gives the initial-ellipse distance with error `(8+55296t)/d²+16ρ`
for the [stated launch box](COST.md#surviving-binary-tb-51), gap `d`
and mean residual `ρ`. The two integer dates in
[Demo.jump](foundation/SurvivorExample.lean) give disjoint intervals of
width `2⁻¹⁰` after about five billion reference turns. This exploits
an initially remote escaper (`d=2³²`). In contrast to the pin's limiting
ellipse, this estimate deteriorates at fixed launch as time grows.
The Kepler formula itself is standard (see PyKEP below); the verified
comparison here is to the perturbed Newtonian separation at a finite
date, without fitting. No priority or benchmark claim.

## Parallel constructive leads (TB-52–54)

**Reviews and results, 17 December 2026.** The initial checks included
GitHub source, visible development branches, issues, pull requests and
sampled forks. The comparisons below concern guarantees, not priority.

- **TB-52 · confined axial motion.** [Shibayama–Yagasaki](https://doi.org/10.1007/s10569-011-9338-2),
  [Grotta-Ragazzo et al. §5](https://arxiv.org/abs/2503.03226) and
  [Hu et al.](https://arxiv.org/abs/2602.24025) study related periodic
  families, stability and normal forms. [KAM-dev](https://github.com/scottnarmstrong/KAM-dev/blob/b6af80d73f92877f6320683c2a85987b5d765b6b/KAM/Frozen/Theorems/AposterioriKam.lean)
  needs an approximate torus; existence nearby does not identify a
  rational launch. The pin's `SpatialAxisConservation` and `SpatialLifetime`
  address symmetry and continuation. Test a finite-time quadratic
  distance formula directly for independently chosen axial speed `b`
  and masses `(6,4,4)/7`. First check cancellation in
  `Y=r−1−(27z²+18ż²)/49`, `V=ṙ+18zż/49`. A useful error must resolve
  the `b²` signal; confinement, reconstruction and recurrence are separate.
  **First check:** [AxialCorrection](foundation/AxialCorrection.lean)
  verifies the cancellation and the conditional defect bound
  `(A+54B/49)b⁴` under `|z|,|ż|≤b` and raw radial and axial remainder
  bounds `Ab⁴,Bb³`.
  **Result:** [Axial.predict](foundation/Axial.lean) now discharges
  the hypotheses from the launch with `A=128,B=24` inside the proved
  radial tube. Unlike a selected periodic or nearby invariant solution,
  the theorem accepts every `b ∈ (0, 1/256]` in this fixed family. It uses
  the pin's angular momentum, symmetry and conserved spin. All three
  distances are confined for all real times and shape changes recur.
  The forecast is finite: `512(1+|t|)b⁴` error for `|t|b²≤2⁻¹⁶`.
  [Two integer dates](foundation/AxialExample.lean) resolve a change
  exceeding 26 interval widths. No conclusion about exact
  quasiperiodicity or a uniform lower bound on late excursions.
- **TB-53 · longer phase horizon.** [Chazy pp. 80–82](https://www.numdam.org/item/ASENS_1922_3_39__29_0.pdf#page=53)
  and the pin's `SpatialKeplerCorrection` and `Departure.energy` use
  the disturbing potential. [AIRBALL](https://github.com/zyrxvo/airball/blob/50a8258/src/airball/analytic.py)
  and [Heggie §2](https://arxiv.org/pdf/astro-ph/0512504) give perturbative
  estimates. Seek an explicit inverse-cubic work budget with controlled
  remainders from the launch, then reuse the finite clock comparison.
  **Result:** [Cubic.certify](foundation/CorrectedTide.lean) uses the
  pin's exact `corrected_rate` and remainder inequalities. It bounds
  the actual velocity of the outer relative coordinate and charges the
  potential correction at both endpoints. This gives computable
  finite-date coefficients rather than requiring a limiting frequency
  or a truncated multipole model. At gap `2²⁰`, [two radius errors](foundation/CorrectedTideExample.lean)
  are at most `0.0014` where the earlier allowance exceeds `2800`.
  The bound still grows with time.
- **TB-54 · certified evaluation.** [PyKEP](https://github.com/esa/pykep/blob/d7ed41b791c6d1cca099e74392bee1f3d001db73/src/core_astro/propagate_lagrangian.cpp#L51-L100)
  already uses this anomaly and radius, [heyoka](https://github.com/bluescarni/heyoka/blob/5aefa82e08c495c28d1c378b549b4e71889c1bbd/src/detail/llvm_helpers_celmec.cpp#L850-L1137)
  implements safeguarded iteration and [JPL KPSOLV](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/FORTRAN/spicelib/kpsolv.html)
  uses a bounded correction. Compare [KeplerInversion](https://github.com/sajadcosmos/KeplerInversion/blob/a54f1c5d80fdf4f0dd80f582a3608cad5a3d68b6/KeplerOperatorInversion.lean#L2534-L2560)
  and [Johansson](https://arxiv.org/abs/1410.7176) on residuals and
  rigorous elementary functions. Target outward-rounded launch and
  phase evaluation, charging argument reduction and the tidal error.
  **Result:** [keplercert](cmd/keplercert/README.md) encloses the
  numerical trial residual and the physical separation for the tagged
  equal-mass family. A fresh check uses the same arithmetic primitives
  without the search. At both TB-51 dates, changing only the physical
  allowance and requested precision permits 44 bits versus 13. Lean
  verifies [the guards and allowance](foundation/CorrectedTideReplay.lean);
  the Go arithmetic still needs separate trust. The comparison concerns
  certified widths, not performance against existing Kepler solvers.

## TB-6 · Ten measurements and the entire distance history

Moeckel and Montgomery explicitly credit Lagrange with **ten** invariant
variables in any dimension in the [introduction to their reduction paper](https://arxiv.org/abs/1202.0972).
See also [Albouy and Chenciner, *Inventiones* 131 (1998), 151–184](https://doi.org/10.1007/s002220050200).
The direct equation-level match is [Chenciner, §2.2](https://arxiv.org/abs/1111.1334):
his Gram matrix has blocks `β, γ−ρ, γ+ρ, δ`. For three bodies the symmetric
blocks `β, γ, δ` contribute three entries each, the skew part `ρ` one.
Our `scalars_toTable` writes these in an edge basis. Differentiating this
Gram matrix gives the same closed system up to basis and transpose conventions;
compare [Dullin and Montgomery, §2 and §6.4](https://arxiv.org/abs/2504.01272).

There is also a **direct formal precedent**. In `flyryan/three-body-lean`,
[`ThreeBody.Space.Sides.inputs`](https://github.com/flyryan/three-body-lean/blob/f2ab5cf3a26169446382b120836a5f3cb050478e/ThreeBody/SpatialSideInputs.lean#L24-L69)
compares three rows `(edge², edge·velocity, velocity²)` and one signed cross
term. To translate conventions, write `a = AB`, `b = AC`, `u = a′`, `w = b′`.
Their consecutive edges are `a, b−a, −b`. Reordering the rows gives our
nine numbers, and the tenth agrees exactly:

```text
a·(w−u) − u·(b−a) = a·w − b·u.
```

Our `distances_unique` proves sufficiency on a common open connected
collision-free interval, including alignments. Their theorem gives an **iff**
for maximal flights from ordinary starts under their continuation rules.
When all three rows within a launch coincide, the skew values need not agree.
Their [distance-derivative test](https://github.com/flyryan/three-body-lean/blob/6ae5f73da9940d99f606b4f19049d8762ddc6be8/docs/SideRecord.md)
is a different measurement protocol. Neither counting ten entries nor bounding
the derivative order proves a minimum number of arbitrary smooth measurements.

## TB-3 · Recovering the spatial state

[Kol, *Natural dynamical reduction of the three-body problem*](https://arxiv.org/abs/2107.12372),
introduction and §2, explains the singularity of side coordinates at alignment
and the role of the rotating frame and angular momentum. Our `reconstruct_observe`
uses the orientation, mass-weighted position and both momenta in addition to
the side lengths and rates. It does not recover an absolute state from shape
alone. `Collinear.no_universal_bend` exhibits two states with equal readings
and equal energy but different second derivatives of half a squared distance.
The example makes a known degeneracy explicit; conservation of energy and
momenta and embedding planar motions in space are standard.

## TB-5 · Equilateral motion and the clock

[Kol, eq. (3.9)](https://arxiv.org/abs/2107.12372) gives `Ω² = GM/R³`.
[Qianli Ma's Lean theorem](https://github.com/hkjtsgmc79-boop/lagrange-three-body-lean/blob/b265d5560ef71e555b9666ff8d9becfb9c7cfd0f/LagrangeThreeBody/PublicStatement.lean)
constructs circular equilateral motion with arbitrary positive masses, `G`
and side length, including the period law. `Circular.solves` uses `G = 1`
and three real coordinates with the third identically zero.

For varying size, [Chenciner, §§3.4–3.5 and 4.2](https://arxiv.org/abs/1111.1334)
describes the Kepler reduction of homographic motions. With nonzero specific
angular momentum magnitude `h`, the angle satisfies `dθ/dt = h/r²`.
Thus `Δθ = h Δτ` and the classical orbit equation
`d²(1/r)/dθ² + 1/r = M/h²` gives our `Solves.inverse_radius`.
We assume an equilateral trajectory and a supplied clock `dτ/dt = 1/r²`;
the formula still requires a conversion to physical time.

## TB-4 · Commutators and changes of variables

The force block is a relative-coordinate version of the Wintner–Conley
operator ([Chenciner, §2.1](https://arxiv.org/abs/1111.1334)).
`generator_clock_iff` follows by multiplying the first-order block matrices
and recovering all three distances from the force block. For the force blocks
alone, `force_bracket` factors their commutator into a mass matrix times the
determinant of their two vectors `(r₀₁⁻³−r₁₂⁻³, r₀₂⁻³−r₁₂⁻³)`.
`Solves.no_commuting_clock` uses this when two equal sides have different rates
and the third side differs in length. This concerns a common dilation with
its associated clock and a fixed basis. A commutator between forces at **two
times** differs from the force–inertia commutator in reduction theory.
We did not locate the exact two-time criterion in the sources reviewed.

## TB-7 · A universal linear position predictor

- [Brunton et al., §3](https://arxiv.org/abs/1510.03007) describe finite
  Koopman-invariant spaces containing state variables. Their framework is the
  relevant comparison. Broad impossibility claims based on equilibrium counts
  have [counterexamples by Arathoon and Kvalheim](https://arxiv.org/abs/2306.15126).
- [Dylewsky et al., introduction](https://arxiv.org/abs/2005.14321) explain the
  frequency limit of a fixed finite linear operator. [Pan and Duraisamy,
  Theorem 1](https://arxiv.org/abs/1902.05198) relate exact delay prediction to
  Fourier support for a uniformly sampled periodic signal. [Lusch, Kutz and
  Brunton, pendulum example](https://arxiv.org/abs/1712.09707) instead allow
  frequency to vary with the orbit.

`Koopman.no_fixed_matrix` uses a **family** of pure tones, not a continuous
spectrum on one orbit. For each fixed positive mass triple, one common
matrix and linear readout would have to reproduce even just body 0's x
coordinate or the x component of edge 01. The features can be arbitrary;
no smooth embedding of the whole phase space is assumed. For every fixed
step `δ > 0`, we can choose arbitrarily many radii with distinct `Ωδ` in
`(0,1]`, preventing sampled frequencies from coinciding. `mode_bound` isolates
each orbit using only forward shifts, or second derivatives in continuous time.

This is an elementary application of the frequency restriction. We did not
find this exact Newtonian single-output statement in the papers checked.
It rules out neither all finite formulas nor orbit-dependent matrices. Each
test orbit has **constant distances**, so the proof does not decide whether
distances admit such a model.

## TB-11, TB-12 and TB-18 · One parabolic launch

The orbit is a classical equilateral homographic solution (see Chenciner
above). [Weber, *Parabolic Trajectories*, equations 235–239](https://orbital-mechanics.space/time-since-periapsis-and-keplers-equation/parabolic-trajectories/)
gives Barker's equation and the real radical inversion, citing Meire (1985).
For unit closest approach and gravitational parameter `M`, the specific
angular momentum is `√(2M)`, so Weber's `2Mₚ` is our `√(M/2)t`.
[`Parabolic.solves` and `distance_formula`](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/Parabolic.lean)
check the three accelerations and direct distance formula in physical time.

Constant-coefficient recurrences and closure under pointwise multiplication
are standard in the theory of C-finite sequences; see [Kauers and Zeilberger,
*Factorization of C-finite Sequences*](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimPDF/Cfac.pdf).
Our [finite-shift argument](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/LinearPrediction.lean)
uses only injectivity of forward difference on a subspace with no nonzero
constants. For the exact test use sequences tending to zero. For the
[bounded-error test](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/UniformError.lean)
use sequences whose Cesàro means from every fixed offset tend to zero.
Differences of bounded errors belong to the latter space by telescoping.

Unlike the circular family in TB-7, **one launch per positive mass triple**
works for all steps. Both `r` and `Δ(r²)` diverge while their increments
vanish. A bounded error in `r²` gives a bounded error in `Δ(r²)`. Thus even
polynomials of finitely many linear model outputs have unbounded absolute
error for either target on every infinite forward grid. This does not cover
bounded orbits, relative tolerances, or predictors redesigned as the horizon
grows. The radical formula for this very orbit shows why an obstruction for
polynomial readouts cannot establish a general computational lower bound.

## TB-9 · Arithmetic and nested square roots

The classical constructible-root theorem says that a cubic over the
rationals with a constructible root has a rational root; see
[*Notes on Quadratic Extension Fields*](https://users.math.msu.edu/users/shapiro/pubvit/Downloads/QuadExtn/quadxtn.pdf).
[`SquareRoots.lean`](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/SquareRoots.lean)
specializes the conjugation argument to `x³ + 3x² = c` with odd natural
`c`. In a real tower starting at `ℚ`, a new root `a+bz` with `z²` in the
previous field forces a root `−3−2a` in that field. Descent and parity
exclude every such tower. The argument permits either real sign of a root.

For the unit-periapsis parabolic launch of total mass 2, the cubic has
`c = 4 + 9n²` at time `n`. For equal masses `2/3` the complete initial state
is in `ℚ(√3)`, so supplying those coordinates and velocities gives no escape
at odd natural times. Input constants matter: the total-mass condition
alone does not place arbitrary individual masses in a square-root tower.
The time here is physical; changing clocks (TB-4, TB-5) would still
require computing the clock value. The explicit radical inversion works,
as does certified approximation by TB-19 without evaluating radicals.
No orientation recovery is needed for a scalar distance. This algebraic
restriction and the linear-model restriction concern different languages:
linear models in TB-11 can use arbitrary real coefficients and initial states.

## TB-20 · Changing shape and a logarithmic correction

Chazy's expansion for hyperbolic escape has a linear term, a logarithm,
an offset and a decaying remainder. See Duignan, Moeckel, Montgomery and
Yu, [*Chazy-Type Asymptotics and Hyperbolic Scattering for the n-Body Problem*](https://arxiv.org/abs/1910.05871v2).
The logarithm and the isosceles reduction are classical. The pinned
flyryan examples have different goals: [MovingLineup](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/MovingLineup.md)
bounds an expanding motion through first alignment;
[AlmostSymmetric](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/AlmostSymmetric.md)
has a bounded pair and an escaping third body. Their
[escape observables draft](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/escape_observables.md)
discusses classification using limiting velocities.

Here the equal-mass triangle is exactly isosceles, all separations grow
without bound and the shape differs from the initial shape at every
positive time. [The forward construction](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/Escape.lean)
uses a bounded auxiliary field and proves the cutoffs inactive.
For the base, [subtracting the limiting linear trend](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/EscapePrediction.lean)
leaves unbounded logarithmic drift with vanishing increments, so the
TB-18 obstruction applies on every uniform forward grid.

[EscapeLog.lean](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/EscapeLog.lean)
proves a complementary positive result from the equations. Scaling the
two coordinates by `1+t` keeps them above 1, where an explicit force
estimate bounds the error in replacing them by their limiting velocities.
Two derivative comparisons give a base remainder at most
`96μ(2+log(1+t))/(1+t)` for **all** `t ≥ 0`. On a grid geometric in
`1+t` with ratio `r`, the ordinary annihilator `(X−1)²(X−r)` cancels the
three leading terms. The resulting jump bounds truncation and propagation
of errors in three measured inputs. This uses a different time grid and
an approximate identity, not an exact recurrence of the Newtonian flow.
[The launch-only bounds and costs](https://github.com/stefan-ernst/three-body/blob/main/COST.md#changing-shape-tb-20)
require no fitted constants but lose precision as time grows.

## TB-21 · Prior-work check before computing the three inputs

**Decision (2026-12-16).** Compare the jump against solving directly in
logarithmic time. A calculation from the published polynomial-ODE bound
below already gives a polynomial upper bound in the time encoding length
and precision for this particular launch. The question is whether the
jump saves work **including** obtaining and checking the three inputs.
Compare both with identical output guarantees. Neither a polynomial
upper bound nor a short final formula establishes a nonsequential solver.

### Which pieces have precedents?

* **Escape and coefficients.** [Duignan et al., §4, equations (18)–(20)
  and Theorem 4.1](https://arxiv.org/html/1910.05871v2) give a convergent
  expansion near hyperbolic infinity. The logarithmic coefficient is minus
  the force at the limiting velocities. Its sign and `O(log t/t)` remainder
  agree with TB-20: take the difference of the two base positions and
  note `log(1+t)−log t = O(1/t)`. The asymptotic data determine the series;
  they are not given by the finite launch. [Moeckel, Proposition 9 and
  Corollary 3](https://arxiv.org/pdf/2602.17506#page=18) address the positive
  energy isosceles case specifically. His Jacobi coordinates are `2x,y`
  here. For a nonbinary limiting shape he reports velocity errors `O(1/t)`
  and linear position terms with `O(log t)` errors. This is a preprint.
* **Extrapolation.** [Sidi (1997)](https://doi.org/10.1137/S0036142994278589)
  studies elimination of powers times polynomials in the logarithm on
  geometric grids. With `h=1/(1+t)`, TB-20's leading terms are a linear
  combination of `1/h, log h, 1`. On `h_j=h₀r⁻ʲ` these are combinations
  of `rʲ, j, 1`, explaining the ordinary annihilator `(X−r)(X−1)²`.
  Sidi targets limits or antilimits; our use predicts the next finite
  sample. The cancellation principle is established. Its application
  here needs the Newtonian remainder and a separate input-error bound.
* **Validated computation.** [Perdomo, §2.1, Theorem 2.3](https://arxiv.org/abs/1507.01100)
  controls Taylor truncation and rounding for a three-body application.
  His example is periodic; the fixed-box exponential error factor in
  physical time is a poor comparison for escape. In flyryan `dcfa48c`,
  [forecast tests](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/forecast_tests.md#velocities-at-infinity)
  describe enclosing limiting velocities from outward speed and separation.
  The named `final_velocities.py` and `verify_final_velocities.py` are
  absent from that pin. These are reported results, not replayed here.
  A velocity interval of radius `δ` alone incurs a `2Tδ` contribution
  from the base's linear term; it does not supply the offset.
* **Upstream cost claims.** The [AA draft](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/fast_forecast.md)
  already proposes polynomial bit work in precision and time length for
  this launch. Its angular momentum is zero, but the general form (AA1)
  uses minimum size instead. Here `R²=2x²+2y²/3 ≥ (8/3)(1+t)²` and
  `E=9+49/3−1/2−√2 > 0`. In the [AL draft, (AL3)](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/intrinsic_length.md)
  the integral of `√κ/R^(3/2)` is therefore bounded independently of
  the horizon. Both documents label the full arguments unverified in Lean.

### A published bound that changes the baseline

[Pouly and Graça (2016)](https://doi.org/10.1016/j.tcs.2016.02.002)
give an accuracy-controlled solver for polynomial initial-value problems;
see [Definition 12 and Theorem 16](https://arxiv.org/html/1409.0451v4).
For the **nonrational** initial reciprocal length and end time use
[Bournez, Graça and Pouly (2017)](https://doi.org/10.1145/3127496),
[Theorem 6.4 in the linked manuscript](https://arxiv.org/pdf/1609.08059),
also [Pouly, Theorem 7](https://arxiv.org/pdf/1608.00135). The bound
uses the integral of `ΣP max(1,‖state‖∞)^deg P`, called pseudo-length,
and an oracle for the coefficients, initial data and times. It requires
existence on the requested interval.

**Our specialization.** Take the TB-20 unit-mass launch and
`T ≥ 0`. Write `τ=log(1+t)`, `z=1/(1+t)`, `X=zx`, `Y=zy`, `u=dx/dt`,
`v=dy/dt`, `a=1/X`, `b=1/√(X²+Y²)` with the positive root. The chain
rule and inverse-square homogeneity give the following polynomial system
with primes in `τ`:

```text
X′ = u−X                 Y′ = v−Y                 z′ = −z
u′ = −z(a²/4 + Xb³)     v′ = −3zYb³
a′ = −a²(u−X)           b′ = −b³(X(u−X)+Y(v−Y))
(X,Y,u,v,z,a,b)(0) = (1,1,3,7,1,1,1/√2).
```

The existing [flight bounds](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/Escape.lean)
give `1 ≤ X ≤ 3`, `1 ≤ Y ≤ 7`, `1 ≤ u ≤ 3`, `4 ≤ v ≤ 7` for the
constructed solution (the velocity bounds occur inside `exists_flight`).
Thus `0 < z,a,b ≤ 1`. The system has fixed dimension seven, degree five
and maximum absolute coefficient sum four. Its pseudo-length is at most
`4·7⁵ log(1+T)`. This controls a complexity parameter, not an actual step count.

For a rational `T` of bit length `H`, let `N=⌈log₂(1+T)⌉`. Recover
`B(T)=2(1+T)X(log(1+T))`. Requesting `p+N+4` fractional bits of `X`
limits the distance error to `2⁻ᵖ/8`. Add that radius and round outward
on the `2⁻⁽ᵖ⁺²⁾` grid for width at most `2⁻ᵖ`. The oracle costs are
polynomial: integer square root gives `1/√2`; range reduction to `[1,2]`
and the series `log w = 2 Σ ((w−1)/(w+1))^(2j+1)/(2j+1)` starting at
`j=0` give the endpoint and `log 2` with geometric tails. Include guard
bits for the power-of-two exponent multiplying `log 2`. This gives
polynomial bit work in `H+p` by the cited theorem. The theorem supplies
an approximation algorithm, not a Lean proof or a per-query certificate.
[LogClock](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/LogClock.lean)
now proves the initial condition, all seven derivatives, the uniform
box and the distance readout with its error factor. The coefficient
count, pseudo-length, oracle implementation and complexity inference
remain paper arguments using the external theorem.

### What the three measurements must beat

Let `S=1+T=r³s` and allocate half a target radius `ρ` to measurement
error and half to the analytic remainder. TB-20's sufficient rule then
uses common input radius `ε=ρ/(2(4r+3))`, provided the remainder fits.
At the latest measurement the scaled coordinate `X` must be supplied
within `ε/(2r²s)` under that rule. Direct evaluation only asks for
`ρ/(2S)`. The ratio is `r/(2(4r+3))`: **the jump uses about three to four
extra bits** there even though it shortens the log-time interval by
`log r`. This comparison concerns a sufficient error budget, not a lower
bound on every method. For the worked example, the latest input is at
`400 log 2` instead of `500 log 2`; the stated `2⁻¹⁸⁰` measurement
tolerance asks for 581 bits of `X` versus 567 for direct radius `2⁻⁶⁶`.
The example spends more precision than the half-budget rule requires.
The test below counts shared prefixes, clock accuracy and checks.
No exact end-to-end comparison for
this launch was identified in the sources reviewed.

**Choice for the test.** Use a common mesh of 16 rational physical-time
cells per doubling of `1+t` (a bounded step in log time), avoiding clock
rounding. Compare Perdomo's rounded Taylor steps above, flyryan's
[verified-cell clock quadrature](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/checks/src/analytic_clock.py)
and [Mathlib's approximate-trajectory bounds](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Analysis/ODE/Gronwall.lean).
Validate each proposed polynomial by bounding its full differential
equation residual, then propagate separate position and velocity errors
using the decrease in force sensitivity. This tests a sequential baseline
with logarithmically many cells, not the specific published IVP algorithm.

**Scope of the comparison.** Sidi's cancellation mechanism does not
specify our error allowance. Test the limitation of this particular
allowance too: even with exact samples, twice our analytic radius exceeds
`2^(k+10)/2^j` for `s=2^j, r=2^k`, since `8·96·2 > 1024`. Thus a
successful jump at width `2⁻ᵖ` requires `j ≥ k+p+11`. This is a limit
on the selected certificate, not a lower bound for extrapolation in general.

### Outcome and comparison with the sources

[Request.verify and Request.jump_limit](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/FlightCertificate.lean)
establish the interval guarantee from the fixed launch and the limit
`4k+p+11 ≤ j+3k` for accepted jumps. At exponent 500 the three
measurements met the original `2⁻¹⁸⁰` requirement. This computation
does not require Chazy coefficients as inputs. It pays for all earlier
cells, unlike an extrapolation analysis starting with given samples.
The [matched runs](https://github.com/stefan-ernst/three-body/blob/main/COST.md#certifying-the-three-inputs-tb-21)
save cells but still need more than three quarters of the doublings.
At exponent 29, four extra working bits nearly erased the time saving.
At exponent 120 the observed precision difference was two bits. These
are working precisions for integer polynomial residuals, not the
scaled-coordinate tolerances in the half-budget calculation above.
The published IVP result provides a complexity baseline, not a runtime
prediction for either program. The pilot does not show a new complexity
class, an asymptotic speedup or general nonsequential prediction.

## TB-22 · From the launch to the scattering coefficients

**Prior-work decision (2026-12-16).** Test a global solve for the
coefficients of the unit launch, using only the initial state. Separate
three questions: is the coefficient map defined, can we compute without
marching the nonlinear state forward, and can we avoid representing the
earlier trajectory at all?

* [Féjoz, Knauf and Montgomery, Theorems 3.3 and 5.3](https://www.ceremade.dauphine.fr/~fejoz/Articles/Fejoz-Knauf-Montgomery_2021.pdf)
  establish regularity of the asymptotic velocity on the free region
  and an inverse Dollard–Møller transformation for long-range exponents
  in `(1/2,1]` including collision singularities. Our distinct outgoing
  velocities give forward freedom. Equation (5.5) uses the actual forward
  flow in a limit. Existence and smoothness do not supply a finite
  evaluation cost. Use the TB-20 normalization of the offset rather
  than identifying it with an arbitrary modified free-flow coordinate.
* [Duignan et al., (18)–(20)](https://arxiv.org/html/1910.05871v2)
  give coefficients from linearized data at infinity. [Wu, Theorem 1](https://arxiv.org/pdf/2606.11509)
  constructs solutions on a tail with **prescribed** asymptotic data
  (preprint). [Solomon's dissertation abstract](https://doi.org/10.33915/etd.6689)
  describes a contraction construction with prescribed asymptotics; the
  repository PDF request returned HTML, so its precise launch domain
  remains unchecked. None of these statements gives the required
  quantitative inversion for our finite launch.
* In flyryan `dcfa48c`, [escape computation](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/escape_computation.md)
  starts with rational scattering parameters or rows of asymptotic
  information. The named hyperbolic tail and trace scripts are absent
  at the pin. [SpaceAnalyticPicard](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpaceAnalyticPicard.lean)
  controls iterations on a complex disk. Neither is a certified map
  from these initial positions and velocities to all three coefficients.
* Whole-arc iteration is established in orbital computation, e.g.
  [Fukushima (1997)](https://doi.org/10.1086/118404). The specific
  correction to test is [Gander and Vandewalle, (2.2)](https://www.unige.ch/~gander/Preprints/parareal.pdf):
  Parareal with ballistic coarse flow and TB-21 polynomial fine flow.
  [Gander and Hairer, Theorem 1](https://www.unige.ch/~gander/Preprints/gander_plenary2007.pdf)
  assumes equal steps and an exact fine flow; do not import that rate
  for our dyadic cells and rounded arithmetic. [pyParareal](https://github.com/Parallel-in-Time/pyParareal)
  targets matrix analysis, mainly linear IVPs. Use a balanced
  [associative scan, Blelloch §1.4](https://www.cs.cmu.edu/~guyb/papers/Ble93.pdf)
  of affine corrections to avoid a serial coarse propagation.

**Test.** Solve the finite segment as simultaneous unknowns, using
ballistic guesses from launch, then validate the final polynomials and
link mismatches independently of convergence. At shifted times `S,2S,4S`
recover the slope, logarithm per doubling and offset by the power-log
elimination above. Bound their errors with TB-20, including the
amplification by the target time. Count all sweeps, storage, ordered
checks and failed trials against one ordinary TB-21 march. This can
remove sequential force propagation, but still constructs the earlier
trajectory. It cannot demonstrate a trajectory-free coefficient formula.

For interpretation, also check the elementary uniqueness consequence of
Duignan et al. (18)–(20): divide the difference of two bounded-error
expansions first by `1+t`, then by `log(1+t)`. This tests which fixed
coefficient errors are compatible with uniform absolute accuracy. It
does not apply to a predictor that refines its coefficients per query.

**Outcome.** [The Go experiment](https://github.com/stefan-ernst/three-body/blob/main/cmd/flight/parallel.go)
and [Lean proofs](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/Scatter.lean)
obtain certified intervals for the four coefficients and use them at
exponents 120 and 127. This realizes the launch-to-asymptotics direction
numerically, rather than prescribing the asymptotic data. Unlike the
abstract inverse wave operator it returns rational error bounds. Unlike
a trajectory-free expression it constructs a full finite arc. The
[comparison](https://github.com/stefan-ernst/three-body/blob/main/COST.md#recovering-escape-coefficients-tb-22)
shows the cost of repeated fine solves, even with eight workers.
The observed iteration counts are not a convergence theorem.
`forecast_limit` bounds the reach of this error budget; the general
fixed-coefficient uniqueness argument is formalized separately.

## TB-23 · Expansion in gravitational coupling

**Decision (2026-12-16, before implementation).** Keep the initial
positions and velocities fixed. Multiplying both reduced accelerations
by `z` is varying `G` with unit masses, or equivalently varying the
common mass at `G=1`. The test is convergence **at** `z=1`, starting at
`z=0`, for the forward scattering data, not just for a finite-time IVP.

* [Duignan et al., Lemma 5.1 (34)](https://arxiv.org/pdf/1910.05871)
  integrate the first variation of the impulse along an orbit at
  infinity. That perturbation is of a full incoming/outgoing orbit.
  [Damour §II](https://arxiv.org/pdf/1912.02139) expands in Newton's
  constant for relativistic two-body scattering. Neither gives a
  radius for this Newtonian half-line launch. [Féjoz et al., §5,
  (5.12)](https://arxiv.org/pdf/2103.13717) get a contraction on a
  sufficiently late tail, using the forward flow.
* At flyryan `dcfa48c`, [generic inertia](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/generic_inertia.md)
  already splits free differentiation and gravitational perturbation.
  [Exceptional energies, CB4](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/exceptional_energies.md)
  argues local analytic dependence of scattering data on parameters
  by inverting a late-time chart. This does not quantify the disk at
  zero coupling. `SpaceAnalyticPicard` iterates in complex **time**.
* [Bessenyei and Páles, Theorem 1, (3)](https://doi.org/10.1007/s11784-020-00845-x)
  use an integral supersolution to weight a Lipschitz kernel. Adapt
  the estimate directly on the invariant domain: the force is
  Lipschitz there, not globally. [TaylorSeries.jl](https://github.com/JuliaDiff/TaylorSeries.jl)
  supports truncated jets, but the algebra alone does not bound the
  infinite-time integrals or the series tail. Mathlib 4.36 supplies
  parameter differentiation, holomorphic limits and Cauchy estimates.

**Plan.** Try to trap complex velocity iterates within `1,2` of `3,7`
for `|z|<2`. Normalize positions by `1+t`; use the integrable factor
`(1+t)⁻²` in an exponential weight. Pass to the outgoing limit and
apply Cauchy's estimates on a circle strictly beyond one. Compare
order-by-order quadrature against TB-22. Separately account for
truncation, quadrature and the cost of representing coefficient
functions; convergence alone does not give a fast evaluator.

For the numerical cross-check, [QUADPACK's infinite interval
kernel](https://github.com/scipy/scipy/blob/main/scipy/integrate/__quadpack.c)
uses `t=(1-u)/u` with Jacobian `1/u²`. Use its reversed coordinate
`r=1-u`; the Jacobian cancels the inverse-square force scaling.
For the jet powers compare [TaylorSeries.jl `pow!`](https://github.com/JuliaDiff/TaylorSeries.jl/blob/master/src/arithmetic/power.jl):
the free squared lengths are positive, so the ordinary nonzero
constant term recurrence applies. Use a fixed graded mesh and panel
integration of the linear kernel, not an adaptive quadrature error
estimate. These are unverified numerical choices.

**Outcome.** [The Lean series theorems](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/CouplingSeries.lean)
give a disk `|z|<2` at the free launch, including the limit velocity,
log coefficient and offset. This is a quantitative check for this
family beyond local dependence. [The first impulse](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/CouplingImpulse.lean)
is the half-ray counterpart of integrating a free variation, with
fixed finite launch data. Higher coefficients require only finitely
many Picard substitutions and controlled cutoffs. Unlike the TB-22
iteration no nonlinear finite-coupling arc is an input to the terms.
The [Go comparison](https://github.com/stefan-ernst/three-body/blob/main/COST.md#expanding-in-gravity-tb-23)
still samples coefficient functions over the interval. Its mesh error
dominates at moderate degree. The series does not yet settle certified
evaluation cost, general initial conditions or novelty.

## TB-24 · Algebra instead of mesh integration

**Decision (2026-12-16, before implementation).** Test a different
expansion with the same final launch. With embedding parameter `w`,
start at velocity `(5−2w,5+2w)` and multiply gravity by `w`. At zero
both coordinates are `1+5t`; at one this is exactly the TB-23 unit
problem. The new coefficients are not the derivatives at fixed velocity.

* [Panzer, §2, (2.7)](https://arxiv.org/pdf/1403.3385) gives primitives
  of rational functions times hyperlogarithms over a suitable alphabet.
  For the old free launch the one quadratic radical can be rationalized,
  but one must still manage letters, products and endpoint limits.
  [SymPy's Risch DE solver](https://github.com/sympy/sympy/blob/master/sympy/integrals/rde.py)
  treats differential-field integration. Neither gives an error bound
  for our perturbation series.
* [Yaro et al., (1)–(5)](https://www.ejpam.com/ejpam/article/download/4014/1061)
  compare Adomian and perturbation coefficients for a finite-interval
  Volterra equation with power nonlinearity. [Abbasbandy et al.,
  (2.13)](https://arxiv.org/pdf/0805.3916) deforms several quantities
  at once and assumes convergence at the target. An embedding parameter
  and order-by-order linear equations are established methods. We need
  a disk estimate for this specific Newtonian path, not an assumption
  or the TB-23 radius with different initial data.
* [Duignan et al., Theorem 4.1](https://arxiv.org/pdf/1910.05871)
  and flyryan `dcfa48c` [hyperbolic inertia, HI3](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/hyperbolic_inertia.md)
  already use convergent power-log expansions and coefficient divisors
  at infinity with scattering data. Here powers of `1+5t` and its log
  are a basis **within** an order of the launch deformation. Recover
  the coefficients from initial conditions. Mathlib provides Leibniz
  rules and parameter integrals; compare the nonzero-constant power
  recurrence in TaylorSeries.jl cited above.

**Test.** Prove a uniform disk slightly larger than one, and closure
under the primitives using monomial recurrences including the resonant
logarithm. Compare a Go implementation with TB-22. Measure cancellation
and truncation separately. Avoiding quadrature does not establish low
bit complexity.

**Outcome and comparison.** [The original moving-launch disk](https://github.com/stefan-ernst/three-body/blob/4d06a5bf2854fcf91b8247f470df642679d55660/ThreeBody/DeformDisk.lean)
reaches `|w|<21/20` uniformly in forward time. Opposite velocity
shifts cancel in the linear part of the squared leg. This verifies
convergence at the target independently of the homotopy assumption
in (2.13). It trades the stronger TB-23 disk for a simpler integrand.
The [Leibniz and root rules](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/PowerLogJet.lean)
and [monomial primitives](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/PowerLog.lean)
close on ordinary powers and logs over `ℚ(√2)`; general hyperlogarithm
machinery is unnecessary here. Unlike HI3, the recurrence takes launch
data and [returns the scattering data](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/DeformReadout.lean).
It represents every forward time by summing in deformation order, not
by assuming a large-time expansion converges back to launch. This
neither evaluates the original fixed-velocity derivatives nor establishes
novelty. [Independent comparisons and costs](https://github.com/stefan-ernst/three-body/blob/main/COST.md#power-log-recurrence-tb-24)
show cancellation and substantial high-order work; certified finite
arithmetic and matched cost remain open.

## TB-25 · Sharper bounds and faster products

**Decision (2026-12-16, before implementation).** Keep the TB-24
physical deformation and exact basis. Test a larger disk by integrating
separate force majorants rather than bounding every contribution by the
same inverse square. Test Fourier multiplication of the two row indices,
retaining the causal recurrence in deformation order.

* [Antoñana, Chartier and Murua, Theorem 1, Corollaries 1–2](https://arxiv.org/pdf/2103.12839)
  compare majorants for gravitational trajectories and improve complex
  physical-time disks and a renormalized-time strip. Their series variable
  is time, not our deformation with simultaneous velocity changes. The
  pinned [flyryan disk checker](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/checks/series/newton_disks.py)
  bounds real parts of squared gaps and inverse-cube forces on complex
  time disks over supplied cells using Arb. We need a uniform estimate
  from launch to infinity without input cells. Recheck invariance,
  the Cauchy rate and coefficient identification in Lean.
* [Lecerf and Schost](https://cs.uwaterloo.ca/~eschost/publications/LeSc:2001:fmsp.pdf)
  reduce products of total-degree series to evaluation, univariate
  products and interpolation. [Van der Hoeven, §6, Theorem 4](https://www.texmacs.org/joris/issac04/issac04.pdf)
  uses truncated Fourier transforms for quasi-linear complete products
  with suitable roots of unity. [Relaxed multiplication, §§6.3.4–5](https://www.csd.uwo.ca/~mmorenom/Publications/Relax_but_dont_be_too_lazy.pdf)
  also addresses online dependencies. Our three indices can be written
  as `(n−j,j−k,k)`. Test the simpler rectangular transform in the last
  two indices: each new order depends on solved positions at earlier
  orders. Count the online scalar convolutions and memory, not just a
  single offline polynomial product.
* [Gonum CmplxFFT](https://github.com/gonum/gonum/blob/master/dsp/fourier/fourier.go)
  supports in-place unnormalized transforms. Mathlib 4.36.0
  `Analysis/Fourier/ZMod.lean` provides exact DFT inversion via character
  orthogonality. Verify the product and no-wrap condition, then check
  floating error against direct multiplication and TB-21/22 independently.
  Neither exact inversion nor arithmetic complexity proves floating
  stability or a certified speedup.

**Grid implementation decision.** [Schost, introduction and Corollary 2](https://cs.uwaterloo.ca/~eschost/publications/SeriesProduct.pdf)
discusses Kronecker substitution for partial-degree truncations.
Pack the rectangle with stride `m` into one univariate FFT of length
`m²`. We form forces only through order `m−1`, so it suffices to
prove that the two output exponents sum to at most `m−1`. Use the
[real FFT](https://github.com/gonum/gonum/blob/v0.16.0/dsp/fourier/fourier.go)
with its nonredundant half spectrum and divide its inverse by `m²`.
Check this specialization against the original triangular convolution.

**Outcome and comparison.** Retaining the signed real part of the
ballistic shift in each perturbation estimate gave a stronger lower
bound on the squared leg. After estimating the two force terms separately
we could still integrate one common inverse-square profile. The
[new disk](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/DeformDisk.lean)
is `|w|<4/3` for every forward time. This is a sufficient radius in
the launch parameter, not an estimate of the nearest time singularity.
The [integer test](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/DeformReadout.lean)
separates truncation from the error of evaluating a finite sum.

[Packed multiplication](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/PowerLogDFT.lean)
uses the usual Fourier orthogonality argument, specialized to bounded
natural indices via `Complex.exp_eq_one_iff` and `geom_sum_mul`. This
avoids importing the full Fourier analysis dependency chain. The
online recurrence still costs `O(m⁴)` arithmetic through degree `m`:
the complete-product complexity in the literature does not directly
apply to the feedback from the differential solves. [The comparison](https://github.com/stefan-ernst/three-body/blob/main/COST.md#sharper-bounds-and-faster-products-tb-25)
shows a float64 setup speedup at larger degrees, with higher allocation
and visible cancellation. Neither the FFT implementation nor the
absolute accuracy of a distant query is certified by the product identity.

## TB-26 · Certifying the rounded power-log formula

**Decision (2026-12-16, before implementation).** Validate a rounded
candidate against the physical IVP itself. The aim is an absolute
distance enclosure including truncation and arithmetic error, not an
enclosure of each deformation derivative. Use arbitrary-precision
fixed-point integers in Go and a separate exact Lean checker.

* [Lessard and Reinhardt, Lemma 2.1 and Theorem 2.1](https://math.mcgill.ca/jplessard/ODEs_files/chebyshev.pdf)
  turn analytic ODEs into Chebyshev coefficient problems and use
  radii polynomials for a nearby fixed point. Their inverse and
  contraction estimates are problem dependent. We already have the
  physical solution and uniqueness; we need a quantitative comparison
  on an expanding ray rather than a Chebyshev existence argument.
* The pinned [WaveFiveSeal](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/WaveFiveSeal.lean)
  checks polynomial assembly and residual pricing in Lean for another
  system. [newton_disks.py](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/checks/series/newton_disks.py)
  recomputes force series, complex tails and real error propagation over
  input steps. TB-21 already verifies integer residuals in one variable
  per step. Try one bivariate table instead, in `2/U−1,2 log(U)/U`
  with `U=1+5t`, to retain signed cancellations **before** taking
  coefficient norms. Verify the full products, launch data, separation,
  inverse length, derivatives and stability independently of generation.
* [FLINT arb_poly](https://github.com/flintlib/flint/blob/main/src/arb_poly/mullow.c)
  selects classical or block ball multiplication with precision-dependent
  cutoffs. Ball products enclose arithmetic but do not by themselves
  enclose a truncated physical solution. Test cheaper untrusted rounded
  proposals (`math/big.Int`), then recompute polynomial identities with
  exact integers. Mathlib 4.36 `Real.abs_log_sub_add_sum_range_le`
  bounds the logarithm for `|x|<1`; reduce the argument before applying
  it. Check the final width, rejection cases and matched sequential cost.

**Result and comparison.** [Proposal.verify](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/PowerCertificate.lean)
proved the final enclosure for every solution of this one launch, conditional
only on the two executable checks. As in the pinned work, exact polynomial
residuals can validate an untrusted producer. Here the three defects are
bounded on a compact rectangle containing the **whole forward ray**.
The proof uses a known expanding solution, a lower bound on both candidate
speeds and a bounded exponential weight. It needs neither a numerical
inverse for a fixed-point problem nor subdivision in physical time.
This comparison argument does not transfer automatically to orbits with
close approaches. It also does not certify individual Taylor coefficients.

One degree-80 proposal gave checked widths below `2⁻³²` at `t=1` and
`2⁻¹²` at `t=2²⁰−1`. [Matched queries](https://github.com/stefan-ernst/three-body/blob/main/COST.md#checked-power-log-predictions-tb-26)
favored sequential integration for one answer. Reusing an inspected
formula is a different cost question. Neither the analytic convergence
of TB-25 nor these accepted certificates prove a bound on the work
needed for this residual test to accept arbitrary requested precision.

## TB-27 · Fitting one expansion at infinity to launch

**Decision (2026-12-16, before implementation).** Try solving for four
unknown leading coefficients from the four launch conditions, starting
from free motion. Build one total-degree table per trial. Keep the
independent TB-26 acceptance test for the **entire** forward ray.

* [Duignan, Moeckel, Montgomery and Yu, §4, Theorem 4.1](https://arxiv.org/html/1910.05871v2#S4)
  give the power-log germ for hyperbolic motion and `B=−F(A)`.
  [Wu, Theorem 1](https://arxiv.org/html/2606.11509v1#S1) constructs a
  late solution given the asymptotic velocity and offset. Neither gives
  the four numbers for our finite launch or guarantees that truncating
  this germ gives useful accuracy at launch.
* The pinned [HI3 recurrence](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/hyperbolic_inertia.md#reading-the-power-log-coefficients)
  and [HC4–5](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/escape_computation.md#from-the-recovered-data-to-an-actual-orbit)
  already describe the triangular operator and an explicit weighted
  contraction and truncation allowance on a **late tail**. These are
  draft arguments from scattering parameters. Reuse the total-degree
  solve after the affine clock change `U=1+5t`, with TB-26's Lean
  `drun`, `Curve.correct` and global residual proof for validation.
  Aim to extract checked outgoing velocity bounds from the same
  stability estimate, without trusting the fitted parameters.
* [SciPy 1.15.2 `BroydenFirst`](https://github.com/scipy/scipy/blob/v1.15.2/scipy/optimize/_nonlin.py#L841-L953)
  implements an inverse-Jacobian rank-one update. Test that update
  using fixed-point integers on four preconditioned launch errors.
  [DLMF §3.9(ii)](https://dlmf.nist.gov/3.9.ii) gives Euler's binomial
  transformation for series; [mpmath `cohen_alt`](https://github.com/mpmath/mpmath/blob/1.3.0/mpmath/calculus/extrapolation.py#L728-L753)
  targets alternating terms. Our force rows do not have a guaranteed
  sign pattern. Compare raw truncation with binomial averaging of
  partial tables as an empirical acceleration. Neither summation nor
  root finding is part of the trusted error estimate. Charge all trial
  tables and the final check, including any unsuccessful runs.

**Result and comparison.** The [Go fit](https://github.com/stefan-ernst/three-body/blob/main/cmd/powercert/shoot.go)
uses the known total-degree operator as a finite proposal, without
assuming the germ reaches the launch. At degree 40 and work 56,
the unaveraged fit failed the `t=1,p=8` width test; averaging passed.
No sign or convergence hypothesis about that averaging is needed
by [the Lean proof](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/PowerCertificate.lean).
`verify_speeds` passes the uniform velocity bounds to the limit and
certifies two of the parameters that enter the classical asymptotics.
The offset parameters used in shooting are still untrusted. `horizon`
bounds the reach of each inspected file, not the complexity of escape.
The [degree-96 run](https://github.com/stefan-ernst/three-body/blob/main/COST.md#shooting-from-infinity-tb-27)
certified 64 bits at `t=1` and 44 at `t=2²⁰−1`. Most time was spent
validating the final table. This supplements the prior tail results
with checked finite computations for one launch, not a theorem that
shooting converges for this or any larger family.

## TB-28 · Public overlap check for spatial escape

**2026-12-16. Decision: narrow the question.** There is already public
work on escape tests, formal scattering, and certified expansions at
infinity. These are not unoccupied topics. The specific comparison is:
given **both** positions and velocities at zero, with three positive
masses in space, does a finite launch test give a **quantitative order
bound** for one expansion valid from zero through the whole future?
Do not count an asymptote, a previously integrated arc, or a successful
fit as input. Separate the analysis from rounded evaluation cost.

### GitHub first

* At [flyryan main](https://github.com/flyryan/three-body-lean/compare/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec...45f94a624d9c0e048e7a31032d2c01beac459d07)
  the nine commits since the pin concern collision/measurement questions
  and documentation. The other observed branch publishes Euler ejections;
  the only listed PR was our commutator draft. Compare the pin's
  [HC4–5](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/escape_computation.md#from-the-recovered-data-to-an-actual-orbit):
  **already** a spatial power-log contraction, explicit truncation and
  evaluation on a late tail. Inputs are limiting velocities and offsets.
  [SpaceAnalyticPicard](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpaceAnalyticPicard.lean)
  iterates in complex time. The checked Burrau escape leaves a bound
  pair, a different regime.
* [bentley-14, Existence.lean](https://github.com/bentley-14/collinear-beam-density/blob/b4f737cd6b74374f5d8d4e511b490c21bf4868ca/lean/CollinearScattering/Existence.lean)
  is closer than the beam headline suggests. `Setup` assumes free-line
  separation `κ(R+|t|)` and two quantitative smallness tests.
  `exists_fixed` uses a half-contraction on weighted trajectories.
  `exists_scattering_solution` fixes `q(0)` and **incoming** velocities
  at minus infinity, in the plane. Its open image is in velocity space,
  not a degree budget for a finite IVP. [The associated numerics](https://github.com/bentley-14/collinear-beam-density/tree/b4f737cd6b74374f5d8d4e511b490c21bf4868ca/numerics)
  use validated integration outside Lean for additional beam results.
* [jspaulding42, fixed-point lemma](https://github.com/jspaulding42/three-body-regularized-atlas/blob/a51b5d9a1d6c17986b9d1e7866497ec004b04e4a/docs/hyperbolic-scattering-fixed-point-convergence-lemma.md)
  corrects `vt−A(v) log t+c` by integrating from infinity with prescribed
  distinct `v` and offsets `c`. Its [endpoint code](https://github.com/jspaulding42/three-body-regularized-atlas/blob/a51b5d9a1d6c17986b9d1e7866497ec004b04e4a/three_body_symmetry/escape_endpoint.py)
  distinguishes scattering tails from homothetic launch data. Its finite
  continuation chains address another cost model. Do not reimplement
  either as a claimed new escape construction.
* [Maderna–Venturelli 1.1](https://doi.org/10.4007/annals.2020.192.2.5)
  has a [Lean formalization](https://github.com/SkidanovAlex/leaneval-deepseek/blob/1c9573f094ae097630c155731b11519d3ce27e52/annals_viscosity_solutions/Submission.lean):
  initial positions, energy and asymptotic shape, not prescribed launch
  velocities. The two atp89 projects address [rigidity](https://github.com/atp89/three-body-partial-rigidity)
  and [differential order](https://github.com/atp89/planar-three-body-order).
  [OrbitAR7](https://github.com/OrbitAR7/PicardChebyshevNRHO.jl/blob/HEAD/src/mcpi.jl)
  propagates a restricted problem by successive Picard–Chebyshev segments;
  [prin-rs](https://github.com/Ma1achy/prin-rs/blob/HEAD/src/chazy.rs)
  classifies integrated snapshots.

### Literature and limits of the check

[Féjoz–Knauf–Montgomery, Def. 1.9 and Thm 2.2](https://www.ceremade.dauphine.fr/~fejoz/Articles/Fejoz-Knauf-Montgomery_2021.pdf)
already give a forward-invariant free region and two-sided linear separation
estimates from phase-space inequalities. Their eventual-entry result is
stronger than a sufficient-only launch test for classifying motion.
[Duignan et al. 4.1](https://arxiv.org/abs/1910.05871) and
[Wu, Thms 1, 2, 4](https://arxiv.org/abs/2611.11945) give convergent
expansions for sufficiently late times; Wu also constructs minimizing
motions with prescribed profiles. [Nagy's draft, §11](https://thalens.org/papers/phy_exact_3body_solution/)
explicitly makes uniform planar windowing conditional. None of these
statements supplies the above launch-to-order implication.

Search trail: GitHub repository/README searches for `three-body` and
`n-body` with `language:Lean`, `Chazy`, `Sundman`, `Picard`, `hyperbolic
escape`, `power-log` and `homotopy` with three-body terms; code searches
including `Chazy hyperbolic scattering in:file`, `power-log three-body
in:file`, `Newtonian hyperbolic extension:lean`; issue/PR searches for
`"three-body" "Chazy"` and `"hyperbolic escape" "three-body"`. Checked
branches and issue/PR lists for flyryan, bentley-14, jspaulding42 and
both atp89 repositories, plus visible forks of the first three. Also
searched OpenAlex and the web for N-body scattering, analytic expansions
and homotopy, then inspected the cited sources. This is a dated sample,
not an audit of every proof or branch. Even this repository was absent
from some matching code searches. Index lag, result caps, different
terminology, closed or private work and unpublished plans preclude a
negative guarantee. Recheck before extending the claim or publishing;
no priority claim.

## TB-29 · Spatial launch to approximation order

**Decision before implementation.** Adapt TB-23–25's deformation in a
parameter, not physical time. Test `U=1+5t`, initial positions `P`,
velocities `5P+z(V−5P)` and gravity `z` at `|z|<2`. Seek a uniform
ball for the velocity correction and normalize the position by `U`.
Use the [Mathlib Schwarz lemma](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Analysis/Complex/Schwarz.lean)
on a larger complex force ball, then integrate the `U⁻²` decay.
Target an explicit all-time Taylor error from the finite IVP alone
with independent spatial perturbations. The closest fixed points
above use different boundary data. This test does not settle the
convergence of TB-27 shooting, power-log coefficient production for
general inputs, or computational cost.

**Result and second overlap check (2026-12-16).** The [spatial theorem](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/SpatialPrediction.lean)
proves openness and exhibits nonplanar relative motion for every
positive mass triple at a suitable scale. With the [explicit finite
launch hypotheses](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/SpatialForce.lean)
it gives a [global solution](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/SpatialNewton.lean)
and a full distance width `≤ Rt/2ⁿ` after `n` terms for every pair
and every `t ≥ 0`. This bounds exact Taylor truncation. TB-31 below
addresses coefficient generation separately from bit cost.

* A second pass using `Chazy extension:lean in:file` found a closer
  antecedent inside the Maderna–Venturelli submission:
  [ChazyTube.lean](https://github.com/SkidanovAlex/leaneval-deepseek/blob/1c9573f094ae097630c155731b11519d3ce27e52/annals_viscosity_solutions/Submission/NBody/ChazyTube.lean).
  `invariant_tube` and `exists_asymptotic_velocity_of_tube` take an
  existing solution on `[t₁,∞)`, force and noncollision hypotheses on
  a real ball, and small position/velocity errors. They control the
  motion and its limiting shape. A shift of time alone is no distinction.
  What we sought here is the **complex parameter radius and explicit
  finite-launch distance order**. Neither that source nor the beam
  contraction above provided this bound in the inspected statements.
* [Nagy's N-body draft](https://thalens.org/papers/phy_nbody_latent_solution/paper.pdf)
  distinguishes smooth periodic seams from general windows (Thms 1,
  3 and 6). The [Padé draft](https://thalens.org/papers/phy_practical_pade_3body/paper.pdf)
  assumes a minimum separation on a solution interval and chains
  expansions in time. I did not locate the claimed Lean artifacts by
  filename. [PaperLib's TaylorRecurrence](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/NumericalAnalysis/TimeIntegration/TaylorRecurrence.lean)
  is relevant general coefficient algebra to compare before TB-31.
* [Liu's preprint](https://zenodo.org/records/20398510), §§4.1 and
  4.4, starts Algorithm 4.8 with a two-body reference solution,
  advances a homotopy by predictor/corrector steps, and can return
  “maximum steps exceeded”. Lemma 4.9 invokes Assumptions 3.11–3.13.
  The stated operation count depends on homotopy steps and time samples.
  This is an important precedent for parameter continuation; it differs
  from a single disk about free dilation with an advance term count.
  Checked the PDF text, not the preprint's proofs or benchmarks.
* The GitLab public project search for `three-body`,
  `threebody`, `Chazy` and `celestial mechanics` was metadata only.
  Rechecked flyryan through `4c5434b` (further documentation), bentley-14
  and jspaulding42. No exclusion of parallel work follows from this search.

## TB-31 · Spatial coefficient generation

**Decision (2026-12-16, before implementation).** Reuse the TB-24
monomial primitives and TB-29 disk. Prove a finite recurrence for the
actual spatial coefficients, with a degree bound over the field generated
by launch entries and initial lengths. Separate the number of monomial
slots from expression size, precision and evaluation costs.

* GitHub code searches included `"three-body" "Taylor recurrence"`,
  `"power-log" "Newtonian"`, `"Chazy" "recurrence" "scattering"`,
  `"homotopy" "three-body" "convergent series"` and `"iteratedDeriv"
  "Chazy" extension:lean`. Checked branches and open issues/PRs of
  the TB-28 leads, PaperLib and the following projects, and visible
  forks of the dynamics leads. The [hyperchoreography manuscript](https://github.com/lycium/hyperchoreography/blob/19d3e8b97c5f56e8c958a68e5cf1fbb391b82fb1/paper/hyperchoreography.tex)
  already uses the squared-distance and power recurrences for spatial
  pair forces, with interval time steps for shooting. [Senamakel's
  flow layer](https://github.com/senamakel/three-body-problem/blob/24eee6bd4975d784b3ac878602e35c2633425b14/three_bodies/leaves/b4-t-termination-flow-chazy-escape.md)
  studies computability under a separation promise and explicitly
  identifies unformalized steps. [Chamo and Eliaz](https://github.com/zozo123/threebody-closing-the-open)
  continue planar periodic orbits. No equivalent all-time spatial
  launch recurrence identified in this sample.
* [PaperLib](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/NumericalAnalysis/TimeIntegration/TaylorRecurrence.lean)
  uses the same Lean release. `taylorCoeff_mul`, `taylorCoeff_inv`
  and `taylorCoeff_rpow_const_comp_succ` cover normalized jets (the
  last for positive real bases). Use Mathlib's Leibniz rule as in
  TB-24 for unnormalized complex derivatives; the extra work is the
  finite representation of their time dependence and its connection
  to the actual fixed point. The generic arithmetic is established.
* Rechecked [flyryan HC4–5](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/escape_computation.md),
  [the atlas tail](https://github.com/jspaulding42/three-body-regularized-atlas/blob/a51b5d9a1d6c17986b9d1e7866497ec004b04e4a/docs/hyperbolic-scattering-fixed-point-convergence-lemma.md)
  and [Wu, proofs of Theorems 1–2](https://arxiv.org/pdf/2611.11945).
  Power–log rows and force coefficient recurrences at infinity already
  exist. Here the expansion index counts derivatives of the **launch
  deformation**. The time rows occur inside each derivative and must
  work down to zero without fitting any scattering data.

**Result and recheck (2026-12-16).** [The verified generator](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/SpatialRecurrence.lean)
uses the same differential power identity as hyperchoreography and
PaperLib, with binomial weights because the table holds derivatives.
The [collected readout](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/SpatialReadout.lean)
now has the TB-29 width guarantee. It uses only the finite launch,
arithmetic, initial square roots, one shared logarithm and a final
distance square root. The degree bound gives a triangular table,
not a bound on the cost of generating or rounding it. Repeated the
GitHub recurrence and Chazy searches, checked current heads of the
closest implementations and revisited [Duignan et al., §4](https://arxiv.org/html/1910.05871v2#S4).
The distinction from the scattering expansions is still the finite
initial data and advance error order for every forward time. No claim
of priority or faster evaluation follows.

## TB-30 · Where the spatial guarantee stops

**Decision (2026-12-16, before implementation).** Separate the boundary
of a sufficient inequality from a genuine obstruction to the method.
On a spatial family with two speeds, eliminate the scale in TB-29,
then allow a positive change of time units and transfer the finite
query back to physical time. On the negative side test a necessary
condition for a bounded holomorphic family of normalized positions on
a disk through `z=1`: an interval of negative-energy real launches
would force some normalized edge to vanish in every large-time limit.
Try compactness and the analytic identity theorem on the **product**
of the three squared lengths, without assuming a fixed short pair.
This would concern a uniform complex representation, not pointwise
divergence at a particular real time or the classification of capture.

* GitHub searches: `three-body escape basins in:readme`, code for
  `three-body Galilean scaling` and `negative energy escape` in Lean,
  `free region n-body hyperbolic`, `Chazy Vitali scattering`,
  `three-body analytic continuation negative energy`, and issues/PRs
  for three-body homotopy and normal families. Checked live branches,
  open issues/PRs and forks of the main basin leads, prin-rs, flyryan
  and the atlas. [Das's velocity grid](https://github.com/anshu4321/fractal-basins-3bp/blob/15cb16a1f845312958dd686f6666aa0bf010b3e6/experiments/orbit_discovery/extract_basin_map_cpu.py)
  integrates a planar collinear start to a cutoff (also inspected the
  follow-up branch's equilateral results). [Nicky-AC](https://github.com/Nicky-AC/tres-cuerpos-mapa-de-escape/blob/b8809be5339a06ca4ba6d348d25a754488669d3c/tres_cuerpos/simulacion.py)
  maps free-fall escapes; [Loughran](https://github.com/alex-loughran/threebody-committor/blob/bd7cb1341b28c764ca076cd572197da4ce853a1d/experiments/09_learn_threebody_committor.py)
  studies outcome probabilities. [prin-rs](https://github.com/Ma1achy/prin-rs/blob/57a7f5e7f18139b5825290bfedae918530a00adb/src/chazy.rs)
  explicitly separates snapshot labels from energy exclusions.
  Do not replicate these outcome maps as a convergence test.
* The [pinned foundation](https://github.com/flyryan/three-body-lean/tree/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody)
  already has `EscapeUnits` (similarity), `SpaceFlyoutFour` and
  `SpaceFlyoutCoulombUnbounded` (negative-energy short pairs and
  persistent pairs under additional hypotheses), and `CompactCurves`
  (compactness by a common modulus). Its negative-decision draft
  concerns collision/decision problems. [ChaosExtensions](https://github.com/paulklemstine/Lean/blob/97c0b27619bf5070a44d5eda332784c5f979af6a/Catalog/Physics/Chaos/ChaosExtensions.lean)
  proves a virial obstruction to eternal boundedness. Neither scaling
  nor the energy exclusion itself is the question here.
* Rechecked [Féjoz–Knauf–Montgomery, 1.9–1.12, 2.2](https://www.ceremade.dauphine.fr/~fejoz/Articles/Fejoz-Knauf-Montgomery_2021.pdf),
  [Duignan et al., 3.1, 4.1](https://arxiv.org/pdf/1910.05871),
  [Moeckel](https://arxiv.org/abs/2602.17506) and
  [Nagy §11](https://thalens.org/papers/phy_exact_3body_solution/paper.pdf).
  Free regions and analytic behavior near hyperbolic infinity are
  established; a uniform complex **time** window is a different
  hypothesis. The GitHub and OpenAlex sample did not identify a
  matching launch-parameter obstruction. This is not a priority claim.

**Result and recheck (2026-12-16).** [The disk obstruction](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/SpatialObstruction.lean)
requires nonnegative energy even at intermediate real parameters.
The proof needs only time-uniform bounds on each smaller parameter
disk and applies to any [uniformly bounded normalized coefficients](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/SpatialDisk.lean)
representing the interior real problems. [Changing rates](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/SpatialRate.lean)
can certify and obstruct different expansions of one physical orbit.
The [exact two-speed boundary](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/SpatialBoundary.lean)
is for a sufficient test, not an escape basin. Repeated code searches
combining Chazy, holomorphic, asymptotic velocity and negative energy,
and checked current flyryan, Das and prin-rs heads. In particular,
the pinned [exceptional energies draft, CB4](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/exceptional_energies.md)
already uses bounded holomorphic functions, Schwarz and analytic
parameter dependence on hyperbolic tails. That local construction
does not require continuation along our launch deformation through a
negative-energy interval. This distinction is about the domain of one
representation, not an obstruction to all methods of prediction.

## TB-32 · Rounded spatial distances

**Decision (2026-12-16, before implementation).** Generate the spatial
deformation in Go with collected rows as in TB-31, but verify the
rounded result independently against the spatial IVP. Reuse TB-26's
integer bivariate products, derivatives and logarithm. Check all nine
accelerations, three pair weights and the launch on the whole forward
ray. Use TB-29's force bound and contraction region to control the
error, then include the Euclidean readout and full requested width.
This can certify a particular proposal without a rounding theorem for
every intermediate row or an advance work bound.

* Refreshed GitHub code, repository and issue/PR searches for Chazy,
  power-log residuals, validated three-body scattering and interval
  arithmetic in Lean and Go. Inspected branches, open issues/PRs and
  visible forks of flyryan, leaneval-deepseek, hyperchoreography and
  spatial7-v2. [Taylor integration](https://github.com/lycium/hyperchoreography/blob/19d3e8b97c5f56e8c958a68e5cf1fbb391b82fb1/src/taylor.hpp)
  uses pair differences, squares and powers, but steps through time for
  choreography shooting. [LimitShape](https://github.com/SkidanovAlex/leaneval-deepseek/blob/896822d055dbaee35de1ca04cf46c2bf203000c9/annals_viscosity_solutions/Submission/NBody/LimitShape.lean)
  treats asymptotic velocities of calibrating curves;
  [spatial7](https://github.com/ivan-fr/spatial7-equal-mass-central-configurations-v2/tree/a389860bec599e815b494c7a43cf71dc03c60ccc)
  certifies static central configurations. The pinned foundation's
  `hyperbolic_inertia` concerns identification from traces, not rounded
  evaluation. Rechecked `WaveFiveSeal` and `checks/series/newton_disks.py`
  [compared in TB-26](#tb-26--certifying-the-rounded-power-log-formula):
  the latter bounds residuals and tails over input steps.
* Revisited [Lessard–Reinhardt §2](https://math.mcgill.ca/jplessard/ODEs_files/chebyshev.pdf)
  (Chebyshev coefficients and a nearby fixed point) and
  [Duignan et al. Thm 4.1](https://arxiv.org/pdf/1910.05871) (asymptotic
  data at hyperbolic infinity). Neither alone prices a rounded physical
  query from a finite rational launch. No matching checker identified
  in this sample; no exclusivity or priority inference.

**Result and recheck.** [Plan.verify](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/SpatialCertificate.lean)
checks a rounded all-time formula from a finite rational spatial launch,
including the log, coordinate and Euclidean length readout. At the
unequal-mass example's `T=1048575`, degree 12 sufficed for all three
distances at 64 bits using a posteriori defects. The 87-term advance
estimate concerns an exact truncation instead. The [replay](https://github.com/stefan-ernst/three-body/blob/main/COST.md#rounded-spatial-distances-tb-32)
also checks a fractional-mass case. Rechecked the flyryan, Lycium
and leaneval heads and searches for Chazy/inverse-cube and power-log
residuals, including issues and PRs. As with the pinned residual work,
the generator is untrusted. Unlike stepwise Taylor certification,
one polynomial defect bound covers the forward ray, with a readout
budget that grows with physical time. No general bit-cost result follows.

## TB-16 · Matched horizon experiment

**Decision (2026-12-16, before implementation).** Compare TB-32 with
sequential Taylor integration on the **same** spatial launch. Reuse
the normalized pair-force checks and price both the position and
velocity equation defects. Let physical step sizes grow geometrically,
landing exactly at the requested powers of two. Carry a continuous
rounded polynomial chain and prove an error envelope in Lean. Charge
generation, inspection and readout for both cold and shared-prefix
queries, check dyadic containment and overlap, and retain TB-19's
parabolic cubic as a separate control. This is an implementation
comparison, not a lower bound or a claim to a new integration method.

* Refreshed GitHub code, repository, issue and PR searches for interval
  Taylor, Chazy forecasts, validated integration and three-body benchmarks.
  Checked branches, open issues/PRs and visible forks for flyryan,
  CAPD, Shadowhusky, senamakel, bentley-14, Principia and the regularized
  atlas. [Shadowhusky](https://github.com/Shadowhusky/three-body/blob/1ff679cc77bab43ce6cf255d43176a5af4c600b5/research/proof.py)
  uses Arb Taylor enclosures and Krawczyk for symmetric relative periodic
  orbits. [senamakel](https://github.com/senamakel/three-body-problem/blob/24eee6bd4975d784b3ac878602e35c2633425b14/three_bodies/leaves/b4-x-integration-validated-flow.md)
  explicitly labels the flow applications conditional. The
  [atlas](https://github.com/jspaulding42/three-body-regularized-atlas/tree/a51b5d9a1d6c17986b9d1e7866497ec004b04e4a)
  checks supplied planar chains; Principia's Chazy document concerns
  classification. These are different outputs.
* [CAPD::DynSys](https://arxiv.org/pdf/2010.07097) and
  [OdeSolver](https://github.com/CAPDGroup/CAPD/blob/99f53fd7a6fb9087c9f83f7e1ce15c2fbcc138bb/capdDynSys/include/capd/dynsys/OdeSolver.hpp)
  combine validated one-step solvers and step control. [Biscani–Izzo](https://arxiv.org/pdf/2105.00800)
  benchmark high-order floating-point Taylor integration, not a proof
  of a prescribed enclosure. The pinned foundation already provides a
  [dyadic Picard-tube/Taylor solver](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/checks/src/validated_three_body.py),
  [shared series](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/Reuse.md)
  and a fast-forecast draft (Theorem AA, see TB-10). A baseline should
  reuse its prefix and exploit expansion too. We did not find this exact
  head-to-head in the sample; this does not establish exclusivity.

**Recheck.** Searching for `three-body validated Taylor horizon` in
Lean also turned up LeanPool's [FigureEight checker](https://github.com/LeanPool/lean-pool/blob/e1ecfb114478020a885a4484e07c2359cb5e677c/LeanPool/FigureEight/Checker.lean)
and [step and run soundness](https://github.com/LeanPool/lean-pool/blob/e1ecfb114478020a885a4484e07c2359cb5e677c/LeanPool/FigureEight/Soundness/Step.lean).
It already checks integer interval Taylor steps, with a Picard box,
`2^80` scale, regularized planar flow and fixed steps in the shooting
run. [jacobrsullivan/3body](https://github.com/jacobrsullivan/3body)
investigates lift-integrability obstructions. Checked the repositories,
branches, visible forks and issue/PR results; these are different tasks.
Rechecked flyryan at `4c5434b` (`validated_step` uses an order-plus-one
tube remainder) and the pinned `SpaceSharedFast.all_queries` theorem
(a shared series budget for a window under nonzero angular momentum).
Neither a validated chain nor reuse is new. Our [chain proof](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/ChainCertificate.lean)
uses variable physical spans and full polynomial defects, with an
expansion-specific invariant on both state components. The [mesh proof](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/ChainMesh.lean)
counts steps, not the cost of obtaining acceptable rounded polynomials.

**Result.** The [matched measurements](https://github.com/stefan-ernst/three-body/blob/main/COST.md#matched-spatial-horizons-tb-16)
favor the direct formula for both one answer and the 22-time grid
through `2²⁰` at 64 bits on this launch. Most time went into checking
the proposals. At time 1 and 128 bits the sequential implementation
won; at 256 bits the direct checker exceeded the 20 s budget but
accepted the same proposal on a longer replay. This compares our
two implementations, not CAPD, flyryan or an optimal
solver. It establishes neither a uniform speedup nor a new complexity
class. Public searches cannot exclude parallel work.

## TB-33 · Direct predictions through a flyby

**Decision before implementation (2026-12-17).** Free-flight tubes
and Picard iteration are established. Narrow the test to a finite
spatial IVP with an initially approaching pair. Seek an explicit
all-forward error budget and a **finite arithmetic construction**,
without supplying velocities at infinity, estimating an entry time,
sampling the trajectory, or marching short arcs. Try enclosing the
normalized free line `(P+tV)/(1+5t)` using a separating linear
functional per pair. Reuse TB-29's force bounds at the moving center.
Replace reciprocal square roots inside Picard steps by polynomial
Newton iterates and apply TB-31's exact power-log primitives. Even if
this works the representation may grow prohibitively; no speed claim.

* GitHub first: searched code, READMEs and issues/PRs for straight-line
  and ballistic scattering, Picard, Chazy, free flight, hyperbolic
  escape, gravitational coupling, and polynomial inverse square roots,
  including Lean. Rechecked branches, open issues/PRs and visible forks
  of flyryan, bentley-14, the regularized atlas, leaneval-deepseek,
  hyperchoreography, senamakel and PicardChebyshevNRHO. Principia
  [PR 357](https://github.com/Ma1achy/Principia/pull/357) still marches.
  [OrbitAR7's implementation](https://github.com/OrbitAR7/PicardChebyshevNRHO.jl/blob/main/src/mcpi.jl)
  propagates a restricted problem using nodal samples on segments.
  [Lycium](https://github.com/lycium/hyperchoreography/blob/19d3e8b97c5f56e8c958a68e5cf1fbb391b82fb1/paper/hyperchoreography.tex)
  validates Taylor steps in shooting. [Moroz et al.](https://arxiv.org/pdf/1603.04483)
  analyze the standard inverse-square-root iteration with a floating-point
  seed; here we need a uniform polynomial on a whole distance range.
* Closest: [bentley-14, Setup and exists_scattering_solution](https://github.com/bentley-14/collinear-beam-density/blob/b4f737cd6b74374f5d8d4e511b490c21bf4868ca/lean/CollinearScattering/Existence.lean)
  already control a tube around free lines, including flybys, by
  contraction. They give a planar two-sided solution from positions
  at zero and velocities at **minus infinity**. [Féjoz–Knauf–Montgomery](https://www.ceremade.dauphine.fr/~fejoz/Articles/Fejoz-Knauf-Montgomery_2021.pdf)
  Def. 1.9 requires positive radial pairing in their final free region;
  Thm 2.2 gives eventual entry, not a direct finite query through the
  earlier approach. [Duignan et al. §4](https://arxiv.org/pdf/1910.05871),
  [the atlas](https://github.com/jspaulding42/three-body-regularized-atlas/blob/a51b5d9a1d6c17986b9d1e7866497ec004b04e4a/docs/hyperbolic-scattering-fixed-point-convergence-lemma.md)
  and [pinned HC4–5](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/escape_computation.md#from-the-recovered-data-to-an-actual-orbit)
  give local expansions/constructions at infinity from scattering data.
  No equivalent launch-to-finite-expression bound for this test found
  in the reviewed sample. This does not establish priority.

**Budget refinement.** The first geometric estimate for inverse roots
checks, but already asks for 246 Newton steps at `B=16R,n=1`. Keep
the polynomial update and bound its squared residual instead. Quadratic
convergence is standard: compare Moroz et al. §4.2 (4.15) for relative
error and [HexTruncatedSeries/Sqrt.lean](https://github.com/leanprover/hex-truncated-series/blob/13538d912d30badceecc8beac9e4e78d1b10f0f4/HexTruncatedSeries/Sqrt.lean)
for doubling agreement of formal series with a supplied constant root.
Here the squared length varies over a real interval, and a single
constant seed must work even at the worst endpoint. Need a uniform
inequality after finitely many steps, not formal agreement at zero.

**Result and recheck.** [The proof](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/FlybyPrediction.lean)
starts at a finite IVP, certifies a global solution, and builds finite
power-log approximations of width `Rt/2ⁿ` using `n` Picard rounds and
`m` inverse-root steps satisfying `3(1−(R/(2B))²)^(2^m) ≤ 1/(8·2ⁿ)`.
The [example](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/Examples/FlybyExample.lean)
works at suitable scale for any positive mass triple. One distance
starts at `4R` with derivative `−20R`, falls below `3R` by `t=0.1`,
and exceeds `4R` from `t=2` onward. Thus it is outside both the old
positive-rate test and FKM's final free region **at launch**. This
does not contradict eventual entry. Rechecked bentley-14 and flyryan
heads (`b4f737c`, `4c5434b`): the respective mixed incoming and
late-tail data distinctions still apply. A `Picard` + `Chazy` +
`power-log` code hit was an arXiv metadata archive. The comparison
supports proceeding on the finite quantitative question, not claiming
priority for flyby existence, Newton iteration or direct series.
The [degree bounds](https://github.com/stefan-ernst/three-body/blob/main/COST.md#direct-flybys-tb-33)
are prohibitive even after refinement. This is a sufficient class,
not a test for all eventual escapes or a fast rounded algorithm.

## TB-34 · Is the existing spatial result already being done?

**Scope (2026-12-17).** Check TB-29/31/32/16 themselves, independently
of the flyby extension. Separate three questions; a prior theorem need
not mention Lean, use our constants or reproduce our benchmark to count.

1. Does a sufficient open set of ordinary spatial Newtonian IVPs, with
   complete finite launch and positive masses, admit an all-forward
   approximation **in physical time** from launch alone with a geometric
   order bound like `width ≤ Rt/2ⁿ`?
2. Can the coefficients be generated without a trajectory or asymptotic
   inputs, using a finite recurrence with power-log readout? In TB-31,
   `n` counts **deformation** terms, not time powers or bit operations.
3. Is there also an independently checked rounded all-ray formula
   and a matched verified comparison against shared sequential prefixes?
   The observed speed ratios are implementation measurements, not
   mathematical novelty and not part of the test for (1) or (2).

**Strong overlap.** [Antoñana, Chartier, Makazaga and Murua](https://arxiv.org/pdf/2001.01221)
Thms 2–3 and Remark 9, and [Antoñana, Chartier and Murua](https://arxiv.org/pdf/2103.12839)
Thms 1–3, Cor. 2 and Remark 4 already start with finite spatial
positions and velocities and give global series via an analytic strip
and conformal map. They cover much broader data. Their clock depends on
the state; the physical-time disk is local. The strip bound is not a
geometric order estimate in the gravity/velocity parameter for a
given physical time. [Benhadj-Djilali's 2026 preprint](https://doi.org/10.33774/coe-2026-f68fq)
explicitly separates the global disk (Riemann map not evaluated)
from the constructive evaluator (§7: interval Taylor steps, endpoint
restart, time inversion and certificate enumeration). Read the paper;
did not verify the proofs or run the attached solver. Do not claim
first global series, first finite-launch solver or first certification.

**Other active lines.** [Wu](https://arxiv.org/pdf/2606.11509) and
[Wu, Thms 2 and 4](https://arxiv.org/pdf/2611.11945) construct from
prescribed asymptotics or prove a local analytic form at infinity.
[Berti, Polimeni and Terracini](https://arxiv.org/pdf/2604.14948) prescribe
initial configuration and asymptotic direction, not both finite
positions and velocities. [Moeckel](https://arxiv.org/pdf/2602.17506)
studies which asymptotic shapes scatter to which in the isosceles
problem. Compare TB-28–33 above for the free region, power-log tails,
homotopy and certification work. The closest public code/manuscript
lead remains flyryan: `escape_computation.md` on main at `4c5434b`
matched the pin byte for byte. HC4–5 prices a **late** power-log
expansion from limiting velocities and offsets. The shared-window
theorem uses a table of short series. Neither is the TB-31 recurrence.

**Search record and limits.** In addition to TB-33's repository checks,
searched GitHub code, READMEs and issue/PR text for combinations of
`power-log`, `Chazy`, `all-time`, `direct prediction`, `homotopy`,
`coupling expansion`, `truncation`, `escape` and `three-body`. Also
sampled branches, issues/PRs and visible forks of Principia, CAOS_RESEARCH,
Deep0Thinking, p-dirac and spatial7-v2. Some Chazy hits were central
configurations or lunar precession. One combined code query returned
503 even on retry. Searched OpenAlex works (including recent preprints
and dissertations), awards and indexed citing works of the two series
papers and Duignan et al.; followed leads via Crossref, arXiv and
Cambridge. Terms included `hyperbolic motions`, `expansive solutions`,
`powers of the gravitational constant`, `convergent series`, `homotopy
analysis`, `gravitational three-body scattering` and `celestial mechanics`.
The [Polimeni thesis](https://hdl.handle.net/11583/3009443) was metadata
only (PDF 403); the related paper above was accessible. Zenodo blocked
the Liu re-fetch; see TB-29's earlier reading. Index coverage is partial.

**Conclusion.** No inspected source or public project description
identified the same launch-to-order and finite physical-time construction,
nor the full checked comparison. This is a candidate contribution,
not evidence nobody else is doing it. No inference about private work,
unindexed sources or priority. Continue TB-33; frame the claim around
the precise input, representation and error bound.

## TB-35/36 · What can be removed from the launch test?

**Review before implementation (2026-12-17).** Rechecked GitHub
code, projects and issue/PR text for `complete hyperbolic escape`,
`Chazy`, `Picard`, `asymptotic velocities`, `nonsequential`,
`truncation`, `residual` and Bernstein orbit propagation. Reviewed
public branches, issue/PR and fork lists for flyryan, senamakel,
the regularized atlas, bentley-14 and Principia. The senamakel
[coverage note](https://github.com/senamakel/three-body-problem/blob/main/three_bodies/leaves/CORE-c4-t3.md)
discusses a Sitnikov test and classification, not a uniform physical
distance approximant. Checked the seven-paper release on flyryan main:
[Escape, Thm 1](https://github.com/flyryan/three-body-lean/blob/421224c29672263f69e7c91c346b84d564590b78/papers/reading/Escape.pdf)
certifies **one** departing body with a bounded binary by controlling
remaining torque; its examples validate a finite flight. Important
for a later binary project. [Inertia](https://github.com/flyryan/three-body-lean/blob/421224c29672263f69e7c91c346b84d564590b78/papers/reading/Inertia.pdf)
recovers a motion from a collision jet. Rechecked the pinned HC4–5
tail, FKM Def. 1.9/Thm 2.2, Duignan et al. Thm 4.1 and Antoñana et al.
Thm 3 (links above). Eventual entry does not supply the earlier
flight. Late expansions require scattering data; the majorant series
uses a state clock. The earlier results warrant a focused manuscript
with the narrower claims in TB-34 and with the TB-33 size caveat.

**Method comparison.** Also searched OpenAlex for Picard propagation,
hyperbolic motion, global series and Bernstein IVP methods.
[Bessenyei–Páles](https://arxiv.org/pdf/2001.07538) already give weighted
contraction arguments for Volterra equations; [Mathlib](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Analysis/SpecialFunctions/Bernstein.lean)
already proves the basis probabilities, variance and uniform approximation.
[OrbitAR7](https://github.com/OrbitAR7/PicardChebyshevNRHO.jl/blob/main/src/mcpi.jl)
uses segmented Picard iteration on a restricted problem. No inspected
source supplied the following combination; no priority conclusion.

**Decision.** Test a clipped inverse cube approximated by a Bernstein
polynomial of squared length, and an exponential weight in `t/(1+5t)`
for whole-curve Picard. Use TB-33's power-log integration. Aim first
for a quantitative theorem conditional on bounds on normalized pair
distances, then check when those bounds exist. In particular, distinct
limiting velocities are stronger than mere divergence of all distances.
An unknown bound is not a computable launch test: track the difference
between a convergent launch-only sequence and certified stopping.

**Stopping test, before implementation.** A second GitHub search on
`first exit`, Picard and hyperbolic escape found the senamakel
[flow leaf](https://github.com/senamakel/three-body-problem/blob/24eee6bd/three_bodies/leaves/b4-t-termination-flow-chazy-escape.totum.py)
and [step kernel](https://github.com/senamakel/three-body-problem/blob/24eee6bd/three_bodies/leaves/b4-x-integration-validated-flow.totum.py):
Taylor chains with local Picard inclusions, with some facts marked
`sorry`. Pinned [PositiveTime.guard_safe](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialPositiveSafety.lean)
guards a Sundman size floor, not every physical normalized edge.
Mathlib already has continuous induction on a closed interval. Try it
with independent evaluations of a single trial formula on a finite
grid in `1−1/√(1+5t)`. A bound on the derivative of `Uv−5x` should
control the variation between checks, including the last infinite
tail. Count the grid in setup, even though no state propagates.

**Result and interpretation.** [ClippedComplete](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/ClippedComplete.lean)
proves two different completeness statements. On any promised ordinary
compact arc a finite trial and guard meeting the requested width exist.
Given a global ordinary solution, *one* guard covers the entire ray iff
each pair distance divided by time tends to a positive finite limit.
`AllGuard.forecast` refines order after setup. The weaker condition
that all distances diverge does not suffice for the all-ray theorem.
The proof certifies a prediction conditional on existence; it does
not construct a global solution from an arbitrary passing guard.

Rechecked flyryan main at `421224c2`, FKM 2.2 and the combined GitHub
searches after the proof. The atlas-coelestis hit was a census and
the flyryan hyperbolic-inertia hit concerns recovery. In particular,
FKM already gives a finite open condition eventually reached by every
free orbit. Our distinction is computing and testing a single **trial
formula from launch**, not the mere existence of an escape witness.
The grid samples that formula independently, not a succession of true
states. The degree and guard costs are large; see [TB-36](https://github.com/stefan-ernst/three-body/blob/main/COST.md#whole-curve-guards-tb-36).
No comparable launch-to-guard construction was identified in the
inspected work. The survey cannot exclude parallel or earlier work.

**TB-35 manuscript checks.** Revisited Lessard–Reinhardt §2 (a nearby
fixed point in Chebyshev coefficient space), the
[OrbitAR7 implementation](https://github.com/OrbitAR7/PicardChebyshevNRHO.jl/blob/cbd5bbdf857a6fc9d9c522b3a6249ffe0372863f/src/mcpi.jl)
and Benhadj-Djilali §7 above. A combined GitHub search for Picard,
validated, three-body, Bernstein and orbit also surfaced
[MYBLib](https://github.com/RATWareLua/MYBLib/blob/5f54c48c6ef4d0d72cb46c71e697c241a7159b66/docs/PLAN.en.md):
Picard refinement for within-step interpolation and Bernstein hulls
for collision screening, not polynomial replacement of the force.
The geometry-atlas hit lists unrelated examples. These comparisons
motivate giving a concrete cost warning in the draft. `Guard.order_floor`
now verifies that the integer-scale TB-36 inequalities force Bernstein
order `d > 2^107004` even on the shortest nonnegative horizon. The bound
applies to this certificate only, not to other methods or even to the
actual degree after cancellation.

## TB-37 · Can a passing test also certify existence?

**Before implementation, 17 December 2026.** Yes in principle: a
maximal Newtonian solution with a finite endpoint cannot keep a uniform
positive pair floor (Painlevé's criterion, as stated in
[Antoñana et al., Thm 1](https://arxiv.org/pdf/2001.01221)).
[Teschl, §2.6, Thm 2.13 and Cor. 2.15–16](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf)
give the maximal interval and compact continuation argument. On a
finite horizon separation controls acceleration, then velocity and
position. These are classical existence results, not queries or cost
estimates.

GitHub searches for Newtonian continuation, Lipschitz extension and
guarded windows found the pinned foundation's
[CompactEnd.extend_until](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/CompactEnd.lean)
(same blob at `421224c2`): an open flow in a compact ordinary set
extends through its endpoint. [SpatialTidalContinue](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialTidalContinue.lean)
uses continuous induction for a binary on a given maximal flight.
Also checked [LeanAsteroidPairs local existence](https://github.com/alexodas/LeanAsteroidPairs/blob/f9b0c8e4fb4c960742988ee790729d9babfc6bd7/AsteroidPairs/LocalExistence.lean)
and its [guarded window](https://github.com/alexodas/LeanAsteroidPairs/blob/f9b0c8e4fb4c960742988ee790729d9babfc6bd7/AsteroidPairs/NewtonianGuardedWindow.lean)
(relative pair with external perturbations; the window assumes a
solution) and [NewtonianLipschitzOptimality](https://github.com/alexodas/NewtonianLipschitzOptimality)
(sharp variation outside safety cubes). The sampled branches and
issues of the first two repositories revealed no matching launch test.

**Decision.** Use the existing local `ThreeBody.bounded_flow` built
on Mathlib `Analysis/ODE/ExistUnique`, as in the isosceles example,
rather than port maximal intervals across the separate foundation
workspace. Set a physical denominator floor `max(1,U)/H` and cap
the position derivative at a launch-dependent speed. A uniform bound
on the auxiliary acceleration should remove the speed cap. Reuse
TB-36 continuous induction to prove the denominator never needs
clipping on a certified interval. Prove phase uniqueness and both
finite and whole-ray existence, including ordinary derivatives at
endpoints. The auxiliary flow is a proof device: no extra integration
is allowed as input to the test. This does not reduce the order cost.

**Result.** `Guard.exists_flight`, `AllGuard.exists_global`,
`ordinary_iff` and `escape_iff` in
[ClippedExistence](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/ClippedExistence.lean)
remove the existence premise from both criteria for positive masses.
`Flight.unique` obtains equality of the entire Cartesian state from
arbitrarily accurate common approximations. This implements the
classical continuation implication above for our specific test; the
test only succeeds for ordinary motion, not binary continuation.

## TB-38 · What is general about the state query?

**Before implementation.** Strong overlap: pinned
[SpatialForecast, certificate_iff and arbitrary_time](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialForecast.lean),
[SpatialCartesian, can_answer](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialCartesian.lean)
and [SpatialDirectCertificate, stops](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialDirectCertificate.lean)
already relate physical-time membership to successful position
certificates. Their domain can include binary collisions and their
packet search includes working precision, stronger in both respects.
They bracket the transformed event. The [uniform prediction draft](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/uniform_prediction.md)
instead targets two collapse observables over bounded input families.
Rechecked [Antoñana et al., Cor. 2 and Remark 4](https://arxiv.org/pdf/2103.12839):
global expansion in a conformally transformed clock. GitHub searches
on Picard, physical time, power-log and velocity returned among others
[apsis](https://github.com/GabrielEstefanski/apsis/blob/HEAD/paper/notebooks/2026-04-30-rebound-parity-pythagorean.md)
(numerical IAS15 parity), MYBLib and flyryan's asymptotic recovery.

Use the same finite kick rows as TB-36 for all nine velocity
components. Require **ordinary** motion throughout the intervening
interval, including endpoints. Use time reversal and agreement on
overlaps (the usual maximal-solution argument, Teschl 2.13 above).
Target simultaneous position and velocity errors in physical time
without clock inversion. This is not a claim of first general
prediction, a computable collision decision, or efficiency.

**Result and comparison.** [ClippedState](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/ClippedState.lean)
and [ClippedDomain](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/ClippedDomain.lean)
give a five-integer certificate for any signed ordinary horizon, with
simultaneous bounds for 18 coordinates throughout the interval. The
finite node set leaves a gap beyond each endpoint. Extend the guard
into that gap and glue the overlapping arcs by uniqueness. The exact
motion is the uniform limit of any sequence of accepted tables at
precisions `p = 0,1,…`. Global ordinary motion is equivalent to passing
at all `±n` at any one fixed precision. No uniform scale is required.

Rechecked `flyryan` main `421224c2`, its visible fork list and the
pinned `SpatialForecast.arbitrary_time`. For nonzero angular momentum
that theorem covers **positions even at binary collisions**; our
physical-time state theorem stops at the first collision in either
direction. The distinction is the direct power-log representation and
the common state guarantee, not maximality or certification alone.
The sufficient order remains prohibitive. No rounded search or general
runtime comparison follows from uniform convergence.

## TB-41 · Reuse review of flyryan's seven-paper release

**17 December 2026.** [Main `421224c2`](https://github.com/flyryan/three-body-lean/tree/421224c29672263f69e7c91c346b84d564590b78)
is still the last revision reviewed for TB-38. Compared the complete
recursive Git tree with our [pin `dcfa48c4`](https://github.com/flyryan/three-body-lean/compare/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec...421224c29672263f69e7c91c346b84d564590b78),
not just GitHub's first 300 comparison entries. In 11 commits, 510 paths
changed, including 294 Lean files. All 290 new modules under `ThreeBody/`
are additions; every pre-existing module there has the same blob ID.
Top-level `ThreeBody.lean` and `Audit.lean` did change. The Lean toolchain
and Lake manifest match the pin. The only other visible branch was the
Euler v1 paper, the sole listed issue/PR our open #1, the only visible
fork our own. **Keep the pin.** This was a source and theorem review,
not an independent replay of the new proofs.

**Best fit for TB-39.** The new [Escape paper](https://github.com/flyryan/three-body-lean/blob/421224c29672263f69e7c91c346b84d564590b78/papers/reading/Escape.pdf)
explains an existing proof in a form useful for our full-state problem:

* [Tight.accel_response](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpaceNewtonTightSeparated.lean#L48-L85)
  uses separate positive lower bounds on the three gaps of **both**
  configurations. The acceleration Lipschitz constant is the largest
  of the three sums `4G Σⱼ mⱼ/dᵢⱼ³` over the other bodies. Its norm is
  the maximum of three Euclidean norms, not our scalar sup norm.
* [Tight.Barrier.compare](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpaceNewtonTightCompare.lean#L21-L58)
  requires a continuous position error `f`, initial bounds and the
  derivative laws with `‖f″‖ ≤ J + C‖f‖` only while inside the barrier.
  It bounds position and scaled velocity throughout `[0,1]`. It does
  not require a Taylor producer. [The quartic conditions](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpaceNewtonTightBarrier.lean#L52-L60)
  still limit the span: with positive initial height, nonnegative
  defect and `C>0`, `q₂>0` and `C(q₂+q₃/3+q₄/12) ≤ q₄` force `C<12`.
  The paper joins 3,896 and 410 steps for its two examples.
* [discrepancy_bound](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpaceNewtonResidual.lean#L67-L87)
  checks scaled acceleration defects for integer polynomial curves and
  inverse cubes with a shared denominator and rational mass law. It
  uses [signed exact convolution](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpaceNewtonMultiply.lean#L51-L80).
  [covers_flight](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpaceNewtonVerify.lean#L61-L74)
  proves a continuous physical-time enclosure given a matching law,
  an initial box containing the state and an accepted basic panel.
  This simpler [Section](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpaceNewtonSection.lean#L22-L34)
  necessarily has `h² K ρ ≤ J ≤ |h| σ < ρ`, hence `h² K < 1` for
  `K=4G Σm/d³`. Checked that scalar implication separately in Lean.
  This is not a lower bound for the quartic verifier or other methods.

**Decision.** Reuse the per-pair response and comparison interface
before the full panel engine. One possible test is to restrict a single
launch-generated trial to independent intervals, validate the defects
there, and prove a common error bound. The latter needs new work: no
interval may assume an uncertified starting state, and chaining the
outgoing boxes would be a sequential baseline. The upstream integer
checker needs polynomial data; our power-log rows require a separate
enclosure or a different basis. No general stopping or speedup follows.

**TB-40.** [Space.spatial](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/Spatial.lean#L16-L44)
supplies `MaximalFlight`; [Newton.dynamics](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpaceNewtonFill.lean#L77-L93)
gives the ordinary acceleration law where the filled curve is separated.
Combine with our `Foundation.solves_iff` and uniqueness on the ordinary
component containing launch. Proving the precise domain correspondence
is still a bridge task. [System.certified and complete](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialCartesian.lean#L59-L84)
cover rounded positions on their continued domain, not finite physical
velocities at contact.

**New modules.** [Mass precision](https://github.com/flyryan/three-body-lean/blob/421224c29672263f69e7c91c346b84d564590b78/docs/MassPrecision.md)
concerns the necessary inertia record at binary collision. The
[91 encounter selections](https://github.com/flyryan/three-body-lean/blob/421224c29672263f69e7c91c346b84d564590b78/docs/ReadingTable.md)
certify a stored inverse model. [ReadingTransfer.certificate](https://github.com/flyryan/three-body-lean/blob/421224c29672263f69e7c91c346b84d564590b78/ThreeBody/ReadingTransfer.lean#L13-L60)
still needs derivative enclosures for the physical encounter map.
Our state error bounds alone do not supply them.

## TB-39 · One residual certificate for a signed interval

Whole-arc residuals: the stability cost grows even on periodic controls. [Archived record](archive/PRIOR_WORK.md#tb-39--one-residual-certificate-for-a-signed-interval)

## TB-42 · A fixed launch, a binary date and a variable return clock

**Before implementation, 17 December 2026.** Rechecked GitHub first:
`flyryan/three-body-lean` main `421224c2`, the Euler branch, issues/PRs
and public forks. Compared the pinned texts below. Searches included
three-body PSPACE, fast-forward, symbolic dynamics, Thue–Morse, automatic
sequences and compressed random access, including Lean. Examples found:
[Shadowhusky](https://github.com/Shadowhusky/three-body) studies periodic
solutions, [Bešević](https://github.com/ivan-fr/three-body-choreographies-kam)
checks conditional twist data, and [KAM-dev](https://github.com/scottnarmstrong/KAM-dev)
addresses invariant tori. Neither a torus near a supplied embedding nor
existence of a coding identifies the code of a specified rational launch.
This sample cannot establish priority.

* [Doron-Arad–Mossel v1, discussion p. 7](https://arxiv.org/pdf/2612.22767v1#page=7)
  explicitly leaves the **fixed** initial system open. Their hard
  rational inputs vary even at a fixed date. [Vasiliev–Pavlov](https://arxiv.org/pdf/1704.08762)
  use initial-value oracles and a massless Sitnikov body.
* The pinned research drafts [AJ](foundation/three-body-lean/docs/drafts/fixed_orbit.md)
  and [AS](foundation/three-body-lean/docs/drafts/arbitrary_records.md)
  already address fixed systems with **polynomial-time computable real**
  velocities. AJ proposes an EXPTIME-complete height test even with
  uniform clearance, by encoding a language in the velocity. That is
  neither a rational launch nor a Lean proof of fixed-launch hardness.
  [AW, especially (AW7)](foundation/three-body-lean/docs/drafts/exact_words_check.md)
  and [AZ](foundation/three-body-lean/docs/drafts/word_clearance.md)
  propose coding bounded reduced orbits by lineups. Agreement in a
  radius `r` has exponentially small influence from outside; local
  data can in principle be recovered without following the earlier
  orbit. AW goes from word to launch, not arbitrary launch to word.
  The physical duration varies from return to return.
* [Bille et al.](https://arxiv.org/abs/1001.1565) and [FRAS](https://github.com/alancleary/FRAS)
  already access compressed strings by subtree lengths. [Heuberger et al.,
  Lemma 12](https://arxiv.org/html/2403.06589) give linear representations
  for summatory functions of regular sequences. Exact counts by digit
  recursion are established. Approximate return durations are not exact
  character counts: even the identity of the current return can be wrong.

**Decision.** Test an explicit, restricted representation: a binary
substitution on finitely many types with rational approximate durations
and local readout by fractional phase. Compute all type totals by
doubling and descend a single branch at the requested date. Prove a
physical error bound allowing wrong-side choices near boundaries. Charge
the construction of the types and local data, which may depend on the
accuracy and horizon. A useful Newtonian application still requires
launch identification, effective local bounds and, for Cartesian
coordinates in a rotating frame, orientation recovery. Do not assume
the draft dynamics as an axiom or infer a fast algorithm for all launches.

**Window cost.** The regular-sequence result above applies to each
fixed finite window but does not itself give the cost as the window
grows with precision. Rechecked AW's locality estimate and FRAS's
`src/fras/cfg/random_access.cpp`. For a length-two substitution, use
the previous, current and next ancestor symbols plus an offset in
a block of length `L=2^k`. These determine a radius-`L` window. Prove
the transition and readout identities rather than tabulating every
possible length-`2L+1` word. This is a use of standard substitution
structure, not a claim that automatic sequences are new.

**Avoid future advice.** [Charlier–Rampersad–Shallit §9](https://arxiv.org/html/1102.3698v2)
study the first appearance of every factor; [Goč, Theorem 89](https://hdl.handle.net/10012/7884)
already gives a linear bound. Use a direct finite certificate here:
check that doubling the first `B` ancestor triples introduces no new
triple. Then any needed radius-`L` context at a nonnegative index has
a representative in the first `B L` segments. Aim to replace the local
decoder for all occurrences by values on just those initial segments
plus a variation estimate between matching contexts.

**Result and decision.** [Fixed.fromPrefix](ThreeBody/ReturnPrefix.lean)
proves that reduction for a labeled pair distance, conditional on a
two-sided substitution coding and estimates on matching windows. A
boundary decision on the approximate clock need not identify the true
return. `Tracks.locate` controls the physical instant instead. See the
[precise hypotheses and accounting](COST.md#compressed-return-clock-tb-42).
The synthetic period-doubling test is a regression of the algorithm.
It does not realize AW or AZ. The result is compatible with AJ: an
arbitrary language encoded by AJ need not have this substitution or
locality. It does not resolve the fixed rational problem on p. 7 of
Doron-Arad–Mossel. Next require a physical example or a specific
obstruction to obtaining the coding **from the launch**, before any
performance engineering. Do not infer the infinite word by fitting
an observed finite prefix.

## TB-43 · Can a rational launch supply the code?

A common sampling clock fails; orbital timing can still work. [Archived record](archive/PRIOR_WORK.md#tb-43--can-a-rational-launch-supply-the-code)

## TB-44 · Which part of the phase must come from launch?

Fixed isometric phases fail across scales; keep the launch-dependent rate. [Archived record](archive/PRIOR_WORK.md#tb-44--which-part-of-the-phase-must-come-from-launch)

## TB-45 · A changing shape approaching Euler rotation

**Before implementation, 17 December 2026.** GitHub first: rechecked
flyryan `421224c2`, senamakel `24eee6bd` and KAM-dev `b6af80d7` against
TB-44. Searched strong stable manifolds, parameterization, bounded
aperiodic orbits and Lean, including LeanPool branches, issues and
visible forks. Senamakel's `b4-a-admission-f3-euler-rational` addresses
zero-energy homothetic launches. [RTBP](https://github.com/roldanpau/RTBP)
studies restricted dynamics. The [LeanPool stable manifold theorem](https://github.com/LeanPool/lean-pool/blob/main/LeanPool/StableManifold/Theorem.lean)
assumes a hyperbolic derivative; the circular Euler solution has center
modes too. The fixed-frequency KAM arguments above concern different
motions.

**Direct overlap.** [Moeckel](https://www-users.cse.umn.edu/~rmoeckel/research/Block5.pdf)
studies the collinear relative equilibria and isolating blocks.
[Cabré–Fontich–de la Llave §5](https://web.mat.upc.edu/xavier.cabre/docs/inonres3.pdf)
parameterize one-dimensional stable directions of analytic periodic
orbits under spectral hypotheses. The pin's [AA, input precision
obstruction](foundation/three-body-lean/docs/drafts/fast_forecast.md)
already uses the real mode of the rotating Euler solution and a changing
gap on its strong unstable branch. Reverse the direction for prediction.
Existence of this type of motion is not a priority claim. The draft
does not supply a Lean witness with a numerical remainder enclosure.

**Decision.** Use masses `(20,2,20)/7`, unit angular frequency and
the exact decaying eigenmode. Test a future integral contraction for the
nonlinear remainder using the pinned `Newton.accel_lip` and
`Transport.pulls_error`. Integrating twice from infinity on an
`exp(−6t)` envelope costs `1/36` in norm. Require a positive uniform
clearance, a nonperiodic scale-invariant shape observation, and an
inertial physical-time bound. The candidate is a real launch defined
by the construction; do not infer rationality, past boundedness,
recurrence, or efficient inversion of arbitrary input data.

**Result and recheck.** [EulerTail](foundation/EulerTail.lean) and
[EulerShape](foundation/EulerShape.lean) verify the forward construction
and rule out every periodic tail of the adjacent distance ratio. The
direct approximation has [explicit physical-time errors](COST.md#bounded-motion-approaching-euler-rotation-tb-45).
The solution approaches a periodic orbit; this does not address persistent
quasiperiodic or chaotic shape changes. The launch comes from the branch
construction, not from recognizing an independently chosen rational state.

Rechecked Cabré–Fontich–de la Llave Thm. 5.4: it gives an analytic
parameterization assuming a contracting real multiplier and exclusion
of its higher powers from the monodromy spectrum. Here the twice-integrated
force bound proves convergence for one specified amplitude without a
monodromy calculation. It does not yield their analytic chart.
Additional GitHub checks for collinear relative equilibria found
[Three-Body Lab](https://github.com/lindgreendavid/three-body-lab/blob/main/docs/research-report.md)
(linear stability and numerical diagnostics) and senamakel's
`b4-a-admission-floored-rational-start` (classification of special starts).
The closest construction remains the pin's draft AA. Our proof uses
its repository's `Frame.turning`, force variation, quadratic remainder
and Lipschitz estimates at `dcfa48c4`. These checks cannot exclude
independent work elsewhere.

## TB-46 · Finite evaluation of the bounded branch

Backward Euler recovery is finite but prohibitively expensive. [Archived record](archive/PRIOR_WORK.md#tb-46--finite-evaluation-of-the-bounded-branch)

## TB-48 · What is unavoidably expensive?

The oracle precision bound does not apply to exact rational inputs. [Archived record](archive/PRIOR_WORK.md#tb-48--what-is-unavoidably-expensive)

## TB-49 · Which general formulas can be excluded?

Finite Liouvillian formulas fail; numerical Kepler inversion remains available. [Archived record](archive/PRIOR_WORK.md#tb-49--which-general-formulas-can-be-excluded)

## TB-138 · A shrinking time interval on the similarity grid

**Before formalization, 18 December 2026.** Does advancement in
physical time actually improve the [R22a](research/R22a.md) proximity
exponent `3/2`? [R22b §4](research/R22b.md) finds five Hessian
images. Those control pairs of *scalar* frequencies, not distance
to a positive-volume family. Try the five directions in **state
space** instead, where a changing distance ratio detects time.

* [Srivastava §1, Thm 1.4](https://arxiv.org/pdf/2407.03078)
  counts rational points up to a height, assuming curvature of
  every nonzero combination of the defining functions. We need a
  fixed denominator, a possibly irregular witness set, and no such
  Hessian test. [Tointon Thm 1.2](https://arxiv.org/pdf/2303.07384)
  bounds the lattice count in an individual symmetric body by
  successive minima. Use the **third** minimum as well as the
  first two in R22a; the old fourth moment alone grows when the
  admissible mismatch is enlarged by time.
* [SimilarityGrid](ThreeBody/SimilarityGrid.lean) checks the
  critical moment reduction and [RotationGrid](ThreeBody/RotationGrid.lean)
  transfers it to one set for every horizon. Mathlib's
  [Poisson implementation](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Analysis/Fourier/PoissonSummation.lean)
  supplies one-dimensional periodization. The
  [pinned series](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  supplies an ordinary time inverse. Neither counts overlaps with
  a nonlinear time shift. The predictor is still [R20b §5](research/R20b.md#5-after-frequency-drift),
  using [Bounemoura–Farré Thm 1](https://arxiv.org/pdf/2105.01297)
  as in [R16d](research/R16d.md).

**Decision.** At `N=P^125` try distance `P^−188` and time width
`P^−184`. Outside the three-short-match regions use Poisson and
sum the remaining fourth moment by rank, including rank four.
Within them return to physical space. A fixed pair of rows should
cost only a five-dimensional ball divided by the time width.
The missing estimate is a uniform sum of compatible row pairs over
all the regions. Group triples by rational matrix and apply the old
critical moment a second time on disjoint coarser parameter balls.
Check that the two differently scaled groups need no independence.
No advanced launch or membership test may be supplied to the search.

**Result.** [R22c](research/R22c.md) reaches proximity `N^(−188/125)`
and horizon `exp(c N^(188/(125m)))` on paper, at the same `m` and
with the same date-dependent bit cost. The shift is only `N^(−184/125)`.
Off the clusters the rank-four cost is `O(P^−4)` and the third
minimum controls the rank-three tail. Within clusters, moving physical
rows by a coarse parameter radius would lose the count. Smooth at
the representative *first*, then move only the frequency mismatch.
The critical fourth moments apply at cutoff `P^29` on disjoint
parameter balls. The deletion test is sharp for the stated shrinking
time width and arbitrary measurable families. A fixed time interval
remains open. [Lean](ThreeBody/TimeShiftGrid.lean) and the
[contract](scripts/contracts/RotationGrid.lean) check the moment
reductions and common-horizon transfer under explicit premises.

## TB-134 · Curvature of a physical frequency on the similarity grid

**Before formalization, 18 December 2026.** [R22a §5](research/R22a.md)
loses the rotation-only second moment at `N^(−3/2)`. Can we instead
bound **pairs of actual rows in the same frequency bin**, on the
prescribed grid? This would test a shared linear representation on
exactly the changing-shape inputs with inexpensive individual queries.

* [Bounemoura–Farré, Thm 1 (3.1)–(3.3)](https://arxiv.org/pdf/2105.01297)
  supplies a complex normal form at each small radius around one
  analytic Diophantine torus. [R17 §3](paper/shared-curves.typ) uses
  it for one shifted tone. Neither requires compatible charts across
  witnesses. (3.3) alone is a finite-order statement about the
  Hamiltonian, not smooth convergence of the physical frequency.
* [Huang §§2,5](https://arxiv.org/pdf/1711.01390) uses Poisson
  summation and stationary phase for rational points near curved
  hypersurfaces, including a near-equality application to powers.
  Here the denominator is fixed, the phase is not a monomial and
  only **partial** curvature is available. Use a smooth upper count
  on the full grid before restricting to successful rows. Mathlib's
  [Poisson file](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Analysis/Fourier/PoissonSummation.lean)
  concerns periodization, not this uniform pair estimate.
* [TB-72](#tb-72--shared-time-curves-on-the-successful-grid)
  compares Gao's continuous-volume theorem and figure software.
  [SharedCurves](ThreeBody/SharedCurves.lean) checks orthonormal
  projection budgets, padded samples and injective incidence arrays.
  Repeated bins require a different loss estimate. The
  [pin](foundation/three-body-lean/ThreeBody/SpatialFormula.lean)
  supplies an ordinary series and unique time inverse, not a shared
  frequency field or a time-rank guarantee.

**Decision.** Compare two normal forms throughout an overlapping
real ball, where they must both predict the same signal, then sum
smooth cutoffs of differences between successive radii. Test the
resulting Hessian on rotations and scale. A collinear gradient
would lose a rotation; challenge this by transporting its canonical
dual along a moving triangle. Four curved directions would give an
integrable squared grid sum through `N^(8/5)`, provided the shifted
line agrees to better than one such bin. Use the R22a costs unchanged;
the field, witnesses and oscillatory sums are proof data only.

**Result.** [R22b](research/R22b.md) goes further on paper. The
time derivative gives a fifth direction somewhere on every short
generic witness arc. The symplectic dual of the gradient obeys
the [Newtonian variation](ThreeBody/LaunchVariation.lean). If its
motion were only rotation and scaling, either its label ratios
would be fixed or its acceleration harmonic. Separate the three
complex branch loci in a high-speed, rescaled free limit to witness
nonzero finite jet minors excluding both. [Mityagin, Prop. 0](https://arxiv.org/pdf/1512.07276)
then discards their analytic zero sets. The fixed-denominator
pair budget becomes `O(N²⁴/K)` through `K=N^(5/3)`, beyond the
inverse proximity radius: the smooth line agrees with the shifted
one to every algebraic order. [Lean](ThreeBody/FrequencyPairs.lean)
and the [contract](scripts/contracts/Spectrum.lean) check the
finite RMS loss inequality from repeated visible bins. The curvature
and pair counts are on paper. This rules out smaller shared linear
time libraries on the selected grids, with no improvement in the
individual horizon or new regularity assumption on the witnesses.

## TB-130 · Two near coincidences for a scaled rotation

**Before formalization, 18 December 2026.** Can the one physical
similarity parameter improve [R22](research/R22.md)'s grid radius
from `N^(−4/3)` to `N^(−3/2)`? Use no extra data in prediction.

- [Baake, Prop. 3.2](https://arxiv.org/pdf/math/0605222) counts
  exact rational orthogonal coincidences. At different dilations the
  integral Gram equality in R22 is lost. [Tointon, Thm 1.2](https://arxiv.org/pdf/2303.07384)
  bounds the number of lattice points in a symmetric convex body by
  the reciprocal product of its active successive minima, up to a
  dimension constant. We need a **fourth moment over the four physical
  parameters**, beyond the count at one transformation. Compare
  [fpylll `Enumeration`](https://github.com/fplll/fpylll/blob/516ea76afc59febea153c5b81e8ba50a06d842c7/src/fpylll/fplll/enumeration.pyx),
  which enumerates short vectors for a given basis. Enumeration
  at a supplied rotation would not give this estimate.
- The [pin's AT](foundation/three-body-lean/docs/drafts/forecast_probability.md)
  assumes initial measures with density bounds. [RotationGrid](ThreeBody/RotationGrid.lean)
  transfers a sampling bound to thin sets but uses rotation-only
  frequency bands. [Bounemoura–Farré, Thm 1](https://arxiv.org/pdf/2105.01297)
  and [R20b §5](research/R20b.md#5-after-frequency-drift) supply the
  same paper local radius and cost as before. A smaller prescribed-grid
  radius improves the signed horizon at fixed `m`.

**Decision.** In the Fourier overlap separate the differently scaled
column pairs by Cauchy–Schwarz. For `K=√N` count integer graph pairs
`|x|≤K`, `|uUx−y|≤C/K²`. Charge small counts to the first moment.
Test large counts with the two shortest independent pairs: one fixes
scale and a direction, the other fixes twist. The first missing
estimate is summability over short and nearly parallel vectors. Check
the unaveraged-scale moment separately before inferring any rank gain.
No scale, lattice search or transformed launch may enter the algorithm.

**Result.** [R22a](research/R22a.md) reaches the critical `N^(−3/2)`
radius. In the unit cylinder about the first source direction only
`O(b)` second sources can suffer the extra `b` loss in angular
probability. Tointon's count and the resulting two-match bound give
a uniform fourth moment. The R20b and [R16w §5](research/R16w.md#5-which-shear-occurs-on-changing-spatial-motion)
paper horizons become `exp(c N^(3/(2m)))` on a high fraction of
exact changing-shape launches. The rotation-only moment **diverges**
at this radius; two different radii preserve R22's rank lower bound
on the longer window. [Lean](ThreeBody/SimilarityGrid.lean) and
the [independent contract](scripts/contracts/RotationGrid.lean)
check the reduction given the geometric, sampling and local
premises. No generic volume argument gives a prescribed smaller order.

## TB-128 · Submesh proximity by physical rotations

**Before formalization, 18 December 2026.** For a fixed positive-volume
family in four relative three-vectors, is one mesh `h` the best proximity
guarantee on the prescribed grid? Try `h^(4/3)` after a common rotation.

- [Baake, Prop. 3.2 and 3.3](https://arxiv.org/pdf/math/0605222)
  counts cubic coincidence rotations via primitive quaternions. We need
  the summability of the **fourth** inverse power of the index, with
  separate bounds for planar and collinear integer quadruples.
  [pymatgen `enum_sigma_cubic`](https://github.com/materialsproject/pymatgen/blob/v2025.6.14/src/pymatgen/core/interface.py)
  enumerates indices and angles for a chosen axis and cutoff. Neither
  the axes nor a lattice search should enter prediction.
- [Brandolini–Hofmann–Iosevich, Thm 1.1](https://arxiv.org/pdf/math/0303188)
  bounds spherical averages for convex sets. Our family can have empty
  interior, and the action is diagonal `SO(3)`, not `SO(12)`. Average
  the **sampling density** instead. The pin's [AT](foundation/three-body-lean/docs/drafts/forecast_probability.md)
  uses a density cap on initial uncertainty, not a prescribed grid.
- [Bounemoura–Farré, Thm 1](https://arxiv.org/pdf/2105.01297) (3.1–3)
  gives the complex normal form. Use the local paper conclusions of
  [R16d v2](research/R16d.md) and [R20b §5](research/R20b.md#5-after-frequency-drift)
  with unchanged exponent `m`, replacing the cell step of
  [`Recenter.closure_grid`](ThreeBody/Recenter.lean). The checked
  [planetary family](kam/SpatialKAM/SpatialTorsion.lean) supplies volume.
  [Gao, R4.2 Thm 1](https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/temporal-rank.tex)
  assumes volume, whereas [R17](research/R17.md) counts exact grid rows
  but loses frequency resolution at `h`.

**Decision.** Seek a local second-moment bound for a rotated smooth
lattice comb at radius `h^(4/3)`. Test the dangerous thin frequency
tuples separately; a divergent moment would break the proposed transfer.
Use the bound again to limit the mass hitting a small set of Fourier
bins under Newtonian scaling. Check the measure-to-grid implication
in Lean. Treat the Fourier geometry and local prediction costs as
paper dependencies. Test sharpness by deleting rotated neighborhoods
along a sparse sequence of grids.

**Result.** [R22 §§1–3](research/R22.md) gives the exact limiting
fraction for compact rotation-invariant sets at every fixed positive
multiple of `h^(4/3)`, and a counterexample for each prescribed
smaller order. Integrality of the Gram matrices makes the overlap
count exact; summing the thin tuples costs no logarithm. Unlike
full spherical discrepancy this works with an arbitrary bounded
density on the three physical rotation parameters. [§§4–5](research/R22.md#4-a-longer-prediction-on-the-prescribed-launches)
extend the R20b horizon to `exp(c 2^(4B/(3m)))` at the same `m`
and the R17 rank bound to `Ω(min(H,2^(4B/3)))` on the same rows.
The original normal form and prediction search suffice. The rank
argument uses no free terms. [Lean](ThreeBody/RotationGrid.lean)
checks the summations and transfer given the band estimates, open
tests, row and support bounds and local implication. The coincidence
geometry and both physical applications remain paper proofs.

## Research priorities

[Windshift epic TB-1](https://live.windshift.dev/workspace/TB/item/1)
prioritizes an exact general state representation with efficient direct
evaluation. One distance is a diagnostic. Restricted finite-horizon
accuracy is not evidence for a theorem covering general launches.

**Exact baseline, rechecked 17 December 2026.** The pin's
[SpatialFormula, lines 20–25 and 48–70](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialFormula.lean#L20-L70)
already gives an exact implicit answer. For any ordinary spatial launch
the recurrence determines a series `B`. For every physical date `T` in
the flight there is exactly one `u` in the open unit interval `(-1,1)`
with `stamp(B(u)) = T`. The position readout is exact; the velocity
readout requires an ordinary configuration. This is stronger than
existence of arbitrarily accurate numerical forecasts. It does not price
the coefficient computation, series summation or inversion at distant dates.

**What a clock change alone buys.** [Antoñana et al., Theorems 2–3
and Remark 9](https://arxiv.org/pdf/2001.01221) distinguish local
analyticity in physical time from a uniform strip in a new clock.
[Antoñana, Chartier and Murua, Corollary 2 and Remark 4](https://arxiv.org/pdf/2103.12839)
map `|Im τ| < β` to the unit disk by `φ(τ) = tanh(πτ/(4β))`.
This map is extremal in a precise sense. Let `g` be any holomorphic
map of the unit disk into that strip with `g(0)=0`. If `g(u)=τ`, the
[Schwarz lemma](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Analysis/Complex/Schwarz.lean#L234)
applied to `φ ∘ g` gives `|φ(τ)| ≤ |u|`, with equality for `g=φ⁻¹`.
Thus no change of this kind can place a given real auxiliary date
closer to the expansion center than the conformal map does. This
elementary deduction is about the parameter, not a lower bound on
the true series tail, on physical time or on other representations.

**Decision.** Look first for exact dynamical information absent from
the strip hypothesis. Require a derivation showing how that information
is obtained from ordinary launch data. A narrower truncation bound,
another special launch or a faster implementation alone does not answer
this question. The earlier numerical work below provides controls.

**Cost versus horizon.** [TB-10's cost contract](https://github.com/stefan-ernst/three-body/blob/main/COST.md)
defines the input classes, precision, collision promise and accounting
for a single certified pair distance. TB-19 uses the parabolic launch
as a control. Its [direct evaluator](https://github.com/stefan-ernst/three-body/blob/main/ThreeBody/DistanceCertificate.lean)
eliminates Barker's anomaly and bisects the resulting monotone cubic with
integers. The Lean proof covers the search, comparison budget and width;
the [bit-cost estimate](https://github.com/stefan-ernst/three-body/blob/main/COST.md#parabolic-control-tb-19)
uses ordinary schoolbook arithmetic. TB-16 compares against a validated baseline. Timing a
program and proving a bit-complexity bound are separate tasks.

Use `flyryan/three-body-lean` as a reference for [distance observations](https://github.com/flyryan/three-body-lean/blob/6ae5f73da9940d99f606b4f19049d8762ddc6be8/docs/SideRecord.md),
[continuation and series evaluation](https://github.com/flyryan/three-body-lean/blob/6ae5f73da9940d99f606b4f19049d8762ddc6be8/docs/Series.md)
and [forecast costs](https://github.com/flyryan/three-body-lean/blob/6ae5f73da9940d99f606b4f19049d8762ddc6be8/docs/Prediction.md).
Distinguish their checked bounds from proposed algorithms in the drafts.
TB-15 contributed the force commutation criterion in their coordinates as
[upstream PR #1](https://github.com/flyryan/three-body-lean/pull/1).

**Expression classes.** TB-21 obtains the three inputs for one
changing-shape launch. Revisit measurement
minimality (TB-8) when a predictor needs it. TB-13
tracks prior art for the two-time commutator and scalar Koopman statements.
“Open” describes our work, not the state of the literature.

For TB-8, [Poznanski's planar result](https://github.com/atp89/planar-three-body-order/tree/f651c449637b78189ca92971796cfe168d960858)
concerns the minimum polynomial differential order of **one squared distance**,
not the number of inputs for the three spatial distance histories. For TB-10,
[Doron-Arad and Mossel, Theorem 1](https://arxiv.org/abs/2612.22767) varies
the input instance and reports hardness even at fixed prediction time.
It does not by itself give a lower bound as T grows for one fixed launch.
We have not independently checked its proof artifact.
