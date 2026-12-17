# Archived prior-work comparisons

[Research index](README.md) · [Current record](../PRIOR_WORK.md)

## TB-39 · One residual certificate for a signed interval

**Before implementation, 17 December 2026.** Rechecked upstream main
`421224c2` and the primary sources in TB-41. The basic panel and quartic
tests constrain the scaled response even at arbitrarily small defect.
The [Escape paper](https://github.com/flyryan/three-body-lean/blob/421224c29672263f69e7c91c346b84d564590b78/papers/reading/Escape.pdf)
uses local comparisons and passes a box between intervals. GitHub
searches for validated Chebyshev residuals and Lean acceleration barriers
also led us back to [OrbitAR7](https://github.com/OrbitAR7/PicardChebyshevNRHO.jl/blob/HEAD/src/mcpi.jl)
(segmented propagation of the restricted problem), and
[Woollands](https://github.com/woollands/picard-chebyshev-low-thrust)
targets low-thrust transfers. [Lessard–Reinhardt, §1.1 and Theorem 2.3](https://doi.org/10.1137/13090883X)
validate finite approximations by a contraction and tail bounds in
coefficient space. Mathlib `Analysis/ODE/Gronwall` already gives
exponential stability of approximate solutions, subject to field
control. No novelty claim for residual validation or comparison.

**Decision.** Use the pinned `Newton` integer residual, force response,
and filled maximal flight directly in `foundation/`. For physical time
`hu`, `0 ≤ u ≤ 1`, try `B = δ(1+u)^(n+2)`. With scaled force sensitivity
`C`, scaled defect at most `δ`, require `(n+2)(n+1) ≥ 4(C+1)` so
`B″ ≥ δ + C B`. This trades the fixed limit on `C` for exponential
amplification in `n`, with rational tests. Check launch error, clearance
and both state widths using a single polynomial. First try ordinary
Taylor coefficients from launch via the inverse-cube derivative identity
already used for TB-29, with a bounded rotating example. A successful
check must not depend on convergence of the producer. Launch Taylor
series need not reach the requested time; completeness and practical
cost on general arcs require separate evidence.

**Matched baseline.** Use the pinned [Newton.walk and walk_ok](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpaceNewtonChain.lean#L27-L75)
for the rotating case. This reinitializes from `Panel.after`, checking
the start errors and full interval at each step. Use a common signed
step, with doubled outgoing position radius and scaled velocity radius
15/32 of that radius. At step 1/8 and gap 7/8 the basic panel has
`h²K ≈ 0.224 < 15/64`, leaving room for a small nonzero residual.
Charge generation, full certificates, checking and all 18 outputs.

**After the first checks.** Both methods accepted the rotating example.
The single polynomial also worked backwards on TB-16 at `−1/64`, but
failed at `+1`. Rechecked `SpaceNewtonPath.low_ok`, `SpaceNewtonPairs.clearance`
and the [Cartesian step notes](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/cartesian_steps.md).
The lower test subtracts the absolute coefficient tail from the
constant term of a squared edge. Thus a passing trial cannot even
double that squared edge, regardless of the order or arithmetic.
Prove this limitation and transfer it to actual distances before
changing the verifier. Local steps restart the test at each new center.

**Before the second method.** `clearance_ceiling` and `Trial.diameter`
now prove the obstruction. GitHub searches for Picard/Chebyshev code
and radii-polynomial IVPs turned up an especially close formal precedent:
[Gameiro's Ch. 14](https://github.com/marciogameiro/Leanearized_ODE_Book/blob/1e5adad3e5467e0c04c525c9c0044f7965650d86/lean/LeanearizedODEs/Ch14.lean)
already checks Chebyshev IVP certificates in Lean, including a Lorenz
endpoint. Its polynomial-field checker takes a finite approximate
inverse and checks radii bounds. [Van den Berg–Sheombarsing](https://doi.org/10.3934/jcd.2021015)
validate coupled Chebyshev series on subdomains with a Newton-like
operator; Tables 5–6 compare validated integrators on Lorenz IVPs.
[OrbitAR7's Picard iteration](https://github.com/OrbitAR7/PicardChebyshevNRHO.jl/blob/main/src/picard.jl)
applies a Lobatto integration matrix to the first-order field and
transfers states between segments. Woollands' [C++ driver](https://github.com/woollands/picard-chebyshev-low-thrust/blob/HEAD/c/src/main_simulation.cpp)
actually uses Boost Bulirsch–Stoer. None of these inspected examples
establishes the signed full-state result here. This is a comparison of
implementations, not evidence of exclusive priority.

**Proposed, then deferred.** Use Lobatto interpolation as an untrusted producer: iterate on the
whole interval, integrating acceleration twice from launch. Check exact
affine restrictions of a single rational polynomial and its **global**
second derivative independently on a uniform cover. This preserves one
comparison and one endpoint evaluation. The costs include all sweeps,
basis conversion, coefficient growth and all cells; numerical convergence
of collocation alone would not imply acceptance.

**Decision gate.** Before implementing that change, test whether
subdivision could remove the amplification cost at all. As in TB-41,
inspect the comparison inequalities themselves. `Tight.Separated.transfer`
at launch bounds all three floors by actual launch distances. Thus even
perfect clearance checks leave a lower bound on comparison order in
terms of launch data alone. Check the corresponding constraint on the
allowed defect, separately from any lower bound on computation.

**Result: pause this route.** `Tube.budget` proves the order and
defect constraints at the level of arbitrary twice-differentiable
trials. With `K₀` the upstream response evaluated on the actual launch
distances, `(n+2)(n+1) ≥ 4(1+h²K₀)` and `δ ≤ 2^−(p+n+3)`.
Hence a fixed launch with positive masses costs at least linearly
many extra bits in the **defect tolerance** as `|h|` grows, even if
the motion is periodic. This is a limitation of this envelope, not
a conditioning theorem or a time bound for all solvers. An independent
cover could fix the diameter test but would retain this cost. The
[bounded benchmark](COST.md#single-arc-full-state-check-tb-39) shows
usefulness for a particular query, not a general stopping rule.
Retain TB-38 as the general ordinary-domain result; defer further
producer tuning pending a different long-time error argument.

## TB-43 · Can a rational launch supply the code?

**Before implementation, 17 December 2026.** Rechecked GitHub first:
`flyryan/three-body-lean` main `421224c2`, branches, issues including
PRs, visible forks and the pinned AW/AZ drafts above. Searched syzygies,
Sitnikov, automatic sequences, irrational phases and Lean Kepler orbits.
[Moth-I^13](https://github.com/Rexyysilent/three-body-moth13-cap) certifies
a periodic shooting box; [three-body-waist](https://github.com/Ratatosk32/three-body-waist)
uses inverse-square **potential**; [Beasley's Lean project](https://github.com/dicipler-pixel/three-body-lean)
studies shape geometry. None of these checks identifies a nonperiodic
rational launch with AW's symbolic itinerary. AW starts with the word.

* [Moeckel, Prop. 7.13](https://www-users.cse.umn.edu/~rmoeckel/notes/Math8520Notes.Latest.pdf)
  reduces planar homographic motion to Kepler motion of a central
  configuration. Compare [LeanPool](https://github.com/LeanPool/lean-pool/blob/main/LeanPool/PoincareThreeBody/RotatingEllipse.lean)
  on rotating coordinates and [Physlib](https://github.com/leanprover-community/physlib/blob/master/PhyslibAlpha/ClassicalMechanics/OrbitalMechanics/Hohmann/Dynamics/KeplerClock.lean)
  on inverse Kepler time. Reuse the pin's `SpatialKeplerInverse`,
  `SpatialKeplerOrbit` and `SpatialKeplerLaw`: `Ellipse.binary` gives
  global relative dynamics and period, not the three positive masses,
  rational initial state or a rounded time inversion algorithm.
* [Eisner–Konieczny, Cor. 5.2](https://arxiv.org/pdf/1710.08643)
  proves zero limiting correlation of automatic sequences with irrational
  polynomial phases. In particular an irrational rotation cannot be
  tracked to arbitrary uniform accuracy by automatic outputs: a nonzero
  Fourier mode of a continuous nonconstant signal would survive.
  This is an established obstruction; it is not a lower bound for
  algorithms retaining a real phase or for variable return times.

**Decision.** Formalize a quantitative, elementary version for TB-42.
Build the symmetric Euler ellipse from rational data. On a fixed
positive rational time step, identical binary states force identical
descendants while doubling expands a nonzero phase mismatch. Seek a
distance gap independent of window size and alphabet, and compare the
same launch on its exact period clock. This tests one candidate clock;
it cannot establish priority or rule out nonperiodic coded orbits.

**Converse check.** [Rule30PrizeKit, Automatic.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/equivalents/Rule30Equivalents/Automatic.lean)
already proves eventual periodicity implies automaticity. Mathlib
`Function.Periodic.int_mul` supplies integer multiples of a period.
Use the denominator of the exact step/period ratio as the modulus
when rational. Count those states; this is an existence criterion,
not a procedure for deciding irrationality of an input real.

**Two-launch test.** Rechecked the same sources and searched GitHub
Lean and the pin for incommensurate Kepler periods. At fixed gravity
parameter 1 the pin gives frequency `K³`. Keep the three masses and
all velocities fixed; vary only the initial radius to give `K=1`
and `K=√2`. This lets us test a universal real grid without assuming
nonperiodicity of either continuous orbit.

**Result.** [EulerClock.noCommon](../foundation/EulerClock.lean) rules out a
single positive real mesh for the uniform finite-state locality premise,
even for two rational Euler launches with separately chosen codes.
`Scale.criterion` characterizes the obstruction for each orbit. This
agrees with irrational-phase cancellation above; the Lean argument uses
dyadic expansion and produces a discrepancy at equal rational phases
without appealing to asymptotic correlation. Classical Kepler motion
is the control, not a new solution family. Exact period sampling works
on each orbit; the obstruction concerns the clock, not prediction per se.
See [cost and quantifiers](COST.md#uniform-sampling-obstruction-tb-43).
We still lack a bounded nonperiodic rational example. Next test whether
the launch determines a continuous phase or return section with effective
error bounds. A fitted frequency or a torus supplied independently of
the launch is insufficient.

## TB-44 · Which part of the phase must come from launch?

**Before implementation, 17 December 2026.** GitHub first: searched
invariant tori, three-body KAM, Kepler scaling and Lean formalizations;
checked visible branches, issues/PRs and forks of KAM-dev, senamakel
and flyryan (main still `421224c2`). Important overlap:

* [senamakel/three-body-problem](https://github.com/senamakel/three-body-problem/tree/24eee6bd4975d784b3ac878602e35c2633425b14/three_bodies/notes)
  is actively pursuing a general classification from initial data.
  Notes 27–28 propose prescribed return sizes via computable launch
  velocities and many rational long trips followed by escape. Note 50
  recovers binary phase given trip duration and outer binding at the
  turn. Those inputs cost something; recovering them from the launch
  is different from using them. The authors distinguish hand arguments
  from checked interval inputs. Note 124 concerns a formal series.
* [KAM-dev G1](https://github.com/scottnarmstrong/KAM-dev/blob/b6af80d73f92877f6320683c2a85987b5d765b6b/KAM/Frozen/Theorems/AposterioriKam.lean)
  assumes a parameterization, Diophantine frequency, strip and twist
  bounds, and small invariance error. Its nearby exact torus need not
  pass through the nominal launch. [Issue 8](https://github.com/scottnarmstrong/KAM-dev/issues/8)
  distinguishes a floating-point confinement test. [Figueras–Haro
  §§3–4](https://arxiv.org/pdf/2403.10152v1) numerically continue and
  refine a planar Sun–Jupiter–Saturn torus at chosen frequencies.
  [Bešević](https://github.com/ivan-fr/three-body-choreographies-kam/blob/main/paper/main.tex)
  assumes reduced-return enclosures. These are not procedures to
  infer the exact frequencies of a specified rational spatial launch.
* [Montgomery §3.4 (44)](https://www.crm.cat/wp-content/uploads/2022/06/bookQ-copy.pdf)
  and the pin's `SpatialSimilarityFlight.lean` give time scaling,
  including an upstream proof for regularized flights. [Punctuated
  Chaos (1)–(2)](https://arxiv.org/pdf/2308.14803) already describes
  linear Kepler phase drift under small perturbations. The pin's
  `fast_forecast.md` uses a different, unstable transverse perturbation
  of the Euler orbit for an input-precision obstruction.

**Decision.** Test the phase-only approach on a similarity family
through an arbitrary bounded, separated ordinary solution. Prove
two-sided finite-time estimates for differences of inertial velocities
at a common date, without periodicity. Use them to test a fixed
compact isometric phase model even with arbitrary initialization.
Account separately for identification of scale and for obtaining a
reference trajectory. This is about sensitivity along one direction,
not hardness for fixed inputs. Public searches do not establish priority.

**Packing comparison.** [Marco](https://doi.org/10.1134/S1560354713060051)
studies polynomial covering growth; [Labrousse–Marco Prop. 3.2](https://arxiv.org/pdf/1207.4937)
relates it to frequency rank on compact action-angle domains. Mathlib
`Dynamics.TopologicalEntropy.NetEntropy` compares separated sets with
covers. Use an elementary rational grid and pairwise witness times
instead. The Newtonian similarity segment need not be invariant, and
we assume no action-angle chart or integrability.

**Interpretation.** [The proved bounds](COST.md#launch-dependent-clock-tb-44)
agree with the linear phase drift known for Kepler motion and the
covering behavior expected for one varying frequency. We derive them
directly for spatial Newtonian velocities using the sign of a force
component at an isolated body, even if no frequency vector is known.
This neither contradicts fixed-frequency KAM nor proves that a given
launch misses every invariant torus. The conclusion rules out using
the same compact isometric phase evolution and continuous decoder for
all nearby scales. `Safe.readout` instead changes the rate using the
launch. The obstruction disappears as a reason to reject that method.

Rechecked the [published Figueras–Haro article](https://doi.org/10.1007/s00332-024-10109-4)
against the preprint record, senamakel's `STATUS.md` (general rational
return invariance remains open there), and [Sullivan's project](https://github.com/jacobrsullivan/3body)
(integrability obstructions and phase-error diagnostics). These do not
provide the missing reference predictor. The explicit regression orbit
here is periodic. For nonperiodic bounded motion the results apply
under the stated bounds, but do not provide a certified example.
Next remove similarity from the search and require a launch-dependent
description of genuinely changing shape before building a phase evaluator.

## TB-46 · Finite evaluation of the bounded branch

**Comparison before implementation, 17 December 2026.** Searched GitHub
for validated invariant manifolds, parameterizations, backward stable
propagation and Lean integrator proofs. Checked default revisions,
branches, open issues and PRs and sampled visible forks. The heads of
flyryan (`421224c29`), senamakel (`24eee6bd4`) and KAM-dev (`b6af80d73`)
match TB-45. The pin's `Newton.accel_lip` gives the usable constant
`4 G totalMass/d³` outside a gap floor `d`. AA discusses a growing mode;
the TB-45 enclosure for its reversed counterpart supplies a terminal
state with an explicit error for a particular real launch.

* [ThreeBodyProblemExamples.jl](https://github.com/jared711/ThreeBodyProblemExamples.jl/blob/d86c30741/07_HaloOrbitManifolds..jl)
  perturbs a halo orbit along a stable direction and integrates backward.
  This is a numerical restricted-problem example. A small perturbation
  alone gives no error guarantee for our specified nonlinear branch.
  [NRHO tori](https://github.com/jared711/nrho-lagrangian-tori/tree/932e74664)
  concern restricted return maps. [Loh](https://github.com/Aloh5/parameterization-method/tree/faa415e88)
  explicitly labels the Hénon/Lorenz scripts exploratory.
* [Capsule Math lesson 5](https://github.com/capsule-math/Computer-assisted-proofs-in-nonlinear-analysis/blob/adf5c136d/5-invariant-manifolds/application.jl)
  uses [RadiiPolynomial.jl](https://github.com/OlivierHnt/RadiiPolynomial.jl/tree/4768a916e)
  for a one-dimensional Lorenz stable manifold. It bounds a finite
  inverse, coefficient tails and a validation radius. Transferring
  that method requires Newtonian nonlinear coefficient and tail
  estimates and an identification with the TB-45 normalization.
* [PaperLib ForwardEuler](https://github.com/google-deepmind/formal-papers/blob/6fbdced1b/PaperLib/NumericalAnalysis/TimeIntegration/ForwardEuler.lean)
  proves local and global errors on subsets, including the issue of
  discrete invariance. [DynaLean](https://github.com/swarnava1207/DynaLean/blob/5c8ee13fe/DynaLean/EulerBound.lean)
  gives geometric error sums with model error. Reuse the standard
  argument, proving the numerical clearance during induction and
  keeping position and velocity errors separate.

**Primary sources.** [Pötzsche–Rasmussen §3](https://opus.bibliothek.uni-augsburg.de/opus4/files/602/mpreprint_07_041.pdf)
truncate a Lyapunov–Perron operator for difference equations and solve
a finite nonlinear system. [Mireles James–Murray](https://arxiv.org/pdf/1706.03345)
use Chebyshev–Taylor charts for periodic solutions including restricted
three- and four-body examples; Remark 2.1 distinguishes the numerical
defect check from validation. [Kalies–Kepley–Mireles James](https://arxiv.org/pdf/1706.10107)
validate a local Taylor chart at an equilibrium and propagate patches
with rigorous integration. [Barcelona–Gimeno–Jorba-Cuscó](https://arxiv.org/pdf/2611.34437)
assume a torus and its Floquet reduction for a map. These methods and
Cabré et al. above establish substantial overlap on both routes.

**Decision.** First test a finite calculation from `t+p` back to `t`,
including `t=0`, without reconstructing `[0,t]`. For a gap floor `0.99`
the pin gives force Lipschitz constant below 25. Weight velocity errors
by `1/5` to keep amplification at most `exp(5p)`, below the terminal
decay `exp(−6p)`. Verify a perturbed explicit Euler recurrence and an
unconditional finite real-arithmetic instance, with a step count
independent of `t` but exponential in precision. A high-order chart
would target practical cost; neither a generic integrator nor a nearby
stable orbit suffices to certify the particular launch.

**Rounding check.** [LeanCert](https://github.com/alerad/leancert/blob/fe6aa4903/LeanCert/Core/IntervalRat/Taylor.lean)
has rational exponential and trigonometric interval inclusions on
Lean 4.36. [FloatLib](https://github.com/lean-dojo/FloatLib/blob/1f57cff33/FloatLib/Numerics/Enclosure/Trigonometric/SinCosConvergence.lean)
proves convergence for fixed rational trigonometric arguments on 4.37;
[interval](https://github.com/girving/interval/blob/2562d37bb/Interval/Interval/Sincos.lean)
has reduced-argument series on 4.35. A primitive enclosure does not by
itself budget a whole step. Expose sufficient error contracts on the
bounded, separated numerical inputs actually reached, without importing
another workspace.

**Result and recheck.** [Back.read_error and Back.launch_error](../foundation/EulerBack.lean)
remove the infinite integrals from the formula for the TB-45 state,
including at zero. This uses the exact same branch because the error
recurrence compares with that solution throughout. `Back.rounded`
requires a seed and a step with proved error bounds on a fixed safe
domain; it does not implement rational arithmetic. [The cost](COST.md#finite-backward-recovery-tb-46)
is exponential in precision. At 64 bits the explicit launch mesh needs
about `10^239` force calls. Do not benchmark this mesh. Prioritize
validated high-order charts for practical cost, using the physical-time
normalization and weighted defect already available here.

An additional close GitHub match is senamakel's
[Euler direction §3](https://github.com/senamakel/three-body-problem/blob/24eee6bd4/three_bodies/leaves/b4-r-return-case-two-dichotomy.md)
and [follow-up §3.3](https://github.com/senamakel/three-body-problem/blob/24eee6bd4/three_bodies/leaves/b4-r-return-negative-side.md).
It treats equal masses and nearby rational starts leaving a neighborhood.
The follow-up explicitly distinguishes local instability from reaching
the required distant section. Our result for one incoming branch with
different masses answers neither their escape question nor rational
membership. The searches establish overlap, not exclusivity.

## TB-48 · What is unavoidably expensive?

**Before implementation, 17 December 2026.** Rechecked GitHub searches
for three-body oracle precision and PSPACE, including flyryan `421224c29`
and the senamakel overlap above. The pinned [AA final section](../foundation/three-body-lean/docs/drafts/fast_forecast.md)
already proposes the indistinguishable-input proof using the real
unstable Euler mode; [AF](../foundation/three-body-lean/docs/drafts/linear_precision.md)
also considers another clock. [Kawamura–Cook](https://arxiv.org/pdf/1305.0453)
distinguish names, queries and machine cost. [Sunaemon's Lean development](https://github.com/sunaemon/math/blob/main/polish-space/lean/PolishSpaceBook/ComputablePolishSpacesTTE.lean)
addresses represented spaces and oracle programs. Our target is the
information content of a transcript, independent of a machine implementation.
[Doron-Arad–Mossel p. 7](https://arxiv.org/pdf/2612.22767v1) explicitly
separate their varying rational launches from fixed input with varying
time. PSPACE-hardness would exclude a uniform polynomial-time solver
under `P ≠ PSPACE`, not establish mandatory high cost on every instance.

**Decision.** Specialize AA using TB-45. Reverse at the next whole turn
at or after integer `n`, so the reference launch is fixed and rational
while the remaining phase lies in `[0,2π)`. Bound the gap difference
uniformly there. Test whether every sound transcript along the exact
reference answers needs a query beyond `3n` bits. An exact rational
input string, a promise identifying the launch, and a real approximation
oracle have different semantics. Only the last admits this argument.

**Result and recheck.** [Precision.required](../foundation/EulerPrecision.lean)
proves the transcript bound for fixed masses and integer physical times
at absolute output error `2^−88`. The [cost interpretation](COST.md#an-unavoidable-precision-cost-tb-48)
requires charging for precision. This verifies a concrete instance of
AA's argument, not a priority claim or a formalization of the whole
draft. The whole-turn choice holds the rational reference fixed without
rotating the nonlinear solution. Unlike TB-44's compact decoder bound,
this applies to any sound answer from the specified information.
Unlike Doron-Arad–Mossel, it permits real alternative inputs and denies
the algorithm the exact launch string. Exact fixed-launch bit complexity
does not follow from either argument.

## TB-49 · Which general formulas can be excluded?

**Before implementation, 17 December 2026.** Instead of extrapolating
TB-48's measurement obstruction, test a fixed rational launch against
**exact finite Liouvillian expressions in physical time**. These allow
algebraic extensions, primitives and exponential primitives, not
arbitrary inverse functions, limits or precision-dependent programs.

**Direct prior art.** [Liouville's 1837 memoir](https://www.numdam.org/item/JMPA_1837_1_2__56_0.pdf)
explicitly addresses the eccentric anomaly as a function of mean
anomaly. [Jaoui–Kirby §5.4](https://arxiv.org/pdf/2510.26248) discuss
the equation `w−sin w=z`, credit Liouville and prove an independence
result. We need eccentricity `3/5` and the physical distance itself.
[Srinivasan Prop. 3.1](https://arxiv.org/pdf/1512.03615)
([journal](https://doi.org/10.1016/j.jpaa.2016.07.001)) gives an iff for
nonconstant Liouvillian solutions of `z′=R(z)` over algebraically closed
constants of characteristic zero: `1/R` must be a rational derivative
or a constant multiple of a rational logarithmic derivative.
[Kumbhakar–Roy–Srinivasan Remark 7.5](https://arxiv.org/pdf/2302.07083)
revisit this criterion in their classification. This is established
differential algebra, not a new nonintegrability claim.

**Software and proofs.** GitHub searches for Kepler, Rosenlicht,
Liouvillian autonomous equations and Lean included default sources,
branches, open issues/PRs and a sample of visible forks. The pinned
`SpatialKeplerInverse` and `SpatialKeplerLaw` supply the inverse clock
and its derivative. `EulerClock.first` already realizes it for rational
three-body data. [ATLAS](https://github.com/facebookresearch/atlas-lean/blob/eca069b77/MathlibExt/FieldTheory/Differential/ElementaryExtension.lean)
defines elementary towers and antiderivatives; Mathlib's
`FieldTheory.Differential.Liouville` concerns integration, not this
inverse problem. [ppt-lean](https://github.com/jayyswan/ppt-lean/blob/7dddeb5ec/notes/generalization/SHEARED-SINES.md)
studies geometric constructibility with Kepler-type implicit roots.
The reviewed results do not substitute for proving a tower obstruction
for this distance.

**Decision.** Use `r=1−(3/5)cos E` and `r E′=1`. From `r,r′` recover
`z=cos E+i sin E`. Its reciprocal rate is proportional to
`−3+10/z−3/z²`: the simple pole obstructs exactness and the constant
term obstructs a logarithmic derivative. Check both formally and
distinguish any use of a published theorem from Lean coverage.

**Result and recheck.** The rational criterion in Srinivasan Prop. 3.1
indeed applies to this phase, over `ℂ`. [KeplerTower](../foundation/KeplerTower.lean)
proves the needed special case independently, including finite tower
descent, without assuming the classification or algebraic closure of
the constant field. [KeplerInverse](../foundation/KeplerInverse.lean)
strengthens the reduction to `s=r²`: `s′=(6/5)sin E` and
`exp(iE)=(5/6)(34/25−s−(s′)²/4+i s′)`. Thus `Inverse.obstruction`
gives a globally ordinary rational launch for which **no right germ**
of the distance is Liouvillian. `Model.no_positions` excludes simultaneous
position readout for bodies 1 and 2. The comparison is with finite
expressions in physical time; it does not settle parameterized definite
integrals, arbitrary implicit functions or efficient approximation.

Rechecked the public heads of `flyryan/three-body-lean` (`421224c2`),
`senamakel/three-body-problem` (`24eee6bd`) and `scottnarmstrong/KAM-dev`
(`b6af80d7`), including branch and fork samples and open issues/PRs.
The indexed code search for Liouvillian or Rosenlicht in these three
repositories returned no matches. Their orbital clock, rational
itinerary and KAM work respectively answer different questions.
These checks do not establish priority or exclude parallel work.
