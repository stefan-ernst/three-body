# Premise audit: TB-184–198

20 December 2026 · [Register](../RESEARCH.md) · [Working set](../ACTIVE.md)

**Decision.** Keep the checked planetary results. Do not cite the
extensions below as unconditional consequences of them. In particular,
the physical almost-collision premise of R16-close needs the
[TB-198 paper repair](R16-close-T.md). The check below finds a missing term in the cited proof, but
the corrected one-sided determinant is still nonzero in the hierarchical
regime. No counterexample to a prediction theorem was found.

The reports refer to [6b9b0939](https://github.com/stefan-ernst/three-body/tree/6b9b0939).
I checked the changes through [0213431d](https://github.com/stefan-ernst/three-body/tree/0213431d),
including the new R29-E. These are checks of statements, dependencies,
selected derivations and finite certificates. They do not independently
prove all the analytic arguments in the papers.

## What can still be used directly?

* **TB-158.** In [Prediction](../kam/Prediction.lean) `inverse_grid`
  uses the binary trial implementation, planetary normalization and
  five-tori, `CellScale.grid_ready` and `grid_through`. The
  [independent contract](../scripts/contracts/VerifiedGrid.lean) checks
  one selected rational mass scale `(1,μ,μ)`, one box, machine and
  polynomial, a positive fraction of each sufficiently fine full grid,
  then **all** signed rational dates through `2^(B−b₀)` and precisions.
  It charges rejections. No lunar, collision, eight, scalar inverse,
  hardness or formula exclusion premise occurs. The ordinary-domain
  guarantee of `full_inverse_grid` does not extend the polynomial bound
  to every launch.
* **TB-188 / TB-156.** `inverse_cells` proves preparation, including
  radius `2^129`. [ClosedCells](../scripts/contracts/ClosedCells.lean)
  separates `trained` from `checked`. The latter needs
  [Transfer](../ThreeBody/CellScaleGate.lean) (eventual onset **before**
  corner, precision and common trial; initial tests and collected
  errors) and [Bodies](../ThreeBody/CellScaleCost.lean) (all attempts
  including failures, and rational readout). The paper's `N^42` kernel
  bound counts 20 adjugate factors plus the target, each `O(N²)`;
  this alone gives neither premise. The priced all-real record, R19b
  phase variation and fixed-real oscillation test must stay separate.
  **TB-159** uses preparation and the corner proof, not `checked`;
  its degree obstruction survives even without an efficient cell record.
  See the [gate and wire cross-check](R16e-cell-scale.md#5-contract-review).

## Two different torsion tests

For an action expansion `Φ(β)+a(β)I+b(β)I²+…` the Hessian determinant
at zero is `2bΦ″−(a′)²`. For example `β²/2+βI+I²/2` has determinant
zero although dropping the quadratic term gives `−1`. Comparing the
determinants of the two summands cannot prove nondegeneracy.

**TB-184 / TB-149.** [Zhao 1308.5529](https://arxiv.org/pdf/1308.5529)
Theorem 6.1 is at fixed spin magnitude after reduction. Appendix C's
comparison is insufficient, but [R16-lunar §2](R16-lunar.md) does
**not** use that inference. At `h=1`, the linear coefficient is 4,
its averaged derivative is `20⟨sin²g⟩=10` and the averaged quadratic
coefficient is `−2+20⟨sin²g⟩=8`. Thus the two-action determinant is
`16·2−100=−68`, not `−100`. Differentiating the `y⁻³` factor gives
the third column `(−12,−6,8)` and determinant `32`. The canonical
scaling gives exponent `2(0+2+3+3+4)=24`. In
[Biasco–Chierchia (16)](https://arxiv.org/pdf/1612.01903) the implied
smallness scale is at least a constant times `ε^192`, so the proposed
`O(ε^1000 log⁸(1/ε))` would suffice. A nonzero spin direction is
recoverable from the launch, so rotating the vertical section over a
local direction disk has a smooth local inverse; a **fixed magnitude**
section would still be one dimension short.

These checks do not establish the joint averaging bounds, physical
five-frequency family or its off-graph estimates. The
[contract](../scripts/contracts/LunarGrid.lean) requires positive
ambient twelve-volume of `StableGraph` references (`Family m`).
The engine precedes the masses; box, fraction, margins, onset and
polynomial may depend on them. Keep [R22d §3](R22d.md) conditional
where it uses the lunar hierarchy. The lunar application of R28-grid
also needs this physical family.

**TB-185 / TB-198 / TB-148.** [Zhao 1308.2484](https://arxiv.org/pdf/1308.2484)
uses a different boundary. Appendix A gives the odd octupole factor
`σ₀²−σ₁²`, zero at equal inner masses (relevant to Lemma 7.2).
Unequal masses avoid that cancellation but do **not** settle §6.2.2:
Appendix B, Lemma B.1 retains only the linear term of the action
expansion when evaluating torsion. Here is a check directly from its
displayed quadrupole, without the overall nonzero constant.

Take `d=α−β>0`, `δ=d+x`, `s=sin²ω`. Write
`Z=(α²−β²−δ²)²/(4β²)` and
`W=−2δ²+Z+5(1−δ²)s(Z/δ²−1)`. At fixed `d>0` expand
`W=−d²−[A(1−s)+Cs]x+[D(1−s)+Es]x²+O(x³)`. Direct differentiation gives

```
A = 2d(2β+d)/β,                C = A+10(1−d²)(1+d/β)/d,
D = −(β+d)(2β−d)/β²,
E = D+5[(1−d²)(3/d²+3/(βd)+1/β²)+4(1+d/β)].
```

For small positive `d` both `A,C>0`. Put `I=⟨x⟩` in the same action
convention as the appendix. Invert the energy at each angle, average,
then invert the mean as in R16-lunar. For `f=(AC)^(−1/2)` the average
of `1/[A(1−s)+Cs]` equals `f` by the tangent substitution. Two
derivatives under that integral give the quadratic coefficient:

```
(W+5/3)/β³ = Φ + a I + q I²/β³ + O(I³),
Φ = (5/3−d²)/β³,       a = −√(AC)/β³,
q = [D(f_AA+f_AC)+E(f_CC+f_AC)]/(2f³).
```

Indeed, with `u=A(1−s)+Cs`, `v=D(1−s)+Es` and energy decrease
`e=W(d)−W(d+x)`, one has `x=e/u+ve²/u³+O(e³)`. Thus the
coefficient in `W` after inversion is `⟨v/u³⟩/f³`, with a positive
sign. Equivalently
`8ACq = D(3C²+AC)+E(3A²+AC)`. This simplification keeps the
cancelling singular terms together.

Differentiate in `β` **at fixed α**, i.e. use `∂β−∂d`, before sending
`d↓0`. Substitution and cancellation give

```
q → 7/2 + 25/(16β²),      Φ″ → (20−2β²)/β⁵,
(a′)² → 1125/(2β⁸),
2qΦ″/β³ − (a′)² → −(56β⁴+1715β²−250)/(4β¹⁰).
```

The omitted contribution is even of larger order at large `β`.
The full limit is negative there. This is an iterated limit at `I=0`
from the regular side, **not** a proof in nonsingular coordinates
through `d=0`. [TB-198](R16-close-T.md) supplies a regular section,
an independent quartic check and a zero-energy transfer on paper.
This finding concerns the cited arXiv argument, not every
version of the theorem.

[R16-close](R16-close.md) assumes the described family.
Its [clearance reductions](../scripts/contracts/BinaryClearance.lean)
do not supply it. Prediction uses a dyadic launch oracle and an
ordinary-motion promise. Independent ordinary verification still costs
`O((1+|T|) poly(1+bits(T)+p))`; a grid transfer (TB-170) needs its own
proof. Conditional algorithm work can continue.

## Other inputs and decisions

* **TB-186 / TB-187.** [Kapela–Simó §5.2](https://arxiv.org/pdf/1105.3235)
  prints `−1.2929708570`. The [CAPD archive](https://ww2.ii.uj.edu.pl/~kapela/papers/KAM/KAMstability.tar.gz)
  uses `−1.292970857122000`, zero spin, three crossings and a real
  determinant part in `[-15.413,−15.332]`. Use the archive normalization.
  [Maissouradze §7.1 and §12.4](https://arxiv.org/pdf/2612.29181)
  gives Cartesian contraction `<7·10⁻⁶` and the quoted response
  intervals. The reciprocal ordering is `d₃<d₁<0<d₂`. I compared all
  twelve targets padded by `10⁻²⁵` with `result/eight.txt`'s `X`
  using rational arithmetic; the smallest remaining margin was
  `10673239/10³⁰`. This verifies the box match, not the external
  programs. [Ding–Shang 4.1](https://arxiv.org/pdf/1805.03425)
  requires the map smallness and nondegeneracy estimates; its section
  measure is not physical launch volume.
  [EightSuspension](../scripts/contracts/EightSuspension.lean)
  takes the date predicates as inputs. Keep [R16-eight](R16-eight.md)
  planar (eight-volume); [R16-tilt](R16-tilt.md) additionally needs
  weighted normalization, symmetry, KAM, volume and cost proofs for
  twelve-volume. [R20d-cycle §3](R20d-cycle.md) uses the external
  branch directly, not that spatial conclusion. The subsequent
  [R20d-torus](R20d-torus.md) at `1839e109` uses R16-tilt §§2–4
  and the planar suspension, not the spatial volume claim.
* **TB-189.** [R16x §1](R16x.md) already requires a compact embedded
  invariant analytic Lagrangian carrier, positive circle clock and
  quantitative `q_l` bounds through order `l` with `2⁻ˡ` preservation
  error. [SectionClock](../scripts/contracts/SectionClock.lean) does
  not construct them. The abstract Hamiltonian in §6 does not decide
  the Newtonian growth-only question.
* **TB-190.** Keep [R26](R26.md), [R27](R27.md) and [R28](R28.md)
  conditional on their respective paper arguments. R26 fixes the
  library over a countable base before the independent launch; R27
  allows launch-dependent linear systems at the stated triple; R28
  adds scalar rational first-order gates and a generic mass case.
  The [fixed](../scripts/contracts/ImplicitGate.lean),
  [return](../scripts/contracts/ReturnIdentity.lean) and
  [mixed](../scripts/contracts/ScalarGate.lean) algebra does not prove
  the physical loops, Picard–Vessiot transport, implicit prescription,
  recentering or bounded codimension where required. Do not use these
  to abandon coupled nonlinear, higher-order scalar or nonregular models.
* **TB-191 / TB-192.** The selected mass in `fast_rows` satisfies
  `0<μ<1/3`; that does **not** imply the same-mass generic exclusion
  `(G)`. [R28-planetary](R28-planetary.md) requires the physical return,
  continuation, group closure and observation/transport arguments
  beyond [PlanetaryReturn](../scripts/contracts/PlanetaryReturn.lean).
  For [R28-grid](R28-grid.md), [Binyamini, Cor. 1](https://arxiv.org/pdf/1406.1858)
  fits `n=d=s, δ=s²` for nonsingular finite contact; this is why the
  compiled time component must be nonzero. The compiler, properness
  from `(G)` and projection still matter. [FormatRows](../scripts/contracts/FormatRows.lean)
  proves a fixed-polynomial count and a conditional growing-format
  bound. Quote `Ω(√(B/log B))` only for charged exact formats regular
  at zero on almost all selected rows with these inputs. No running
  time or singular-format exclusion follows.
* **TB-193.** [Doron-Arad–Mossel v1](https://arxiv.org/pdf/2612.22767v1)
  E.1 gives the regular pre-kick comparison immediately **before**
  (461); (461) bounds the reciprocal error. Equation (477) concerns
  the terminal physical distance. [TB-175](TB-175.md) checks finite
  examples, not uniform physical realization. [R29](R29.md)'s hard
  family uses external estimates; high shift width alone also occurs
  on easy flybys. [R29-C](R29-C.md) concerns a normalized interior
  gap at `7n−1` versus `7n`. [R29-D](R29-D.md) uses **three** dates;
  its adjacent-bit result is for a rescaled window minimum. Since the
  snapshot, [R29-E](R29-E.md) separately proposes one input-dependent
  date under DAM and additional expansion bounds. Neither (477) nor
  the [finite decisions](../scripts/contracts/EncounterAudit.lean)
  alone gives that result. Keep the physical and cost reductions
  conditional; there is no general classification. The subsequent
  [R29-F](R29-F.md) also assumes DAM v1 and separate paper estimates.
* **TB-194.** [R25a §1](R25a.md) requires energy, spin and a fixed
  stencil of one light body's component with absolute errors at most
  `2^−(p+C)`; nearest rounding is sufficient, not necessary.
  [ScalarSamples](../scripts/contracts/ScalarSamples.lean) assumes
  identities and margins. The R25 global inverse (TB-177), common
  grid and cost are paper inputs. Charge all scalar calls. No reply
  verification, membership decision or new scalar predictor follows.
* **TB-195.** [R17-cell](R17-cell.md) and [R17-cell-A](R17-cell-amplitudes.md)
  concern a positive fraction of closed cells at selected `(1,μ,μ)`
  through `N²`. The planetary torus theorem does not implement the
  spin chart, normal form, five common labels, moment search or paid
  verification. [Spectrum](../scripts/contracts/Spectrum.lean) and
  [PhaseAmplitude](../scripts/contracts/PhaseAmplitude.lean) check
  estimates. Seed discovery uses state and reciprocal moments. Only
  the scalar-to-state corollary through `N²/2` additionally needs R25a.
* **TB-196.** [R17g](R17g.md)'s modular image has determinant `948`
  modulo `1033`. Nonzero reduction can witness nonvanishing; zero
  entries do not prove exact cancellations. [SexticExchange](../scripts/contracts/SexticExchange.lean)
  does not identify the Newtonian jet or prove radial cancellation,
  continuation, shooting, integration cost or finite-time growth.
  Keep dependent saddle arguments in R17h–j conditional where they
  use those inputs. The obstruction is to a specified adjoint frame,
  not polynomial prediction or a claim of infinite-time chaos.
* **TB-197.** [R7-burrau](R7-burrau.md) pays for 3,895 prefix steps
  to 72. Its rate allowance `1.37b≈8.23·10⁻⁶` exceeds the computed
  shift `≈2.79·10⁻⁶`. The width target passes at 1,000 and fails at
  10,000. [TidalClock](../scripts/contracts/TidalClock.lean) does not
  prove the physical constants or run the rational replay.

## Checks

Both `scripts/audit_lean.py --claims main` and
`scripts/audit_lean.py --lakefile lakefile.kam.toml --root kam --claims kam`
passed at `0213431d` (715 and 55 files respectively; only `propext`,
`Classical.choice`, `Quot.sound`). The main audit also passed with
`1839e109` integrated (716 files). This checks the implications as
written. The following
bounded replays matched the published values:

```
python3.13 -I -S -B scripts/eight_match.py     # residual < 10^-29; 12 targets
python3 -I -S -B research/r17g.py             # all eight rows, determinant 948
python3.13 -I -S -B research/r7_burrau.py     # pin dcfa48c; widths 0.012773, 0.820222
```

The widths are from the printed outward endpoints. The one-sided
algebra above was also checked by exact symbolic simplification, not
by sampling trajectories. No independent CAPD, KAM or DAM proof is
implied by these checks.

**21 December follow-up.** [TB-198](R16-close-T.md) gives a paper
argument for the missing physical family. The updated Lean audit
including the new cancellation and determinant checks passed on 718
files with the concurrent TB-179 and TB-199 results. The conditional
statements above remain the scope of the prediction contracts.
