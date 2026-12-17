# Lean proofs we can reuse for direct prediction

[Research register](../RESEARCH.md) · [R14](R14.md) ·
[Optional Lean check](../CheckPaperLib.lean) · 17 December 2026

**Start with `PaperLib.Analysis.ODE.Wronskian`.** It supplies a solution
of the linear variation equation through any vector at any time. We used
it to prove the uniform lower bound in [Date metric §3](../paper/date-metric.pdf).
The proof works on a real Hilbert space. It requires no eigenvector
selection, return-time integration or known frequencies.

## What the new proof checks

Let `P(t)` be a periodic differentiable symmetric bilinear form on the
trial line and `B(t)` a continuous linear operator with `‖B(t)‖ ≤ J`.
Take `d = a + 2J > 0`. Check just `P(0) ≥ 0` and, everywhere on the line,

```
P′(t)[x,x] + 2P(t)[x,B(t)x] ≤ aP(t)[x,x] − ‖x‖²/2.
```

Then `P(t)[x,x] ≥ ‖x‖²/(2d)` for every time and vector. In particular,
strict positivity follows from the checks. Only `P` has to be periodic.

1. For `u′=Bu` put `Y=P[u,u]`, `N=‖u‖²`. Then `Y′≤aY−N/2` and
   `N′≥−2JN`. At arbitrarily late returns `T`, `Y(T)≥0`. Since
   `exp(−at)Y(t)` is nonincreasing, `Y≥0` everywhere.
2. Put `D=2dY−N`. The same inequalities give `D′≤aD`. For `t≤T` set
   `Z=2Y+(T−t)D`. Then `Z′≤aZ−2dY≤aZ` and `Z(T)≥0`. If `D(s)<0`,
   choose a return `T>s+2Y(s)/(−D(s))`. This gives `Z(s)<0`, impossible.
   This is [`return_bound`](../ThreeBody/DateMetric.lean). It only
   needs arbitrarily late nonnegative values.
3. [`periodic_lower`](../ThreeBody/DateMetric.lean) applies this to
   each initial vector. [`periodic_lower_of_continuous`](../CheckPaperLib.lean)
   supplies the solution `u(t)=linearPropagator B t s x` using
   [two PaperLib lemmas](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/ODE/Wronskian.lean#L116-L201).
   This is an existence argument. The prediction algorithm need never
   construct the propagator.

The result validates a proposed form. Whether real polynomial growth
forces a form of affordable Fourier width and coefficient size is still
[R14](R14.md).

## Checked imports and their limits

The [audit](../CheckPaperLib.lean) names all 17 external declarations.
The cited version of PaperLib defines several of them in the `TauCeti`
namespace. Import the indicated **PaperLib** modules.

| Proof target | Existing source and useful conclusion | Remaining work |
| --- | --- | --- |
| R9, R12–R14 transport | [Wronskian](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/ODE/Wronskian.lean#L116-L273): inverse, both time derivatives and variation of constants with continuous forcing | For an error only defined to first exit, localize the global solution identity or use uniqueness on that interval. |
| R14 §4 phase dependence | [ParametricAnalytic](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/ODE/ParametricAnalytic.lean#L613-L623): analytic, invertible fundamental matrix on an open convex time interval with finite-dimensional real parameters | Real analyticity alone gives no quantitative width through `H²`. |
| R9, R12–R14 density | [KroneckerContinuous](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Dynamics/Torus/KroneckerContinuous.lean#L136-L144): positive real line dense modulo one from rational independence | Scale angles by `1/(2π)`; this is for the **true** line, not a rational trial. |
| R9, R14 Fourier tails | [AnalyticStrip](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Dynamics/Hamiltonian/AnalyticStrip.lean#L886-L899) and [StripFourierSolver](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Dynamics/Hamiltonian/StripFourierSolver.lean#L571-L575): periodic extension, coefficient bound `M exp(−s‖k‖₁)`, reconstruction and directional differentiation | Apply entrywise, sum the discarded modes and bound the residual of the finite system. These steps do not require Diophantine frequencies. |
| R14 §7 conformal quotients | [Scalar strip solver](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Dynamics/Hamiltonian/StripFourierSolver.lean#L1355-L1372) solves `Dωu=g` for bounded analytic zero-mean scalar data on a narrower strip | The bundled estimate assumes Diophantine divisors. For R14's weaker subexponential condition reuse coefficient decay and sum separately. |
| R13 constant normal rates | [Diophantine](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Dynamics/Hamiltonian/Diophantine.lean#L1103-L1118): bounded scalar inverse for `Dω+λ`, `λ>0`, with loss `1/λ` | No varying matrix splitting or selection of a launch branch. |
| Euler vertical variation | [Floquet](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/ODE/Floquet.lean#L585-L679): powers of the return, boundedness for absolute trace below two, existence of growth above two | For the [Euler equation](../cmd/eulercheck/README.md#why-the-linear-classification-has-an-error-bound) use `[[0,1],[−1−7β/(1+e cos θ),0]]`, period `2π`, trace integral zero. Still prove the discriminant enclosure in Lean and that the chosen vertical vector excites the growing mode. |
| R1–R3 time derivatives | [AutonomousJet](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/ODE/AutonomousJet.lean#L411-L418): iterated time derivatives equal autonomous jets | The lemma requires a globally smooth enough field. Use the polynomial reciprocal-length lift; time derivatives are distinct from launch derivatives. |

## Reproducing the optional check

Lean `v4.36.0`, [Mathlib `fc4f59e5`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842),
[PaperLib `73c76b4b`](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86)
and [TauCeti `d91980bd`](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0).
The last two are the `v4.36.0` releases. The local check built the
unmodified import closure (15 PaperLib and 105 TauCeti modules) in a
separate directory against the project's Mathlib. Only the propagator
module and its dependencies (10 modules in total beyond Mathlib) are
needed for the new theorem. The additional imports check future reuse.

With `PAPERS` set to an absolute checkout of the indicated PaperLib
revision and its pinned dependencies, the corresponding Lake commands
from this repository are:

```sh
lake build
lake env lean Play.lean
lake -d "$PAPERS" build PaperLib.Analysis.ODE.Wronskian \
  PaperLib.Analysis.ODE.Floquet PaperLib.Analysis.ODE.ParametricAnalytic \
  PaperLib.Analysis.ODE.AutonomousJet PaperLib.Dynamics.Torus.KroneckerContinuous \
  PaperLib.Dynamics.Hamiltonian.StripFourierSolver
export PAPER_PATH="$(lake -d "$PAPERS" env printenv LEAN_PATH)"
lake env sh -c 'LEAN_PATH="$PAPER_PATH:$LEAN_PATH" lean -DwarningAsError=true CheckPaperLib.lean'
```

All 18 audit outputs (including the bridge) used only `propext`,
`Classical.choice` and `Quot.sound`. Use each package's own elaboration
options: applying PaperLib's settings to TauCeti produced a typeclass
timeout in `Determinant/Endomorphism.lean` in the initial combined
build. The failed chain built with TauCeti's ordinary options.
See [the source comparison](../PRIOR_WORK.md#tb-56--supporting-proofs-for-the-date-metric)
for incompatible projects, alternative proofs and the remaining gaps.
