# R16-learn · Constructing compressed columns from launch

[Register](../RESEARCH.md) · [R16 §§3–5](R16.md) · [Promise](R16-P.md) ·
[Checker](R16-check.md) · [Comparison](../PRIOR_WORK.md#tb-70--from-shared-approximation-to-a-launch-only-program)

**[Version 1, 18 December 2026](https://github.com/stefan-ernst/three-body/blob/48f9c362ce276ce64621fdb1c3f1a4ad954691de/research/R16-learn.md) (TB-70).** Given the shared approximation
property on a finite horizon, uniform derivative bounds and local
analytic estimates, does a single program produce an accepted certificate
in polynomial bit time? In the undamped lift, can we avoid learning
two-address labels?

**Partial Lean result.** `Setup.state_column` constructs a rational
TB-69 `Column` for each Taylor coefficient of each of the 21 state
coordinates on **every** mesh cell. `Data.tangent` controls the
differences of the same labels in the full ambient space. The programs
use only rational launch data, the direction of time and integer
budgets. The real flow, true mesh and approximants appear only in proofs.
`BlockVolume.source_inverse` gives an exact polynomial formula for the
inverse needed to form the two-time kernel. These are statements about
columns, calls, and an exact identity. The bit bound and passage from
the learned columns to all the finite tests remain to prove.

## 1. Finite theorem and budgets

Use `ThreeBody.BlockLearn.Setup` in [BlockState](../ThreeBody/BlockState.lean).
At horizon `2^n` cells of length `2^(−depth)`, choose `s=4u`, `u≥1`,
degree and fractional precision `D=16u`. Assume [Promise](../ThreeBody/BlockPromise.lean)
at `s`, degree `d`, log height `A`, on coordinates divided by `2^box`.
One polynomial per duration covers **all** eligible starts for this
launch. The coefficients may change with the launch. `Data.Bounds`
also requires:

* The mesh starts at the exact reciprocal graph. The flow obeys the
  semigroup and mesh identities and is `J`-Lipschitz on the enlarged
  tubes of radius `(J+1)2^(−4u)`. The smaller tubes fit the scaled box.
* On these starts the cell coefficients through `D` are polynomials
  in the **unscaled** argument of degree at most `l`, log height at
  most `B`. They agree with a formal series satisfying the signed
  polynomial ODE, with endpoint tail at degree `j` at most `H 2^(−j)`.
  The coefficient maps and identity have Lipschitz constant `J` and
  component magnitude at most `M−1` in the enlarged zones.
* `2^(−D)(1+H) ≤ 2^(−12u)` and [Slack](../ThreeBody/BlockEnvelope.lean)
  for `C=1+2J²`, with `g≤u`, `2ng≤u`, `2^g` dominating `2+J`, `C`
  and `2+bM+2b(C+1)`. These are inequalities on the budgets. They
  make no reference to the learned labels.

Here `b=(d+ld+1)^21`. By [Budget.compose](../ThreeBody/BlockCompose.lean),
substituting a mesh polynomial into a local polynomial takes log height
at most `A′=A+B+l(A+21(d+1))+21(l+1)`. Multiply by one inner polynomial
at a time, bounding the number of its monomials by `(d+1)^21`. The
degree multiplies; the constant `d` added to `ld` also permits endpoint
labels. The [common fit](../ThreeBody/BlockState.lean) uses only the
Lipschitz bound on the **true local coefficient**, never on the
approximation. Its output error is at most `2^(−12u)`. Composing before
learning matters: taking powers of learned time columns up to degree
`D` could cost width exponential in `D`.

## 2. Recursive learner and replay

The [launch](../ThreeBody/BlockLaunch.lean) rounds each component
down, using `⌊√⌊2^(2D)/q⌋⌋ / 2^D` for a squared gap `q`. At a leaf
[the recurrence](../ThreeBody/BlockTaylor.lean) evaluates the fixed
polynomial field by rational convolutions, with signed step
`σ/2^depth`. The formal-series equation implies agreement coefficient
by coefficient before rounding.

The [rational table](../ThreeBody/BlockBasis.lean) starts at `2^(−a)I`,
`a=A′+12u`, with zero dummy labels. It maintains a dual by a single
pivot on each miss. `Table.cramer` identifies the exact weights with
determinant ratios, without evaluating a permutation sum. On a hit
round weights and endpoint scalars, leaving the implicit arrays as
linear combinations. On a miss [run](../ThreeBody/BlockRun.lean)
passes the completed rounded left endpoint to the right call. Their
store excludes the current table. Insert only the completed split,
replacing a weight with magnitude greater than two.

Each replacement doubles absolute determinant at least. Clipping the
feature row to the unit box (inactive on the promised branch) makes
the volume bound unconditional. From `b!≤2^(b²)` there are at most
`b²+ab` splits per height, and at most `1+2n(b²+ab)` calls **including**
hits and leaves. The [joint induction](../ThreeBody/BlockAccuracy.lean)
maintains an error bound on stored splits against the linear functional.
Right starts are proved good using the completed left theorem, without
assuming that the recursion stays in its domain. The [specialization](../ThreeBody/BlockStateProof.lean)
gives at height `k` the completion bound `2^(gk−12u)` and start radius
`2^(g(2n−k)−6u)`. In particular the latter never exceeds `2^(−5u)`.

Every split has an immutable number within its height. At hits
the recorded entrance weights refer to those numbers, even after
the active rows are replaced. [The compiler](../ThreeBody/BlockCompile.lean)
proves disjointness of writes by consecutive subcalls and agreement
of every stored reference with its value on arbitrary suffixes.
The dense MSB-first width is `b²+ab+1`, including room for the
constant leaf boundary. [BlockProduct](../ThreeBody/BlockProduct.lean)
checks the reversal into TB-69's transposed LSB-first contraction
and identifies the selected leaf with the integer address. At every
valid address `state_column` gives absolute coefficient error at most
`2·2^(−10u)` relative to the exact mesh, including launch error.

## 3. Tangent and inverse without a second learner

Use the same query and program on the rounded launch and its 21
positive coordinate shifts of size `η=2^(−6u−1)`. Some shifts leave the
physical graph. All 22 runs satisfy the original start bound and use
the **same** (P). Assume `Data.Variation` for the actual coefficient
maps: along each such segment from the exact launch the derivative
exists and differs from its value at zero by at most `Jt`. The
[difference theorem](../ThreeBody/BlockDifference.lean) gives

```
|computed slope − actual tangent entry| ≤ 4·2^(−10u)/η + Jη.
```

The mean value theorem is applied to the true map. No derivative of
a pivot decision, rounded value or existential polynomial is involved.

Let `U(t)` be the full fundamental matrix from the launch, `U(0)=I`.
Only the three inverse-length equations contribute to the trace of
the signed field derivative. Each contributes `3w′/w`. In
[BlockVolume](../ThreeBody/BlockVolume.lean) differentiating the
determinant row by row therefore gives

```
det U(s) · ∏ₑ wₑ(0)³ = ∏ₑ wₑ(s)³.
```

On the true graph `wₑ² gapₑ² = 1`. Consequently

```
U(s)⁻¹ = adj(U(s)) · ∏ₑ (wₑ(0) wₑ(s) gapₑ(s)²)³.
```

This is a **fixed-degree** polynomial, unlike general inversion
of a train. It explains why the undamped lift allows a different
assembly from the joined Green labels in R16 §5. The proof uses only
the graph identities, the ODE, the diagonal partials and the matrix
variational equation. The identity is about exact arguments, not a
claim that rounded columns invert one another.

## Remaining implication

For `K(t,s)=U(t)U(s)⁻¹`, propagate the errors through fixed-degree
polynomial arithmetic, repair joins and prove [the checker slack](R16-check.md#contraction-and-sufficient-slack).
Account for the `8^n` squared contraction loss. Prove polynomial
height and binary execution bounds including the actual verifier,
readout, and uniform choice or scheduling of budgets. A bound on
calls or the existence of short products alone does not settle TB-70.
