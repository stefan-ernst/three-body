# R16-learn · Constructing compressed columns from launch

[Register](../RESEARCH.md) · [R16 §§3–5](R16.md) · [Promise](R16-P.md) ·
[Checker](R16-check.md) · [Comparison](../PRIOR_WORK.md#tb-70--from-shared-approximation-to-a-launch-only-program)

**[Version 1, 18 December 2026](https://github.com/stefan-ernst/three-body/blob/48f9c362ce276ce64621fdb1c3f1a4ad954691de/research/R16-learn.md) (TB-70).** Given the shared approximation
property on a finite horizon, uniform derivative bounds and local
analytic estimates, does a single program produce an accepted certificate
in polynomial bit time? In the undamped lift, can we avoid learning
two-address labels?

**[Version 10, 18 December 2026](https://github.com/stefan-ernst/three-body/blob/79fe84dc57c06a72a1be09b6d4363f655865a1b0/research/R16-learn.md).** [Section 14](#14-the-launch-only-machine)
closes the implication. [Binary.launch_only](../ThreeBody/BlockComplete.lean)
gives one finite binary machine, with a polynomial time bound for
each fixed pair of growth exponents. The hypotheses concern the
finite-horizon mathematics, including (P). They do not concern the
accuracy or cost of a constructor.

**[Version 9, 18 December 2026](https://github.com/stefan-ernst/three-body/blob/90631ed4631efbf448a082d22d0a06321974282f/research/R16-learn.md).** [Section 13](#13-verifying-the-six-network-tests)
proves polynomial execution of the complete checker. Only the array
constructor remains in the machine reduction.

**[Version 8, 18 December 2026](https://github.com/stefan-ernst/three-body/blob/cc1697d0bcb5ec07ea4f8e6c46c706445d36053d/research/R16-learn.md).** [Section 12](#12-exact-sampling-from-compact-arrays)
proves polynomial execution of sampling and rounded readout on the
actual certificate prefix. Construction and network tests remain open.

**[Version 7, 18 December 2026](https://github.com/stefan-ernst/three-body/blob/e83ec232cc378359bb6dcce582489b3819fb104e/research/R16-learn.md).** [Section 11](#11-binary-arithmetic-and-the-scalar-tests)
charges normalized rational arithmetic, initialization of the 22
starts, final rounding and the scalar checker on TM2. The remaining
programs operate on arrays of variable size.

**[Version 6, 18 December 2026](https://github.com/stefan-ernst/three-body/blob/0e1a2875069ac60b0dd86f71279634d490c7cd78/research/R16-learn.md).** [Section 10](#10-running-the-trial-on-six-bit-stacks)
proves costs on the finite binary machine for the trial control,
budget decoding and scalar fields. The three execution proofs in
[Trial.assemble](../ThreeBody/BlockPack.lean) remain open.

**[Version 5, 18 December 2026](https://github.com/stefan-ernst/three-body/blob/78f3812f7c8baae47295d4ce2257fb162b3f320a/research/R16-learn.md#9-binary-interface-and-the-scheduler).**
The total encoded output length through acceptance is polynomial.

**[Version 4, 18 December 2026](https://github.com/stefan-ernst/three-body/blob/6a4e04ca90939c301d8baa570c048ef4b5e7d12f/research/R16-learn.md).** [Uniform.search](../ThreeBody/BlockUniform.lean)
proves that the query-only program returns a passing certificate in a
polynomial number of attempts, uniformly over the family in §8. Its
answer has Euclidean error at most `2^(−p)`. The binary execution cost
of the attempts is still open.

**[Version 2, 18 December 2026](https://github.com/stefan-ernst/three-body/blob/ea71148fe699fd90ea43b2fd677f087423529453/research/R16-learn.md).** [Form.success](../ThreeBody/BlockSuccess.lean)
proves acceptance for one fixed set of integer budgets. The hypotheses
are (P), flow and Taylor estimates, bounds on the true variation,
single-cell analytic majorants, and explicit scalar inequalities.
Neither the constructor nor the hypotheses require a successful run
as an input.

`Setup.state_column` constructs a rational
TB-69 `Column` for each Taylor coefficient of each of the 21 state
coordinates on **every** mesh cell. `Data.tangent` controls the
differences of the same labels in the full ambient space. The programs
use only rational launch data, the direction of time and integer
budgets. The real flow, true mesh and approximants appear only in proofs.
`BlockVolume.source_inverse` gives an exact polynomial formula for the
inverse needed to form the two-time kernel.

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

[R16-cell](R16-cell.md) derives the flow and local Taylor bounds
and the true launch-variation estimate in Lean under the hypotheses
of `Cell.learner`. [R16-jet](R16-jet.md) derives the reference
residual bounds in `Form.Local` for the same data at distinct launches.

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

## 4. The actual candidate

[Setup.candidate](../ThreeBody/BlockAttempt.lean) takes a `Query`,
`Setup` and one further natural `k`. Write `R=2^k`. It sets

```
M=R,  r=R⁻⁴,  ε=1/(16R),  δ=B=1/(16R⁶).
```

`Scale` requires `|T|≤2^(n−depth)`, `k≥n`, `k≥p+4` and
`6k+5≤10u`. These give the strict budget, the launch allowance and
enough bits for the output. The answer is the actual checker sample
at `|T|` rounded down at `p+4` fractional bits. The reciprocal bracket
follows from `state_column` at word zero and the constant coefficient
of the exact local series. The [predecessor](../ThreeBody/BlockFlat.lean)
contracts out the auxiliary bit in each layer. It costs a factor two
in width and gives zero at the first cell.

For both the state and the tangent, [repair](../ThreeBody/BlockRepair.lean)
adds `(1−v)(old(1)−current(0))` away from zero. Thus the source factor
`V=multiplier·adj(U)` is continuous too: equal inputs to the same
polynomial give equal outputs. The [cofactor](../ThreeBody/BlockCofactor.lean)
uses row substitution and Laplace expansion in fixed dimension 21.
The constant is very large. [Assembly](../ThreeBody/BlockAssemble.lean)
forms `K=U(target)V(source)` by 21 outer products and computes the
signed directional derivative of the field at the repaired state for
each coordinate direction. Both matching tests are proved exactly.

[BlockWidth](../ThreeBody/BlockWidth.lean) bounds the sum of
`1+width` over every list of columns. For the state and tangent it
is at most `W=9(D+1)(2·cap+1)+10`, `cap=b²+ab+1`. Adjugation costs
at most `2·21!·(W+2)^21` per entry. The multiplier, paired kernel
and Jacobian have fixed polynomial bounds. [Size.verifier](../ThreeBody/BlockCheckWidth.lean)
then bounds all six verification sites without relying on sparsity
after cancellation. For charge bound `L` there are at most `L` keys,
and the actual masked tensor square has dimension at most `16(L+1)²`.
These are dimensions, not operation counts.

## 5. Finite quantitative theorem

In [BlockForm](../ThreeBody/BlockForm.lean), embed power triples
injectively into polynomials in target, source and 21 error coordinates.
`read_coeff` identifies each *collected* coefficient with the checker's
value. [BlockSubstitute](../ThreeBody/BlockSubstitute.lean) gives the
four residuals including source differentiation and diagonal substitution.
For each formal polynomial use the [TB-68 mass](../ThreeBody/ChartMass.lean)
`m` and the [first-jet norm](../ThreeBody/BlockJetNorm.lean)
`J(p)=m(p)+m(∂ᵥp)`. The product rule gives submultiplicativity.
If raw coefficient errors are bounded by `e` and exact truncated
endpoints disagree by at most `h`, the repaired error in `J` is at most

```
3(2(D+1)e+h)+(D+1)(D+2)e.
```

`E=Form.error F H` takes the maximum of the launch error and this
quantity for states and tangents. For states the seam error follows
from the local expansion. For tangents it is a true-series hypothesis.
`Near E B x y` bounds both jet norms by `B` and their difference
by `B E`. [Products](../ThreeBody/BlockNear.lean) take
`B₁,B₂` to `2B₁B₂`, sums add, and the permutation formula controls
adjugation. [BlockPropagate](../ThreeBody/BlockPropagate.lean) applies
this through all four tests with `B=H+E`.

Precisely, [Form.Local](../ThreeBody/BlockReference.lean) is about
the **true degree-D Taylor polynomials** `Z,U` and their polynomial
source factor `V` at a single cell. It needs `H≥3` bounding masses,
launch components and the state and tangent jet norms. The tangent
seam, signed ODE residual, `2^depth ∂ᵥV+VA` and `I−UV` each have
entrywise absolute coefficient sum (absolute value at the seam)
at most `H 2^(−D)`. It also needs the nonlinear remainder at `Z`
bounded by `H r²` for every rational `|r|≤1` in the error variables.
These local analytic estimates are hypotheses, not consequences of
(P) proved here. `factor_backward` derives the pair estimate from
the one-cell source residual; there is no pair oracle.

`Funding` gives the four scalar inequalities, involving only `c,k,E,H`.
Each estimate is multiplied by `4^n L` for the appropriate size bound
`L`; squaring covers [the checker loss](R16-check.md#contraction-and-sufficient-slack)
`8^n L²`. `Form.success` derives all the tests, so `BlockCheck.sound`
applies to the result. This includes either sign and zero.

## 6. Query-only schedule

[Search.run](../ThreeBody/BlockSchedule.lean) takes just `Query`. It
decodes an increasing natural counter into the eight fields of `Setup`
and `k` by balanced unpairing, returning the first accepted candidate.
`Search.scheduled` proves that if one successful budget tuple as in
§5 has all entries at most `W`, the search returns after at most
`(W+1)^16` attempts. `First` identifies every earlier rejection,
and supplies the checker's equality for the certificate actually returned.
The argument uses the partial function equation on promised inputs.
Every attempted parameter is bounded by the counter. The scaled box
clip before monomials and Taylor calculations is inactive on the good
branch; the check is mandatory even on branches where clipping occurs.

## 7. Operand heights on every attempt

**[Version 3, 18 December 2026](https://github.com/stefan-ernst/three-body/blob/5f9c1003274bc2f98cebb31303132b8f4ed9f124/research/R16-learn.md).** [Heights.trial](../ThreeBody/BlockReadBits.lean)
applies to **every** trial number. It uses just `InputBits q h`, a
bound on the reduced numerators and denominators of the masses,
positions, velocities and date. In [BlockBits](../ThreeBody/BlockBits.lean),
`Bits h x` means both absolute numerator and denominator are at most
`2^h`; `Bits.binary` gives at most `h+1` binary digits per magnitude.
`Grid d h x` bounds `|x|` by `2^h` and requires the denominator to
divide `d`. Addition on one grid needs no denominator enlargement.

* [InputBits.launch_bits](../ThreeBody/BlockInputBits.lean) bounds
  the radical using the floor of the scaled inverse squared distance.
  No separation lower bound or sign test is needed for the height.
* [Setup.solves](../ThreeBody/BlockSolveBits.lean) follows both
  descents of the actual program, including all 21 perturbations.
  Put `r=a+21(D+1+box)deg`. All rows are on the unit grid with
  denominator `2^r`; the extra bit includes the `u=0` perturbation.
  Each determinant is on denominator `2^(rb)` with magnitude at most
  `b! ≤ 2^(b²)`. Cramer bounds both solve and dual entries by
  `Bits (2(b²+rb))`. `Priced` also bounds arbitrary partial dot sums
  and the pivot expression, without iterating the pivot's height loss.
* [Setup.taylor_bits](../ThreeBody/BlockTaylorBits.lean) uses
  `A=2^(D+1+depth) ∏ᵢ den(mᵢ)`. Order `j` has denominator dividing
  `j! A^(7j+1)`: the orders in each convolution add, and the product
  of their factorials divides the factorial of their sum. This covers
  partial convolutions and partial endpoint sums with no assumption
  about convergence outside the good branch.
* [Setup.trace_grid](../ThreeBody/BlockTraceBits.lean) bounds cached
  endpoints, hit edges and the whole compiled bank on denominator
  `2^D`. Each height adds at most `b+3` magnitude bits because a
  stored split endpoint is a child output. [Heights.arrays](../ThreeBody/BlockArrayBits.lean)
  bounds time degrees and rational entries simultaneously through
  repair, cofactors and outer products. For base height `H=size c h`,
  states, Jacobian and kernel use `H`, `6H+2` and `58H` respectively.
* [Fold.partial_dot](../ThreeBody/BlockFoldBits.lean) takes a common
  denominator over the input of a fold. For depth `n`, width `w`,
  entry height `h`, the product of all denominators costs at most
  `k=h(2w+8nw²)` bits in the exponent bound. The suffix after `j`
  layers needs only the `(j+1)`st power of that denominator. The full
  contraction has height at most `(w+8+h)(n+1)+8+h+k(n+2)`.
  [Heights.verifier](../ThreeBody/BlockTestBits.lean) applies this
  to the masked, collected tensor squares in both joins and all four
  quantitative tests, including multiplication by the squared key
  count. [Heights.readout](../ThreeBody/BlockReadBits.lean) covers
  the two actual sample dates and the answer. A failed horizon may
  leave the sampling point outside the unit cell.

## 8. Polynomially many trials

The [finite theorem](../ThreeBody/BlockUniform.lean) `Uniform.scheduled`
needs just **one** finite horizon at one sufficiently large scale `t`.
The uniform version `Uniform.search` fixes two natural exponents `r,d`
for the whole family. Put `N=B+bits(T)+p+1`, where `B` bounds launch
heights and `bits(T)` counts the absolute numerator and denominator
digits plus a sign. Assume positive masses and distinct initial
positions. For each `t≥(N+4)^d`, require a horizon covering `|T|`
with these bounds:

* `t≥4`, `n,depth≤t`, `u=t⁴`, `g=t²`. The box exponent, (P) degree
  and log height and the two corresponding local polynomial budgets
  are at most `t^r`. The (P) precision is `s=4t⁴`, above `(n+1)²`.
* [Data.Analytic](../ThreeBody/BlockState.lean) is exactly (P) and the
  flow and cell hypotheses of §1, without the scalar slack inequalities.
  Require [Data.Variation](../ThreeBody/BlockDifference.lean) and
  `Form.Local` from §5. Bound `J,M`, the cell tail constant and the
  local jet majorant by `2^t`. These are bounds on mathematical
  witnesses; no estimate of any learned array is assumed.

Here is the proof of simultaneous slack. [Modest](../ThreeBody/BlockGrowth.lean)
means bounded between zero and `2^(Ct)` for a constant independent of
all the witnesses. Addition, maximum, multiplication and fixed powers
preserve this property. [Uniform.threshold](../ThreeBody/BlockThreshold.lean)
therefore gives **one** `T₀` above which each price, propagation factor,
repair factor and dictionary loss fits `S=2^(t²)`. It works for any
putative error in `[0,1]`. First use zero to bound the repair losses,
then substitute the true upper bound. [Uniform.small_error and funds](../ThreeBody/BlockFund.lean)
give `E≤S⁻³²` and pay all four tests at `k=4t²`. In particular
`radius²=S⁻³²` too; even three terms of size `S² S⁻³²` fit
`1/(16 S²⁴)`. Neither `Funding` nor `Slack` is left as a premise.

Take `t=T₀+(N+4)^d+N+4`. The successful tuple fits `t⁴+t^r`, hence
the counter stops within `(t⁴+t^r+1)^16` attempts. `Uniform.Result`
includes the rejection prefix, the actual accepted certificate, §7
bounds on every trial through that index and the ordinary existence,
uniqueness and accuracy conclusion of `BlockCheck.sound`. The counter
receives none of the constants or the polynomial.

## 9. Binary interface and the scheduler

[Binary.run](../ThreeBody/BlockWire.lean) takes and returns a list of
bits (partial outside the promise). `Wire.parse` proves that each
parser consumes exactly the encoded object and leaves the suffix
intact. The encodings also give Mathlib `Computability.Encoding`s.
Write the masses, position and velocity tables and signed date as
reduced rationals, followed by the unary precision. Each rational
has a sign bit and two binary magnitudes, least significant bit first,
each with a unary length. The output encodes a full `Candidate` with
all its columns, including every dense transition matrix. Widths,
degrees, depths and list lengths are unary. A decoder does not need to
call the search or know a budget.

[Binary.encoded](../ThreeBody/BlockWireSize.lean) gives the polynomial
attempt bound for these encodings and explicit length formulas even
for rejected candidates. [Binary.written](../ThreeBody/BlockOutput.lean)
bounds the **sum** of the lengths of all candidate encodings through
the first acceptance by a polynomial in `N`.

The [scheduler](../ThreeBody/BlockMachine.lean) uses Mathlib `FinTM2`
with finitely many stacks, labels and states and **every** stack
alphabet `Bool`. The trial index occupies its own stack in unary.
On rejection the trial body must return to the reserved restart
label with its input and counter intact and all work stacks cleared.
The restart instruction pushes one bit and jumps to the entry label.
On success the body halts with the encoded candidate on the output
stack. `Engine.execute` costs `m+j(1+m)` TM2 steps when the first `j`
rejections and one success each take at most `m`. `Engine.compose`
combines this with §8 **conditional on** a polynomial-time TM2
implementation of one trial.

## 10. Running the trial on six bit stacks

[Code.Runs](../ThreeBody/BlockCode.lean) measures `TM2.step` directly
by `EvalsToInTime`, for any linking of a subroutine into a larger
program that supplies its instructions and return address. There are
six stacks with alphabet `Bool`. The local state is `Option Bool`.
Sequencing takes a disjoint sum of finite label types; the pop
instruction branches on empty, false or true and resets the local
state before entering the chosen code. A loop jumps back to that
instruction. Each test, including the final one, is charged.

* [Scan.query](../ThreeBody/BlockScan.lean) traverses the exact
  query prefix in linear time. It processes each sign bit, counts
  each magnitude's length, and consumes that many bits before moving
  on. [Scan.list](../ThreeBody/BlockList.lean) handles runtime lengths.
  [Acts](../ThreeBody/BlockMove.lean) allows arbitrary suffixes on
  **all six** stacks. Saving a prefix pushes its bits in reverse and
  a matching tally. Restoration costs `3L+2` for `L` bits.
* [Fast](../ThreeBody/BlockFast.lean) requires a single finite program
  and one polynomial in input length bounding both time and output
  length. [Fast.iterate](../ThreeBody/BlockLoop.lean) takes a unary
  count `n`, a state transition and a polynomial bound on **every**
  intermediate state's length. After initialization, `n` rounds of
  cost at most `m` take at most `1+(6n+5)+n(1+m)+2` steps.
* [Budget.decode](../ThreeBody/BlockDecode.lean) implements the eight
  `Nat.unpair` calls of `Search.decode` without a square-root primitive.
  Walk through pairs in increasing `Nat.pair` order. Below the diagonal
  `x<y`, increment `x` until the next point would be diagonal, then
  go to `(y,0)`. For `y<x` increment `y`; from `(x,x)` go to `(0,x+1)`.
  `Budget.increment` proves that each step increases the index by one.
  At step `i` each coordinate is at most `i`. This is polynomial in
  the **unary** counter length; the argument does not apply to the
  binary numerators and denominators.
* [Budget.emit](../ThreeBody/BlockDyadic.lean) writes `r,δ,M,ε,B` as
  reduced rationals. Prepending `k` low zero bits to the nonzero
  magnitude `m` gives `m·2^k`. This covers the positive powers and
  denominators needed here, including the factors of `16`.
  [Trial.size](../ThreeBody/BlockTrial.lean) bounds candidate length
  polynomially in the actual decoded input length on **all** trials,
  using the reverse bound from input length to rational heights.

[Trial.assemble](../ThreeBody/BlockPack.lean) puts these pieces together
conditionally. It writes the exact `candidate` format by producing the
right part under a saved copy of the input, then replacing that copy
by the left part. This avoids scanning an unknown-width output. The
readout may recompute the columns; success recomputes the certificate
for output. These are fixed multiplicities. The [linker](../ThreeBody/BlockLink.lean)
gathers the counter, dispatches on the returned bit, restores the
original counter and query on rejection, and consumes the tag before
halting on success. With `L` query bits plus counter marks and a
prefix-program time bound `p`, `Trial.compile` charges
`p(L+1)+4L+7` steps, including the return instruction.

## 11. Binary arithmetic and the scalar tests

The [recursion rule](../ThreeBody/BlockRecur.lean) compiles a
size-decreasing call followed by a return operation. Write two copies
of the unary depth. Descend with the current word on top, replacing
`x` by `lower(x),x` at each step. Apply the base map once. On ascent
replace `f(lower(x)),x` by `f(x)`. Arbitrary stack suffixes in `Acts`
allow each call to leave older frames untouched. If the initial
length is `L`, no argument exceeds `L`, and all results have length
at most `q(L)`, the return program runs on at most `q(L)+L` bits.
Thus a polynomial bound `m` for all three operations suffices. For
depth `n`, after setup the two loops and base cost at most
`12n+16+2n(1+m)+m`. No call stack is built into the machine model.

* [Digit operations](../ThreeBody/BlockDigit.lean) split and rebuild
  the actual length-prefixed `Nat.bits` words. Zero has no digits.
  [Carry and borrow](../ThreeBody/BlockCarry.lean) include both
  truncated differences of the high parts, since a zero forward
  difference alone cannot distinguish equality from a strict deficit.
  Multiplication recurses on bits of one factor and doubles the
  partial product before adding the low-bit contribution.
* [Division](../ThreeBody/BlockDivide.lean) takes a quotient and
  remainder for the high part. For positive divisor `b`, doubling
  the remainder and appending the next bit gives a value below `2b`;
  one subtraction suffices. At `b=0` it returns `(0,a)` as in Lean.
  For GCD, two guarded Euclidean steps take the first operand `a` to
  at most `⌊a/2⌋`: if `r=b mod a` is nonzero, `a mod r` is both
  below `r` and at most `a−r`. Thus `a.size` double steps suffice.
* [Signed floor division](../ThreeBody/BlockSigned.lean) uses
  `⌊−(m+1)/d⌋=−(⌊m/d⌋+1)` for positive `d`. The
  [rational operations](../ThreeBody/BlockReduce.lean) normalize
  via GCD and exact division and return reduced `Wire.rat` words,
  including the zero cases. [Integer square root](../ThreeBody/BlockRoot.lean)
  carries the roots of `a` and `⌊a/2⌋` together. For
  `k=⌊√⌊a/4⌋⌋`, compare `a` to `(2k+1)²` to choose between `2k`
  and `2k+1`. The resulting programs implement `radical` and `chop`
  exactly. Rational powers use **unary** exponents and charge the
  intermediate height `h·i` at every iteration `i`.

[Fixed tables](../ThreeBody/BlockFixed.lean) support the three bodies,
21 lifted coordinates and 18 physical outputs. The
[launch program](../ThreeBody/BlockQuery.lean) computes all squared
distances and rounded coordinates. [Trial.stencil](../ThreeBody/BlockStencil.lean)
writes the center and all 21 shifted starts used in `Setup.batch`;
`Trial.clip` handles the scaled box on failed trials too.

For readout, the [snapshot](../ThreeBody/BlockSnapshot.lean) contains
the query, depth parameters and two exact 21-vectors from
`Candidate.sample` at `0` and `|T|`. Its `read` program writes the 18
components rounded to `p+4` bits. [Report.gates](../ThreeBody/BlockGates.lean)
executes the budget, launch and rounding tests and combines them with
the network test bit. `Report.agrees` proves equality with the success
bit of `BlockCheck.check` for **every** query and candidate. These
intermediate sample vectors and the network bit must be computed by
the machine. They are not additional inputs. `Trial.snap_size` and
`Trial.facts_size` bound their encoded lengths before acceptance.

## 12. Exact sampling from compact arrays

[Dense.readSamples](../ThreeBody/BlockUnpack.lean) takes the original
query, two unary header fields `n,d` and the original `arrays n` word.
It returns the snapshot of §11 for every query and candidate. The
polynomial bounds both execution steps and output length in the length
of that prefix. In particular there is no trajectory, external address
list or array-shape input.

**Parsing.** A row has no length field of its own. The depth `n`
applies to all columns; the width at the start of each column applies
to both boundaries and every step matrix. [Pass](../ThreeBody/BlockPass.lean)
proves one program works on an indexed family of prefixes. The index
is absent at run time. [Pass.gather](../ThreeBody/BlockGather.lean)
reads a counted sequence using a shared parameter, keeping the expanded
records in reverse order before the unread suffix, then restoring their
order. If `q(L)` bounds each expanded record at input length `L`, the
accumulator fits in `1+L(1+q(L))` bits, so each pass over it costs
polynomial time. [Reads.table](../ThreeBody/BlockExpand.lean) supplies
the count by a proved program on the parameter. Nesting these operations
expands the three arrays into length-prefixed lists, with the fixed
coordinate order preserved.

**Contraction.** [List access](../ThreeBody/BlockSpine.lean),
[mapping and folds](../ThreeBody/BlockTraverse.lean) and
[enumeration](../ThreeBody/BlockIndex.lean) charge scans and copies.
For a list of matrices and a right boundary with combined length `L`,
[Dense.fold_fits](../ThreeBody/BlockContract.lean) bounds the result
by `L` entries on one grid with denominator at most `2^L` and
magnitudes at most `2^(2L)`. The same statement applies to every suffix.
Indeed, for a [matrix](../ThreeBody/BlockVector.lean) of length `a`,
the product of all entry denominators is at most `2^a`. Each dot
product uses this denominator times the suffix denominator **once**.
The magnitude exponent increases by at most `a` for multiplication
and `a` for summation. Thus each reduced entry fits in `12L+7` bits,
and the entire vector in `L+1+L(12L+7)`. This proves the accumulator
bound for the two-pass recursion independent of depth. `Dense.fold_eq`
identifies the resulting list with `Net.fold` in any specified finite
index order. `Dense.contract` covers an already materialized sequence
of digit-summed matrices. Building those matrices is a separate cost.

**Evaluation.** [Dense.eval_eq](../ThreeBody/BlockSelect.lean) selects
one matrix per layer, using bit `i` of the binary cell address with
zero extension, step `n−1−i` and a transpose. The two boundary roles
are exchanged. This works at depth or width zero. [Dense.sample_eq](../ThreeBody/BlockSampling.lean)
proves the sum of the resulting values times the local powers agrees
with `Candidate.sample`. In particular the local argument remains
`s−min(⌊s⌋₊,2^n−1)` even on a rejected short horizon. No loop counts
up to the value of the binary address. [Trial.samples and
Trial.roundedReadout](../ThreeBody/BlockReadout.lean) then use the
candidate size bound to charge both evaluations and the final rounding
in the original trial input length.

## 13. Verifying the six network tests

The [sparse program](../ThreeBody/BlockSparse.lean) stores a list of
pairs of a 23-coordinate exponent and a [train](../ThreeBody/BlockTensor.lean).
Each train stores both boundary vectors and one table of eight matrices
per layer. `Represents` relates this word to a `Net n` by an equivalence
from a finite initial segment to its index type. Its proof and the
equivalence are never on tape. `Models` relates the list term by term
to the actual `Poly n`, including order and repetitions. The
[column conversion](../ThreeBody/BlockConvert.lean) transposes and
reverses and uses the precise digit maps of `line` and `pair`.

For a power `e`, keep **all** matching terms. Let `X` be the list
of their networks, each multiplied by the mask. The program computes

```
sum_{a in X} sum_{b in X} contract(a times b).
```

Here the sums are over list occurrences. By `Net.contract_eq` and
`Net.read_times` this is the sum over words of the square of the
masked, collected coefficient. The [Gram identity](../ThreeBody/BlockGram.lean)
includes the cross terms even if the result is zero. Only the
[key count](../ThreeBody/BlockPowers.lean) uses duplicate removal.
`Models.test_eq` proves agreement with `Poly.test`, with the same
nonnegativity test and squared key-count multiplier. The program never
enumerates words: [inner products](../ThreeBody/BlockInner.lean) use
explicit Cartesian product indices and sum eight digit matrices per
layer, then apply §12. [List products](../ThreeBody/BlockCombinators.lean)
and [filters](../ThreeBody/BlockFilter.lean) pay for all intermediate
lists. The number of nested products in the residuals is fixed.

[Sites.passes](../ThreeBody/BlockNetworks.lean) executes both join
tests, the defect, kernel bound, backward and diagonal tests on the
parsed fields of **every** query and candidate. [Scope](../ThreeBody/BlockScope.lean)
lets these calculations share one input without granting access to
the mathematical family index. `Trial.checked_program` includes parsing,
sampling and scalar tests on the generated candidates. Nothing about
the acceptance outcome is assumed.

## 14. The launch-only machine

Read [Binary.launch_only](../ThreeBody/BlockComplete.lean) with
[Uniform.Promised and Uniform.Result](../ThreeBody/BlockUniform.lean).
The order is `∃ machine, ∀ r d, ∃ Q, ∀ B query`. Under §8 the machine
halts within `Q(B+bits(T)+p+1)` TM2 steps with exactly the encoded
first passing candidate. Its answer is within `2⁻ᵖ` in Euclidean norm
of the physical state on the unique ordinary arc to the signed date.
Only the query of §9 is on the input stack. The machine is a partial
algorithm outside the promise.

For a single date, [Binary.finite_horizon](../ThreeBody/BlockComplete.lean)
requires [just one scale](../ThreeBody/BlockOneScale.lean). For each
`r,d` there are a threshold `T₀` and polynomial `Q`. Write
`N=B+bits(T)+p+1`. Assume `InputBits q N`, positive masses and
distinct positions, and `Uniform.Horizon q r t` only at
`t=T₀+(N+4)^d+(N+4)`. This yields the same result within `Q(N)`
steps. In particular the other trials need no approximation property.

**One column.** Fix an output coordinate and a coefficient number.
The coordinate is one of 21 fixed program choices. The coefficient
number is generated on tape. [Has.row](../ThreeBody/BlockFeatureRun.lean)
recovers the 21 exponents by positional division and remainder, clips
the start and computes the scaled monomials. At a leaf,
[Has.jets](../ThreeBody/BlockLeafRun.lean) appends one coefficient at
a time using [antidiagonal sums](../ThreeBody/BlockJetRun.lean).
[Jet.small](../ThreeBody/BlockJetSize.lean) charges each prefix using
the common factorial denominator of §7. The leaf returns the rounded
endpoint and a one-slot entrance carrying the requested coefficient.
This includes the constant prefix at order zero.

**Adaptive calls.** A [dictionary](../ThreeBody/BlockCacheRun.lean)
stores the dual matrix, saved right endpoints, immutable split numbers
and next unused number. Each height starts with its own dummy table.
[Has.solve and Has.getChoice](../ThreeBody/BlockPivotRun.lean) compute
the exact weights and first violating index. A hit returns the rounded
blend and the stamped edges with the original book. A miss saves the
parent frame, processes the left child, and [starts the right child](../ThreeBody/BlockResume.lean)
from the rounded left endpoint and the returned lower book. Only then
does it replace the parent's row, saving the new split number and right
endpoint. Neither primal rows nor functions of future words are on tape.

[Graph.fork](../ThreeBody/BlockBankRun.lean) adds the two lower banks
and appends one layer containing the two entrances at the split slot.
The disjoint-write proof in §2 explains why addition works. The machine
stores only `n` layers restricted to `cap` slots, reverses their order
and appends the all-ones terminal vector. `Graph.finish` identifies the
result with the dense expansion of the very same `Setup.column`.

**Cost.** [Flow.execute](../ThreeBody/BlockBranch.lean) implements
call, turn and return with bit tags. If each of the three local
programs costs at most `m`, a tree with `C` calls costs at most
`4+C(3m+20)+2` steps. The local programs preserve arbitrary waiting
suffixes. [Fit](../ThreeBody/BlockReservoir.lean) propagates bounds
on the dual, endpoints and stamps; [Seed.frameSize](../ThreeBody/BlockTreeTime.lean)
charges the largest local input, including two returned graphs and
the parent. [Routines.walk](../ThreeBody/BlockTraversal.lean) proves
the resulting execution by induction on height. Section 2 bounds `C`
on every attempt. No complexity argument assumes a hit or an accurate
trajectory.

**Assembly.** [Trial.traces](../ThreeBody/BlockComplete.lean) reruns
the same control path for the individual coefficients and coordinates
at each of the 22 starts. This costs only polynomial repetition.
[Trial.from_traces](../ThreeBody/BlockProduce.lean) forms the differences,
repairs joins and constructs the Jacobian, cofactor inverse and kernel.
[Span.sums](../ThreeBody/BlockSpan.lean) controls the intermediate
block sums. [Serialization](../ThreeBody/BlockSerialize.lean) removes
redundant headers to match the compact wire. With §13 this proves
`Trial.implementation` for **all** queries and trial indices.
`Engine.compose` now charges the full rejection prefix, restarts,
verification and accepted output. Establishing (P) and the analytic
hypotheses for a particular family of motions is a separate question.
