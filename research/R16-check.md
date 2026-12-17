# R16-check · What does acceptance prove?

[Register](../RESEARCH.md) · [R16 §§1–2,5](R16.md) · [R16d](R16d.md) ·
[Prior work](../PRIOR_WORK.md#tb-69--from-a-compressed-residual-to-an-ordinary-arc)

**[Version 1, 18 December 2026](https://github.com/stefan-ernst/three-body/blob/68e598136361700a991ea561e3a570692e442a82/research/R16-check.md) (TB-69).** Does a finite check of
compressed polynomial arrays suffice for a correct Newtonian endpoint,
without assuming that a solution reaches the requested date?

**Yes, in Lean.** Import `ThreeBody.BlockStart`. In namespace
`ThreeBody.BlockCheck`, [sound](../ThreeBody/BlockCheck.lean) has type
(coercions to reals suppressed):

```
∀ (q : Query) (c : Candidate) {answer : Answer},
  check q c = some answer →
  ∃ x v, Spatial.Clip.Arc q.input x v q.T ∧
    (∀ y u, Spatial.Clip.Arc q.input y u q.T →
      ∀ s ∈ Set.uIcc 0 q.T, x s = y s ∧ v s = u s) ∧
    √(∑ i, (BlockArc.physical (x q.T) (v q.T) i - answer i)^2) ≤ 1/2^q.p
```

`Arc` uses [the ordinary equations](../ThreeBody.lean) with positive
masses, `G=1`, distinct positions and ordinary derivatives even at the
endpoints. Uniqueness is on the closed segment, not outside it. The
algorithm checks the launch conditions itself. No solution, separation
margin, approximation property, torus, or regularity proof accompanies
the candidate. `none` gives no information about existence.

## Finite interface for the constructor

* `Query` contains three rational masses, two arrays of nine rational
  positions and velocities, a signed rational date `T` and a natural
  precision `p`. Centering is unnecessary. `Answer` is indexed by
  `Physical = (Body × Body) ⊕ (Body × Body)` with positions first,
  then **physical** velocities. `Coord = Physical ⊕ Body` appends
  the positive reciprocal lengths of edges `01,12,02`, in that order.
* A `Candidate` specifies natural `n,d`, [arrays](../ThreeBody/BlockColumns.lean),
  rational `r,δ,M,ε,B` and a proposed rational answer. Here `B` bounds
  the local defect, **not** mesh depth. There are `N=2^n` cells, rate
  `a=2^d`, length `1/a` and horizon `H=N/a`. Reject `|T|>H`.
* Each scalar `Column n` has a natural width, rational row and column,
  and `n` square rational cores indexed by a pair of bits. The first
  layer consumes the most significant bits, target first and source
  second. Dyadics are a special case. A state or linearization `Line`
  is a list of `(source exponent, column)`; it feeds zero target digits.
  A kernel `Pair` lists `(target exponent, source exponent, column)`.
  Repeated powers add. Empty lists represent zero. All dimensions are
  enforced by finite types, with one common address depth; no parser
  or unchecked array indexing is used.
* Supply **already repaired** state `Y` and kernel `K`, for example
  using the linear corrections of R16 §2. Supply a matrix `A` in the
  same one-address format as `Y`; the natural choice is `σ Df(Y)`
  where `σ=−1` for negative dates and `+1` otherwise. The checker
  does not assume this equality. No target continuity is required.
  All entries, signs, budgets and rounding are untrusted.

## What is checked

In elapsed time `s` the cell is `j=min(⌊as⌋,N−1)` with fraction
`v=as−j`. Use `i,u` for the target. The end `s=H` belongs to the last
cell at fraction one. At an internal join the right cell supplies the
derivative. [BlockMesh](../ThreeBody/BlockMesh.lean) proves gluing
and the chain rule, including for a kernel row ending inside a cell.

1. At zero test every physical discrepancy against `δ`. For each
   squared launch gap `q>0` and trial reciprocal `w`, check
   `w+δ≥0` and `max(0,w−δ)² q ≤ 1 ≤ (w+δ)² q`. This bounds the
   error from the **positive** reciprocal by `δ`.
2. Check `Yⱼ(1)=Yⱼ₊₁(0)` and `Kᵢⱼ(u,1)=Kᵢ,ⱼ₊₁(u,0)` whenever
   `j+1≤i<N` by zero coefficient tests. Require the following bounds
   on every cell pair `j≤i`, including the full same-cell square:

   ```
   σ f(Y+rX) − a ∂ᵥY − A(rX)      per component ≤ B in absolute value
   K                                per entry ≤ M/21
   a ∂ᵥK + K A                     per entry ≤ ε/21
   Id − Kᵢᵢ(v,v)                    per entry ≤ (1/2)/21
   ```

   Here `0≤u,v≤1`, `‖X‖∞≤1`. The first polynomial includes all
   orders in the error. Its terms of degree at least two carry at
   least `r²`, giving a direct remainder bound instead of a separate
   Hessian estimate. The signed field and its polynomial expansion
   agree by `val_rhs`. The diagonal test identifies both the addresses
   and the two indeterminates before collecting like terms.
3. Require nonnegative `M,δ,ε,B`, `0<r≤1/(10·2^p)` and

   ```
   2 (M δ + H (ε r + M B)) < r.
   ```

   Evaluate just the launch and requested state columns at their
   rational fractions. Each proposed output component must differ
   from the requested entry by at most `1/(10·2^p)`. The two budgets
   together cover the Euclidean error since `√18/5 < 1`.

### Contraction and sufficient slack

[BlockTrain](../ThreeBody/BlockTrain.lean) transposes the cores and
exchanges boundaries to scan least significant bits first. Each digit
contains **three** bits `(target,source,previous)`. `read_le` checks
source ≤ target by a borrow bit. `read_next` checks previous + 1 =
source by a carry bit with overflow rejected. Only joins use the
previous address; other tests still pay for its multiplicity.

For each [local polynomial](../ThreeBody/BlockPolynomial.lean) let
`L` be the number of distinct exponent tuples in its expanded list,
including keys that cancel. For each key, add the corresponding
columns, multiply by the relevant mask and contract the square by
summing the doubled core over the eight digits at each layer. Check
`L² · energy ≤ b²` for the desired entry bound `b≥0`. The executable
`contract` and `atWord` tabulate suffix vectors. The sum over `8^n`
words occurs in the **proof** of `energy_eq`, not the checker. Each
monomial has absolute value at most one, so the test controls every
valid argument. Zero keys cause no division by zero.

For TB-70, [accepts](../ThreeBody/BlockSlack.lean) reduces success to
the scalar budget, launch and rounding tests plus `Slack`: exact
coefficient agreement at joins and, for every relevant coefficient
`c` on each valid word,

```
8^n · L² · c² ≤ b².
```

This is a sufficient entrywise condition before contraction. Compared
with R16 §2 the extra address costs `n/2` more bits in the root bound.
The factor `L` is polynomial in local degree for the fixed field and
dimension. The constructor must account for both losses and coefficient
growth of its chosen `A`.

## Why a solution exists

[BlockResidual](../ThreeBody/BlockResidual.lean) supplies all premises
of [BlockArc](../ThreeBody/BlockArc.lean) from the finite tests. On
each existing ordinary prefix differentiate the three exact reciprocal
lengths using `Solves.distance_deriv`. The true graph then solves
the signed polynomial system. Apply [BitBlocks.verify](../ThreeBody/BitBlocks.lean)
with `e=z−Y`, `X=e/r` before first exit. This bounds the graph by a
common constant from the compact trial and `r`.

For continuation choose a loose band for the gaps divided by `1+5s`.
The graph bound controls positions from above and inverse gaps from
above, so every ordinary prefix ends **strictly** inside that band.
The globally bounded [auxiliary flow](../ThreeBody/ClippedExistence.lean)
agrees with Newton on prefixes in the band. Closedness of the band
and strict improvement extend membership through the final endpoint.
For a negative query reverse the initial velocity for this existence
argument and reverse the resulting arc back. [Arc.unique](../ThreeBody/ClippedState.lean)
then gives uniqueness, including at zero.

**Nonvacuity.** [local_acceptance](../ThreeBody/BlockStart.lean)
proves that for every valid rational launch and precision there exist
`d` and one candidate accepted at **every** rational `|T|≤2⁻ᵈ`.
Use one cell, the constant launch with rational reciprocal brackets,
`A=0`, `K=Id`, `M=21` and `δ=r/100`. The finite defect bound for
both signs is independent of `d`. Shorten the horizon until the
strict budget holds. This uses the same checker as the general theorem.

Run `lake build` and `lake env lean Play.lean` to inspect the exported
types and axioms. TB-70 retains the long-horizon construction and
bit-time obligations. No efficiency conclusion follows from acceptance
alone.
