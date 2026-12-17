# Direct prediction: working set

**Goal (TB-1).** For every positive mass triple, distinct initial
positions and arbitrary velocities in three dimensions, recover the
exact state at any signed physical time in the maximal ordinary interval
containing launch. Seek a representation that can be evaluated efficiently
without reconstructing the intervening orbit. Treat positions at binary
contact and triple collision separately.

## Current question: can we construct one scalar launch function?

Start with the [public problem register](RESEARCH.md). The leading
target is [R1](research/R1.md): a differentiable expression for one
Cartesian component at one date. Its launch derivatives would reveal
the other two gravitational sources. [R2](research/R2.md) gives a
fixed-date identity and boundary condition for checking a candidate.
Integrating the characteristic would reproduce the orbit. The missing
step (TB-56) is to solve that identity directly and bound evaluation cost.
For a distance-only approach see [R3](research/R3.md).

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

**Next question.** [R6](research/R6.md) fixes the rational launch, sign,
order and precision schedule. For nonzero spin and at most linear
distance growth, access to this one sequence would give fixed-accuracy
positions at integer dates. Can an identity derived from the launch
give that access? Keep this fixed-input question distinct from a
uniform construction of the R1–R2 launch derivatives.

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
