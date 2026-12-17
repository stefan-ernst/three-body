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

**TB-56 finding.** [R4](research/R4.md) rules out simultaneous
P-recursiveness of the pinned series for almost every spatial launch
on paper. The [Lean pole lemma](ThreeBody/ClockPole.lean) checks one
step. Look for an exact identity for a weighted coefficient block that
does not generate the prefix, or a different nonlinear representation.
Even a fast block calculation needs a physical-time cost argument.

An exact general representation already exists. In the pinned
[SpatialFormula](foundation/three-body-lean/ThreeBody/SpatialFormula.lean),
launch data determine a convergent series, a unique clock inverse and
the ordinary state. [TB-38](PRIOR_WORK.md#tb-38--what-is-general-about-the-state-query)
also gives an exact limit directly in physical time. Neither theorem
establishes efficient general evaluation.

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
