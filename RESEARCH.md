# Open problems in direct three-body prediction

**Can one compute a distant state without computing the states on the way?**
The most concrete new target here is **one Cartesian coordinate as a
function of the launch**. The calculation in [R1](research/R1.md) gives
an explicit way to recover all 18 coordinates from its derivatives at
one point. [R7](research/R7.md) gives a conditioned series. Even a
simple rotation can make the derivative list too large to write.
[R10](research/R10.md) isolates the combinations we actually need.
[R11](research/R11.md) asks when a short window certifies a distant date.
[R12](research/R12.md) asks which unstable directions remain after
using exact identities at launch. [R13](research/R13.md) asks how
to certify one Fourier branch when a hyperbolic pair survives.
[R14](research/R14.md) asks whether polynomial growth of the remaining
variations guarantees a short quadratic error bound.
[R14a](research/R14a.md) checks different returns separately.
[R14b](research/R14b.md) removes the overall rotation before counting
how many frequencies the return table must handle.
[R14c](research/R14c.md) sums the rotation from compressed time
blocks without assuming a minimum gap between frequencies.
[R14d](research/R14d.md) fits short extensions of the prediction
and certifies a rotating pair of variations.

| ID | Question for contributors | What we have |
| --- | --- | --- |
| [R1](research/R1.md) | Can a scalar formula supply the derivatives that reveal the other bodies? | Order seven suffices on paper. Explicit fixed-point jets fail the general cost target; see R10. |
| [R2](research/R2.md) | How can we construct and certify a fixed-date map without following its characteristics? | An endpoint identity checked in Lean for tangent fields, and a paper uniqueness test with a boundary condition at large scale. |
| [R3](research/R3.md) | If the scalar is a distance, how can we restore the missing rotation? | A finite derivative reduction to triangle shape and a local ambiguity that survives canonical checks. |
| [R4](research/R4.md) | Can we sum a block of the nonlinear series without listing the prefix? | [Resolved on paper](paper/coefficient-blocks.pdf) for a supplied dyadic disk argument. Lean checks the Newton tail and affine coefficient law. |
| [R5](research/R5.md) | Can we obtain signed prefix moments without visiting every scale? | [Paper reduction](paper/prefix-state.pdf): one unweighted sum suffices at deep levels. Even that query is PSPACE-hard for varying rational launches. |
| [R6](research/R6.md) | For one fixed rational launch, can we compute ten entries of each sum? | All 26 to arbitrary precision for the five expanding classes and conditionally on R9, R12 or R14 tori. General recurrence remains open. |
| [R7](research/R7.md) | Can a coefficient certificate at one date avoid paying for fast binary rotation? | [Conditioned general jet](paper/capped-date.pdf) and [escaping binary extension](paper/turn-index.pdf) on paper. The coefficients still encode a history. |
| [R8](research/R8.md) | How many bits does the smallest separation at a rational date cost? | [§§10–11](paper/turn-index.pdf) give power bounds in escape. A superpolynomial bit cost on one ordinary future would obstruct explicit velocity output. |
| [R9](research/R9.md) | Can we find the frequencies through a specified launch without sampling its orbit? | [§§1–8](paper/pinned-torus.pdf) give a conditional Fourier solve and independent finite-date check. No rational five-frequency witness yet. |
| [R10](research/R10.md) | Can the scalar decoder cancel large derivatives before expansion? | [§§9–10](paper/pinned-torus.pdf) give a fixed rational obstruction. [Pre-contraction](paper/cluster-window.pdf) works on every ordinary germ; efficient evaluation is conditional. |
| [R11](research/R11.md) | What certifies extrapolation beyond a short window? | [Bounded clusters](paper/cluster-window.pdf) suffice with a promise. [§§6–8](paper/launch-rows.pdf) show why a common compact bound and rounded data cannot replace it. |
| [R12](research/R12.md) | Can we control the directions left over by exact launch relations? | [Poisson rank](paper/launch-rows.pdf) suffices on qualifying tori. [§§10–11](paper/restart-tube.pdf) also recover missing neutral columns. |
| [R13](research/R13.md) | Can a finite proof select the correct Fourier branch? | [§§2–9](paper/restart-tube.pdf) give eventual recovery with a surviving hyperbolic pair and an obstruction to polynomial-size restartable tubes. |
| [R14](research/R14.md) | Does polynomial growth imply a short quadratic error bound? | [§§2–8](paper/date-metric.pdf) give two searches, an exact coefficient budget criterion and sufficient conditions on the residual bundle. |
| [R14a](research/R14a.md) | Can local return maps certify a date without a common metric? | [§§2–6](paper/return-boxes.pdf) give a conditional two-frequency state theorem. §§7–9 rule out short metrics for an abstract analytic equation. |
| [R14b](research/R14b.md) | With three distance frequencies in space, can we certify the last pair of variations from forward polynomial growth? | [§§2–7](paper/shape-drift.pdf) separate rotation and handle maximal ranks. §§8–11 obstruct a common strip in general and give a sufficient one-direction test for both signs. |
| [R14c](research/R14c.md) | Can a distance torus suffice without frequency separation? | [§§2–7](paper/slice-blocks.pdf) prove the state bound on paper at maximal distance rank and with a real invariant line and polynomial growth on the spatial normal pair. The general pair remains open. |
| [R14d](research/R14d.md) | How can we certify a rotating normal pair without a fixed direction? | [§§3–6](paper/interval-reset.pdf) give eventual recovery from polynomial real growth. §§7–10 give finite certification for a preserved analytic metric, even when complex transport grows too fast. |
| [R15](research/R15.md) | Can one rational launch compute a PSPACE-hard language with only the date as input? | [Two obstructions](ThreeBody/FixedTape.lean): the exact AW1 energy rules out rational velocities, and a signed shift cannot faithfully simulate the padded run on its closure. |
| [R16](research/R16.md) | Does polynomial growth of constrained Newtonian variations suffice to learn time blocks for one fixed rational launch? | Open. [R16g v1](https://github.com/stefan-ernst/three-body/blob/bd0114eedcba004558ad9b95956ec5e434c7045a/research/R16g.md) gives a real derivative criterion necessary under fast filling. [R16h v1](https://github.com/stefan-ernst/three-body/blob/6c83b6a0acc6855c2cea24e3dae86fe4ccd4a6d1/research/R16h.md) needs only state tests at [R16f](research/R16f.md)'s rank equality without filling, and recovers Cartesian products at nonzero-spin maximal distance ranks. Lean: [volume](ThreeBody/ReturnVolume.lean), [rotation](ThreeBody/ReturnSpin.lean). |
| [R16-P](research/R16-P.md) | Do fixed-width phase retractions and shrinking flow tubes give one polynomial on all eligible start balls? | [Proved in Lean](https://github.com/stefan-ernst/three-body/blob/80a88d2d9199781687fb45886b4fd071b677bf3c/ThreeBody/ChartPromise.lean) with a quadratic degree and log-height budget. Covers both mesh and recentered tracking. The physical tube hypotheses remain to be proved. |
| [R16-cell](research/R16-cell.md) | Can the same tubes and bounded real cells supply the local Taylor data and the true off-graph launch variations? | [Proved in Lean](https://github.com/stefan-ernst/three-body/blob/e0c134377e790cb95ae56145c82e3a9d3471827f/ThreeBody/CellVariation.lean) with local degree at most `5j+1` and coefficient one-norm at most one. |
| [R16-jet](research/R16-jet.md) | Do the truncated state and true launch derivatives control the source inverse and all reference residuals in coefficient norm? | [Proved in Lean](https://github.com/stefan-ernst/three-body/blob/39a143559e4d3b46484502216000b3d4ad771848/ThreeBody/JetUniform.lean) under the cell and tube hypotheses. `Form.Local` holds with one bound `2^(a(n+1))` for both signs and all orders. |
| [R16-check](research/R16-check.md) | Does acceptance alone certify an ordinary Newtonian state? | [Proved in Lean](https://github.com/stefan-ernst/three-body/blob/68e598136361700a991ea561e3a570692e442a82/ThreeBody/BlockCheck.lean) for the undamped lift, both signs and zero. Includes existence, uniqueness and Euclidean error. [Constructor bounds and local acceptance](research/R16-check.md#contraction-and-sufficient-slack) leave long-time construction and bit cost open. |
| [R16-kam](research/R16-kam.md) | Can the checked cylinder theorem supply the spatial five-tori for R16d? | [Proved in Lean](https://github.com/stefan-ernst/three-body/blob/108193a3634a5c1b22dbb42c3e10bf343f10eaf4/kam/SpatialKAM/SpatialTorsion.lean): `Hierarchy.five_tori` for every positive mass cap. [TB-73](https://github.com/stefan-ernst/three-body/blob/79396473da21b8311b3fd5a167657a8d1005259a/research/R16-integration.md#version-8-closing-the-proof) and [TB-79 version 9](https://github.com/stefan-ernst/three-body/blob/f1d33d259bcd14465f641adb8bdf53da771177b6/research/R16-kam.md) derive the inclination coefficients and nonsingular torsion for the same canonical change. |
| [R16-learn](research/R16-learn.md) | Can one learn both arguments of the undamped kernel using only launch perturbations? | [Lean v10](https://github.com/stefan-ernst/three-body/blob/79fe84dc57c06a72a1be09b6d4363f655865a1b0/research/R16-learn.md#14-the-launch-only-machine): yes, under finite-horizon (P), flow, variation and local analytic bounds. [One binary machine](https://github.com/stefan-ernst/three-body/blob/79fe84dc57c06a72a1be09b6d4363f655865a1b0/ThreeBody/BlockComplete.lean#L57-L75) returns a passing certificate in uniform polynomial bit time, including all failed trials. |
| [R16a](research/R16a.md) | Does full Poisson rank suffice without a quantitative frequency gap? | [Resolved on paper](https://github.com/stefan-ernst/three-body/blob/c7119ddc39cd8d9b567cc6f82039f7afe39e91ce/research/R16a.md) for states on ordinary analytic immersed tori. Conserved rows give R16's shared approximation. |
| [R16b](research/R16b.md) | Can a fixed number of distance derivatives recover the Gram matrix analytically at every phase? | [Resolved on paper](https://github.com/stefan-ernst/three-body/blob/1905acc4c211684391d1572de84c43c89030e8d3/research/R16b.md) through order four in the plane and five in space for a fixed launch. The jet embeds the torus modulo periods and gives another proof of R14c at maximal rank. |
| [R16c](research/R16c.md) | Can one polynomial bound cover a positive fraction of exact dyadic launches for exponentially long times? | [Proved in Lean](https://github.com/stefan-ernst/three-body/blob/108193a3634a5c1b22dbb42c3e10bf343f10eaf4/kam/Prediction.lean#L189-L198) through `2^⌊B/5⌋` for fixed rational planetary masses and a spatial box. The [paper](https://github.com/stefan-ernst/three-body/blob/37b696d3f2a81396cb78afe7417e8a04635cbba1/research/R16c.md) treats `2^(cB)` for fixed `0<c<1/4`. |
| [R16-integration](research/R16-integration.md) | Can Lean prove the full R16c machine theorem? | [Resolved, v8](https://github.com/stefan-ernst/three-body/blob/79396473da21b8311b3fd5a167657a8d1005259a/research/R16-integration.md): `ThreeBody.PredictionTarget.r16c : R16c`. One binary machine, one polynomial, both time directions and all precisions. [Checks](https://github.com/stefan-ernst/three-body/blob/79396473da21b8311b3fd5a167657a8d1005259a/research/R16-integration.md#reproduction). |
| [R16-replay](research/R16-replay.md) | When can multiple launches or dates share a residual check? | [Lean](https://github.com/stefan-ernst/three-body/blob/5627753c76d2747b6d6a283a36d8a5804c4ca946/ThreeBody/BlockReplay.lean#L105-L146): exact early collection at depth zero; at any depth, reuse with equal masses and direction after budget, launch and readout tests. [Portable replay v1](https://github.com/stefan-ernst/three-body/blob/12a5ab29d2d26f12906f01207e6c98983ebc99fa/research/R16-replay.md) includes two signed instances. |
| [R16-block](research/R16-block.md) | Can a single launch expansion certify an appreciable spatial turn within laptop limits? | [Version 1](https://github.com/stefan-ernst/three-body/blob/8805554b29bf374141a24d39352f76bbd46229d8/research/R16-block.md) derives the backward kernel from the diagonal. [Integer witness](https://github.com/stefan-ernst/three-body/blob/8805554b29bf374141a24d39352f76bbd46229d8/research/r16_block.py) at `T=1,p=32`. [Lean replay](https://github.com/stefan-ernst/three-body/blob/d74a464d810ba988bbb958deef017e613a01ccce/ThreeBody/BlockReplay.lean#L105-L107) accepted the [Go forecasts](https://github.com/stefan-ernst/three-body/tree/69526e97815f85e3f78f09cda0732b758dada450/cmd/predict/testdata) for this turn and a different launch at `T=-13/16,p=32`. [Measurements](cmd/predict/README.md#saved-examples-and-measurements). |
| [R16d](research/R16d.md) | Can we keep predicting after rounding changes the frequencies? | [Paper proof](https://github.com/stefan-ernst/three-body/blob/452f3fd0f11a964dab992449c86e9ea60ac63326/paper/recenter.pdf) through `exp(c 2^(B/m))` for some fixed `c>0, m≥5`, with arbitrarily high fraction by choosing the box. [Version 2](https://github.com/stefan-ernst/three-body/blob/a0d5773c70a54090ef54f174f2c41b8f3cbb8564/research/R16d.md#the-local-result-for-a-physical-five-torus) proves the local estimate near any ordinary analytic Diophantine five-torus with nonzero spin. Longer lattice guarantees remain open. |
| [R16e](research/R16e.md) | Can one certificate predict every real launch in a closed cell at every signed R16c date? | [Paper proof v1](https://github.com/stefan-ernst/three-body/blob/cb220667cf01d68e8fa90bbdceaae32e3b9f7466/research/R16e.md): polynomial bit work per cell on a positive fraction at every sufficiently fine depth. [Lean verifier](ThreeBody/BoxCheck.lean) and [oracle bound](ThreeBody/BoxOracle.lean); [formal scope](research/R16e.md#8-scope-and-reproduction). |
| [R17](research/R17.md) | Can fast individual predictions on the same exact grid use a small shared linear library of time curves? | [No on paper](https://github.com/stefan-ernst/three-body/blob/4c1e31dfd6d6e0dfc49e4e320649c4ebe854a1e1/paper/shared-curves.pdf). Even one relative component needs `Θ(H)` curves at `H = 2^floor(B/5)` for small fixed RMS error on rational dates. [Lean](ThreeBody/SharedCurves.lean) proves the finite bound from separated spectral models. |
| [R18](research/R18.md) | Can launch data bracket the last return inside a prescribed diameter before permanent escape? | [Lean v1](https://github.com/stefan-ernst/three-body/blob/2ff17ce157d4b978f48e556438f5045395f5f17f/research/R18.md) verifies windows and proves detector delay. [v2](research/R18-strip.md) treats one long flight, [v3](research/R18-chain.md) prescribed chains. [Paper v4](https://github.com/stefan-ernst/three-body/blob/637cd7516befa86a3aea01ffc54bf64b54366389/research/R18-survivors.md) gives matching `T^(-2/3)` orders under a fixed spatial law. [Paper v5](https://github.com/stefan-ernst/three-body/blob/f2a5881a651c5d0317ea40168679c97237e95eeb/research/R18-counts.md) gives finite mean return count and conditional fraction `≥c exp(−Ck)` for at least `k` returns. A uniform fraction remains open. |
| [R18-sign](research/R18-sign.md) | Can exact positions, outer motion, binary energy and spin plus a short phase interval determine a factor-two last-visit window? | [No on paper, v1](https://github.com/stefan-ernst/three-body/blob/3da606605018ec2e16a2533e77883db3ac148577/research/R18-sign.md). Opposite binary radial speeds give incompatible windows on rational launches even at phase scale `H^(−5n/2) exp(O(n))` after `n` shared long-flight letters. [Lean reductions](ThreeBody/ReturnSign.lean). |
| [R18-window](research/R18-window.md) | Can one launch block certify a temporary diameter excursion, a return and a permanent last exit? | [Version 1](https://github.com/stefan-ernst/three-body/blob/b97f8bd2748b8957df7261f9a3cb5eeaebf56c5d/research/R18-window.md) gives one spatial example with `E=1/8`, `7/8≤τ_R<1` and escaper 0. [Lean soundness](https://github.com/stefan-ernst/three-body/blob/b97f8bd2748b8957df7261f9a3cb5eeaebf56c5d/foundation/WindowReturn.lean) combines three readings from one residual with the permanent tidal tail. |
| [R18-P](research/R18-counts.md#4-r18-p--a-null-set-on-an-incoming-section) | Do almost all incoming parabolic section states reach an ordinary strict escape guard? | [Paper v5](https://github.com/stefan-ernst/three-body/blob/f2a5881a651c5d0317ea40168679c97237e95eeb/research/R18-counts.md#4-r18-p--a-null-set-on-an-incoming-section) would give conditional coverage tending to one for some growing minimum. [Paper v6](https://github.com/stefan-ernst/three-body/blob/1fcfdc6b930c7a2f91f59a56356dfef613c20d00/research/R18-section.md) reduces R18-P to R18-T and R18-D. Finite collisions and zero-spin escape are null on the graph. |
| [R18-T](research/R18-capture.md) | Is bounded or oscillatory capture null for the ten-dimensional incoming graph measure? | Open. [Paper v7](https://github.com/stefan-ernst/three-body/blob/4b498a7f091b92b0f60d84463cf0af28e28eeaef/research/R18-capture.md) identifies capture mass with the limiting tail of core residence from positive-speed arrivals, independently of R18-D. Positive bounded-capture mass forces at least logarithmic growth of mean residence. |
| [R18-W](research/R18-capture.md#3-an-exact-positive-side-test-for-r18-t) | Do incoming flux moments stay near their zero-speed values on average over widths with divergent sum? | Open, equivalent to R18-T on each compact. [Paper v7 §3](https://github.com/stefan-ernst/three-body/blob/4b498a7f091b92b0f60d84463cf0af28e28eeaef/research/R18-capture.md#3-an-exact-positive-side-test-for-r18-t) gives a sufficient modulus in `kq`. [Lean](ThreeBody/CaptureTrace.lean) checks the summability obstruction and moment limits. |
| [R18-D](research/R18-section.md#5-closing-the-circle) | Are bases with at least one ordinary strict escape phase dense for every ordering? | Open. [Paper v6](https://github.com/stefan-ernst/three-body/blob/1fcfdc6b930c7a2f91f59a56356dfef613c20d00/research/R18-section.md#5-closing-the-circle): positive mass of doubly parabolic passages would force open families of whole phase circles with equal incoming and outgoing periods. [Lean reductions](ThreeBody/ParabolicSection.lean). |
| [R19](research/R19.md) | Can a launch select and evaluate just one small endpoint generating function? | [Paper v1](https://github.com/stefan-ernst/three-body/blob/6c76f0f9efd1be96dfc280a5ea1279d576ca576c/research/R19.md) forces `Σ(1+k+r) ≥ N` over connected regular sheets for `N` rational launches at one date. [Lean](ThreeBody/EndpointIndex.lean) checks the index and grid reductions. See R19a for implicit addressing. |
| [R19a](research/R19a.md) | Can we compute the guard and selected germ without resolving nearby launches throughout phase space? | [Paper v1](https://github.com/stefan-ernst/three-body/blob/1dfb69d7ab5043a474922418091a9030dc8f42bf/research/R19a.md) selects one germ on the ordinary domain with ten shears and a global spatial operator. [Lean](ThreeBody/EndpointChart.lean) checks selection and error reductions. See R19b for a local result. |
| [R19b](research/R19b.md) | Can one regular phase cover an entire launch cell at polynomial cost? Can we dispense with compressed histories? | [Paper v1](https://github.com/stefan-ernst/three-body/blob/a2833f80e39327bdf77ac8e07b09d615981c41ae/research/R19b.md) controls all Hessian blocks on a positive fraction of spatial cells through `2^⌊B/5⌋`. [Lean](ThreeBody/EndpointCell.lean) checks inverse and readout reductions. R19c removes the time arrays. |
| [R19c](research/R19c.md) | Do real endpoint relations certify derivatives and a generating phase? What if only constrained perturbations are affordable? | [Paper v1](https://github.com/stefan-ernst/three-body/blob/59a4552592d399cf7444c5ba7f25555caa9686f3/research/R19c.md) transfers R20a to the R19b grid using 18 shifts per Jacobian. [Lean](ThreeBody/EndpointProbe.lean) checks prefix and inverse-frame estimates. See R19d for constrained probes. |
| [R19d](research/R19d.md) | Can admissible probes recover all physical outputs despite exponential transverse growth? Can local charts replace isolation? | [Paper v1](https://github.com/stefan-ernst/three-body/blob/1dfcd27ae9f2ddf9c0e42d92d331c5b541084872/research/R19d.md) constructs a symplectic extension from tangent data at polynomial cost on R20's isolated physical translations. [Lean](ThreeBody/EndpointConstraint.lean) checks chord, curvature and completion reductions. Buffered local discovery remains open. |
| [R20](research/R20.md) | Can we construct short endpoint relations when only the exact launch needs a narrow answer? | [Lean](ThreeBody/EndpointRelation.lean) proves signed soundness. [Paper v1](https://github.com/stefan-ernst/three-body/blob/f2323c0500571260aa7fbffcce8e01efc4efa1e1/research/R20.md) gives finite completeness and a polynomial search for isolated analytic translations. Linear shear can force linear total degree for shared thin relations. See R20a for local domains. |
| [R20a](research/R20a.md) | Can we discover the start domains from launch, including control of unreachable points? | [Paper v1](https://github.com/stefan-ernst/three-body/blob/aeb6082ffca9ac584b46ec09a050d597a8ee126d/research/R20a.md) gives polynomial endpoint-only construction on a positive fraction of the R16c grid. [Lean](ThreeBody/EndpointDomain.lean) proves signed soundness and the enclosure reductions. Which recurrent motions have separating polynomials and short maps on the enlarged domains? |
| [R20b](research/R20b.md) | Do analytic tubes suffice for domain discovery after frequency drift? Can we dispense with non-dyadic witnesses? | [Paper v1](https://github.com/stefan-ernst/three-body/blob/be43b28c4a9a3b98a7740f864ca2aa7e226117a4/research/R20b.md) transfers R16d and the conditional R16f geometry to endpoint-only search. Lean checks [separation](ThreeBody/EndpointPeak.lean) and [exact-leaf soundness](ThreeBody/EndpointLeaf.lean). The proof still uses all mesh durations. |
| [R20c](research/R20c.md) | Do the doubling dates suffice? Can a size bound replace approximation of the residual response? | [Paper v1](https://github.com/stefan-ernst/three-body/blob/e6ab16fe23d782945166adea48492ac82a4202c4/research/R20c.md) removes other witness dates on analytic invariant manifolds with dyadic value and residual fits, and on R16d grids. [Lean](ThreeBody/EndpointLadder.lean) checks the secant, correction and drift reductions. The size-only implication is open. |

These are alternative routes. R1 avoids the phase problem in R3; R2 can
test a proposed map from either route. The IDs denote research questions,
not claims of priority. Each note distinguishes the proposed step, its
precedents, the derivation and what would settle the remaining question.

## Common terms

- Three labeled points in three dimensions, positive real masses, `G=1`,
  arbitrary velocities. The closed segment from launch to signed physical
  date `T` must be collision-free. This includes zero, collinearity and
  zero angular momentum. There is no clearance supplied. Binary-contact
  positions and triple collision are separate questions.
- Write `L=(q,p)` with `pᵢ=mᵢvᵢ`, and `Φ_T` for ordinary motion. A launch
  **jet of order k** means the value and all indicated partial derivatives
  through total order `k` evaluated at a single launch, keeping `T` fixed.
  These derivatives are extra information, not observations obtained free
  with a scalar value. The canonical bracket is
  `{f,g}=∂q f·∂p g−∂p f·∂q g`. The Hamiltonian is
  `H=Σ |pᵢ|²/(2mᵢ)−Σᵢ<ⱼ mᵢmⱼ/|qᵢ−qⱼ|`.
- The collision-free vector field is analytic. Local analytic dependence
  composed over a compact ordinary arc gives an open domain of launches
  and masses and permits differentiation even at a degenerate triangle.
  The flow is canonical and conserves `H`. Thus
  `{f∘Φ_T,g∘Φ_T}={f,g}∘Φ_T` and `{f∘Φ_T,H}={f,H}∘Φ_T`.
  See [sources and formal coverage](PRIOR_WORK.md#tb-55--one-distance-as-a-function-of-launch).
- For computation use the [bit contract](COST.md#contract-tb-10), extended
  to **each** of the 18 outputs. Charge all setup, branches, derivatives,
  guard proofs, precision, memory, inversion and checking. Separate the
  fixed-launch growth in date length from the worst case over rational
  inputs. [Varying-input hardness](https://arxiv.org/abs/2612.22767v1)
  makes a uniform polynomial claim particularly strong. It does not give
  the same conclusion for a single fixed rational launch.

## What is already known?

An [exact series with a unique clock inverse](https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialFormula.lean)
and an [exact limit in physical time](ThreeBody/ClippedDomain.lean) already
exist. The unresolved cost includes generating the data of those formulas.
[Strip analyticity alone](PRIOR_WORK.md#research-priorities) gives no
better disk parameter by remapping within that strip. This says nothing
about the work of summing at a given argument. R4 compresses the
coefficients but still pays for the argument's depth.
[The finite Liouvillian obstruction](PRIOR_WORK.md#tb-49--which-general-formulas-can-be-excluded)
does not rule out implicit inversion or other special functions.

## Contribute or cite

The versioned notes are the research record. Cite the ID, title, version
and revision. Each note links to its first published version. A counterexample
to a stated implication, an earlier source with the same inputs, or a
proof of one missing step is useful. Contributions can cite the relevant
ID and section directly. Keep the ID when a question is resolved and
link the proof from its note.
