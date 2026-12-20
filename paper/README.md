# Research drafts

For new drafts and revisions use the [premise audit](../research/premise-audit.md)
when quoting the extensions. In particular, R16-lunar assumes `Family m`
at each fixed mass triple. R16-close assumes the [paper family](../research/R16-close-T.md)
with unequal inner masses, a dyadic oracle and ordinary motion. Its
independent verifier scans the interval; exact grids are TB-170.
The priced all-real cell record needs `Transfer` and `Bodies`.
R25a charges promised samples within `2^−(p+C)` and uses the paper
inverse (TB-177). R26–R28 require physical and transport arguments;
row size additionally needs same-mass `(G)` (TB-155), the elimination
steps and regularity at zero. R29's physical hardness claims assume
Doron-Arad–Mossel's estimates.

## R17 · Fast prediction can require many shared time curves

[Version 1 PDF](https://github.com/stefan-ernst/three-body/blob/4c1e31dfd6d6e0dfc49e4e320649c4ebe854a1e1/paper/shared-curves.pdf) · [Typst source](shared-curves.typ) · [Finite Lean theorem](../ThreeBody/SharedCurves.lean)

The same successful dyadic launches admit fast individual queries
and require many shared time curves. Sections 2–4 count Fourier
bins after rounding. Sections 5–6 transfer Gao's continuous theorem
to a finite table while preserving the two Jacobi groups.

```sh
uv run --no-project --with typst==0.15.2 python -c 'import typst; typst.compile("paper/shared-curves.typ", output="paper/shared-curves.pdf")'
```

## R16d · After the rounded orbit changes frequency

[Version 1 PDF](https://github.com/stefan-ernst/three-body/blob/452f3fd0f11a964dab992449c86e9ea60ac63326/paper/recenter.pdf) · [Typst source](recenter.typ) · [Lean components](../ThreeBody/Recenter.lean)

For exact rational launches near planetary tori, the proof uses the
new action of the input to avoid secular phase error. Sections 4–7
transfer a complex bound to the original flow and a uniform bit
bound on fine meshes. Paper proof for review.

```sh
uv run --no-project --with typst==0.15.2 python -c 'import typst; typst.compile("paper/recenter.typ", output="paper/recenter.pdf")'
```

## R14d · Short extensions with a fresh launch condition

[Version 1 PDF](https://github.com/stefan-ernst/three-body/blob/954c5720557dfbe22605d78f560ac0310d6ecac9/paper/interval-reset.pdf) · [Typst source](interval-reset.typ) · [Lean components](../ThreeBody/IntervalReset.lean)

Sections 3–6 recover a candidate using polynomial real growth without
a frequency gap. Sections 7–9 certify the state when the normal pair
preserves an analytic metric. Section 10 gives an abstract Hamiltonian
comparison with the earlier complex transport test. Paper proofs for review.

```sh
uv run --no-project --with typst==0.15.2 python -c 'import typst; typst.compile("paper/interval-reset.typ", output="paper/interval-reset.pdf")'
```

## R14c · Predicting from a distance torus without a frequency gap

[Version 1 PDF](https://github.com/stefan-ernst/three-body/blob/07edd1131483d82e44db2767f3ddd9622ced3cf1/paper/slice-blocks.pdf) · [Typst source](slice-blocks.typ) · [Lean components](../ThreeBody/SliceBlocks.lean)

Sections 2–4 recover the full Gram matrix and fix one direction
without changing physical time. Sections 5–7 transfer the R16a
bound to the reduced state and sum the rotation rate from its
compressed certificate. Paper proofs for review.

```sh
uv run --no-project --with typst==0.15.2 python -c 'import typst; typst.compile("paper/slice-blocks.typ", output="paper/slice-blocks.pdf")'
```

## R14b · Count the distance frequencies before the rotation

[Version 2 PDF](https://github.com/stefan-ernst/three-body/blob/87d9376347ec079b3c242c2eb4130b41ac774618/paper/shape-drift.pdf) · [Typst source](shape-drift.typ) · [Lean components](../ThreeBody/ShapeDrift.lean)

Sections 2–7 separate the overall rotation and count the remaining
variations. Section 8 gives an abstract Hamiltonian obstruction to
the common strip proposed in R14a. Sections 9–11 give a sufficient
test on the forward normal pair for three distance frequencies
in space, including prediction at negative dates. Paper proofs for review.

```sh
uv run --no-project --with typst==0.15.2 python -c 'import typst; typst.compile("paper/shape-drift.typ", output="paper/shape-drift.pdf")'
```

## R14a · Two incompatible returns and a way to certify both

[Version 1 PDF](https://github.com/stefan-ernst/three-body/blob/b96997b0739c7223191c517e517caed49fe00a8d/paper/return-boxes.pdf) · [Typst source](return-boxes.typ) · [Lean components](../ThreeBody/ReturnBoxes.lean)

Sections 2–6 give a conditional fixed-launch state theorem using
shrinking return boxes. Sections 7–9 use Koch's renormalization
theorem to obstruct a short Fourier metric for an abstract analytic
equation. Paper arguments for review.

```sh
uv run --no-project --with typst==0.15.2 python -c 'import typst; typst.compile("paper/return-boxes.typ", output="paper/return-boxes.pdf")'
```

## R12, R14 · Checking a date without finding the normal frequencies

[Version 1 PDF](https://github.com/stefan-ernst/three-body/blob/916b0859ae5667be9168e8be19e384cc43c8873b/paper/date-metric.pdf) · [Typst source](date-metric.typ) · [Lean components](../ThreeBody/DateMetric.lean)

Sections 2–3 give a finite check for a trial. Sections 4–6 price
two searches for a quadratic form. Sections 7–9 give sufficient
conditions on the remaining variations. Paper proofs for review.

```sh
uv run --no-project --with typst==0.15.2 python -c 'import typst; typst.compile("paper/date-metric.typ", output="paper/date-metric.pdf")'
```

## R11–R13 · When does a vertical perturbation become visible?

[Two-page report](euler-check.pdf) · [Typst source](euler-check.typ) · [Versioned method and raw data](https://github.com/stefan-ernst/three-body/tree/0e30c1a9b89d24716e672ea93241cff96b8f64a9/cmd/eulercheck)

An integer enclosure of a linear return and a separate Cartesian
simulation. Five crossings matched; two were not observed by the cap.

```sh
uv run --no-project --with typst==0.15.2 python -c 'import typst; typst.compile("paper/euler-check.typ", root=".", output="paper/euler-check.pdf")'
```

## R9, R12–R13 · Finding the orbit and certifying its launch

[Version 1 PDF](https://github.com/stefan-ernst/three-body/blob/e661c8f5ec43e0fc6f048a545ee2a811cbe516e8/paper/restart-tube.pdf) · [Typst source](restart-tube.typ) · [Lean components](../ThreeBody/RestartTube.lean)

Sections 2–4 give a two-sided estimate and eventual candidate recovery.
Sections 5–9 bound the size of restartable tubes. Sections 10–11 give
a finite-date check with an unknown invariant isotropic frame under
a different hypothesis. Paper proofs for review.

```sh
uv run --no-project --with typst==0.15.2 python -c 'import typst; typst.compile("paper/restart-tube.typ", output="paper/restart-tube.pdf")'
```

## R6, R9, R11–R12 · What exact launch data can certify

[Version 1 PDF](https://github.com/stefan-ernst/three-body/blob/c444be78e7309b1d9077acff0c5a87e36977612e/paper/launch-rows.pdf) · [Typst source](launch-rows.typ) · [Lean components](../ThreeBody/LaunchRows.lean)

Sections 2–5 give a launch-only Poisson rank condition and a finite
date check for the state on analytic tori. Sections 6–8 give rational
alternatives on a compact energy level, a rounded information bound
and a lower bound on the spectral scale. Paper proofs for review.

```sh
uv run --no-project --with typst==0.15.2 python -c 'import typst; typst.compile("paper/launch-rows.typ", output="paper/launch-rows.pdf")'
```

## R9–R11 · Predicting a frequency cluster without resolving it

[Version 1 PDF](https://github.com/stefan-ernst/three-body/blob/0818a2e232b6dd2cf5da356b50801e2ffba7531c/paper/cluster-window.pdf) · [Typst source](cluster-window.typ) · [Lean components](../ThreeBody/ClusterWindow.lean)

Cancel the scalar decoder's brackets in the formal launch series.
Evaluate gamma windows by coefficient blocks and predict clusters as
a whole. The bit bound requires a quantitative spectral promise.
Sections 5 and 8 give a local sharpness test and the relative-return
corollary. Paper proofs for review.

```sh
uv run --no-project --with typst==0.15.2 python -c 'import typst; typst.compile("paper/cluster-window.typ", output="paper/cluster-window.pdf")'
```

## R1, R6, R9–R10 · Finding the frequencies through a specified launch

[Version 1 PDF](https://github.com/stefan-ernst/three-body/blob/441b10b6278c8184e02dffb818176e4c20309aac/paper/pinned-torus.pdf) · [Typst source](pinned-torus.typ) · [Lean components](../ThreeBody/PinnedTorus.lean)

Sections 1–8 give a conditional Fourier construction on analytic
invariant tori and a separate finite-date verifier. Sections 9–10
show why explicit derivatives cannot be the general output and give
a reduced scalar-decoder target. Paper proofs for review.

```sh
uv run --no-project --with typst==0.15.2 python -c 'import typst; typst.compile("paper/pinned-torus.typ", output="paper/pinned-torus.pdf")'
```

## R6–R8 · A single coefficient solve for an escaping binary

[Version 1 PDF](https://github.com/stefan-ernst/three-body/blob/08d0dd5a99253a99588660eea5aeed5dfd469a80/paper/turn-index.pdf) · [Typst source](turn-index.typ) · [Lean components](../ThreeBody/TurnIndex.lean)

Sections 1–9 derive an all-index coefficient certificate for both kinds
of escape with a surviving pair, including fixed-date launch derivatives
and the normalized prefix query. Sections 10–11 give the separation
bounds needed for velocities. Paper proof for review; the formal part
checks the weighted error bounds, residual implication and algebra.

```sh
uv run --no-project --with typst==0.15.2 python -c 'import typst; typst.compile("paper/turn-index.typ", output="paper/turn-index.pdf")'
```

## R1–R2, R6–R7 · A three-body series for a specified date

[Version 1 PDF](https://github.com/stefan-ernst/three-body/blob/2e08d2308abc954708f0c212d01b5e5573046d2a/paper/capped-date.pdf) · [Typst source](capped-date.typ) ·
[Capped clock and residual](../ThreeBody/CappedDate.lean) ·
[Virial bound](../foundation/VirialClock.lean) · [Pole bound](../foundation/PrefixPole.lean) ·
[Root transport](../foundation/EscapeLift.lean)

Sections 1–6 give the [conditioned scalar jet](../research/R7.md)
and a cost bound for all ordinary arcs. Sections 7–10 give a
[fixed-launch prefix result](../research/R6.md) and a reduced
precision target. The full argument is a paper proof for review.

```sh
uv run --no-project --with typst==0.15.2 python -c 'import typst; typst.compile("paper/capped-date.typ", output="paper/capped-date.pdf")'
```

## R5–R6 · What a three-body coefficient sum reveals

[Version 1 PDF](https://github.com/stefan-ernst/three-body/blob/a6236430ecbd825fe1931634b4f7997e98458beb/paper/prefix-state.pdf) · [Typst source](prefix-state.typ) ·
[Inverse estimates](../ThreeBody/PrefixInverse.lean) · [Clock search](../foundation/PrefixClock.lean)

Sections 1–4 relate a signed prefix to a distant normalized state.
Sections 5–6 transfer a varying-input hardness result to the prefix.
Section 7 gives a sufficient precision schedule for [R6](../research/R6.md).
The reductions are paper proofs. The Lean files check parts of the
inverse and the one-sided search.

```sh
uv run --no-project --with typst==0.15.2 python -c 'import typst; typst.compile("paper/prefix-state.typ", output="paper/prefix-state.pdf")'
```

## R4–R5 · Summing three-body series by blocks of indices

[PDF](coefficient-blocks.pdf) · [Typst source](coefficient-blocks.typ) ·
[Lean lemmas](../ThreeBody/ParityBlock.lean) · [Next question](../research/R5.md)

Sections 1–4 give a proof of the [R4 block target](../research/R4.md).
Section 5 accounts for the physical clock and gives a rational example
where its argument is expensive to encode. Section 6 derives the R5
moment reduction. These are paper proofs with partial Lean coverage.

```sh
uv run --no-project --with typst==0.15.2 python -c 'import typst; typst.compile("paper/coefficient-blocks.typ", output="paper/coefficient-blocks.pdf")'
```

## R4 · Can a change of clock make three-body motion D-finite?

[PDF](clock-obstruction.pdf) · [Typst source](clock-obstruction.typ) ·
[Research note](../research/R4.md) · [Lean pole lemma](../ThreeBody/ClockPole.lean)

Sections 1–4 test a general analytic clock and one Cartesian output.
Section 5 applies the quotient result to the pinned normalized series.
The full theorem is a paper proof for review. To rebuild from the root:

```sh
uv run --no-project --with typst==0.15.2 python -c 'import typst; typst.compile("paper/clock-obstruction.typ", output="paper/clock-obstruction.pdf")'
```

## Finite power-log prediction for the spatial Newtonian three-body problem

[Review draft (PDF)](whole-curve.pdf) · [Typst source](whole-curve.typ)

Sections 1–5 cover signed full-state prediction and the maximal ordinary
interval. Section 6 gives the reusable escape test and its cost.
Section 7 compares earlier work and two restricted sufficient conditions
for global existence. Section 8 reports a benchmark of the
rapid-expansion implementation. Section 9 links the main declarations
and references.

## Reproduce

From the repository root, regenerate the PDF with the pinned Python
binding for Typst and its bundled fonts:

```sh
uv run --no-project --with typst==0.15.2 python -c 'import typst; typst.compile("paper/whole-curve.typ", output="paper/whole-curve.pdf")'
```

The draft links to [proof revision `c46f74a`](https://github.com/stefan-ernst/three-body/tree/c46f74a6f6ddbd2b40a361de8fcb27a6bad10048).
At that revision, run:

```sh
lake build
lake env lean Play.lean
```

`Play.lean` prints the theorem statements and their axiom dependencies.
The [cost notes](../COST.md#whole-curve-guards-tb-36) describe the
integer search and its limits. The [benchmark protocol](../COST.md#matched-spatial-horizons-tb-16)
gives the original runner revision, commands, environment, timeouts
and extended replay. The [CSV](../cmd/horizon/horizon.csv) includes
the five timed-out direct checks at 256 bits. Section 8 uses `total_ns`
for elapsed times and `dyadic_p_plus_4` for the rounded endpoints.

See the [prior-work comparison](../PRIOR_WORK.md) for the scope of the
literature and software review.
