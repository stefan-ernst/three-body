# Research drafts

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
