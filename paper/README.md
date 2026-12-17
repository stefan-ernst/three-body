# Finite power-log prediction for the spatial Newtonian three-body problem

[Review draft (PDF)](whole-curve.pdf) · [Typst source](whole-curve.typ)

Sections 1–5 cover the finite-horizon theorem, reusable escape test and
its cost. Section 6 compares earlier work and two restricted sufficient
conditions for global existence. Section 7 reports a benchmark of the
rapid-expansion implementation. Section 8 links the main declarations
and references.

## Reproduce

From the repository root, regenerate the PDF with the pinned Python
binding for Typst and its bundled fonts:

```sh
uv run --no-project --with typst==0.15.2 python -c 'import typst; typst.compile("paper/whole-curve.typ", output="paper/whole-curve.pdf")'
```

The draft links to [proof revision `080f0ec`](https://github.com/stefan-ernst/three-body/tree/080f0ec7e217c72f4c93f1fd1a7bd70bec97c37c).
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
the five timed-out direct checks at 256 bits. Section 7 uses `total_ns`
for elapsed times and `dyadic_p_plus_4` for the rounded endpoints.

See the [prior-work comparison](../PRIOR_WORK.md) for the scope of the
literature and software review.
