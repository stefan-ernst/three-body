# Three-body prediction in Lean

**Can we predict where three bodies will be at a distant time without
tracing the orbit in between?**

Starting with three positive masses, their positions and velocities in
three dimensions, and a time before or after launch, we want all 18
coordinates of the Newtonian state at that time. We study both the
accuracy of the answer and the computation needed to obtain it.

## What we know

- **General prediction.** For rational inputs, the [Lean-verified endpoint
  search](research/R20f.md) returns exactly when the motion is collision-free
  between launch and the requested time, including both endpoints. It
  builds a polynomial map before applying it to the launch. The combined
  error in all 18 coordinates is at most `2⁻ᵖ` for any requested precision `p`.
- **Long-term prediction.** For certain fixed planetary masses, [one
  algorithm](research/R16-cell-scale.md) works on a positive fraction of
  every sufficiently fine `2⁻ᴮ` grid in a fixed region of initial states.
  For those launches it handles every rational time `|T| ≤ 2^(B−b₀)`
  for a fixed integer `b₀`. Its running time is polynomial in `B`,
  the bit length of `T` and `p`.

**Open question:** What properties of the motion make a distant prediction
efficient, especially when the bodies keep returning to one another?
The general search guarantees accuracy but can be extremely expensive.

## Try a prediction

- [Predict all 18 coordinates](cmd/predict/README.md#reproduce) with Go
  and replay the certificate in Lean. The examples include a backward
  prediction at `T = −13/16`. This limited implementation can be inconclusive.
- [Verify a permanent escape](research/R18-window.md#reproduce). In this
  example the largest distance between bodies exceeds a threshold at
  `1/8`, falls below it at `7/8`, then stays above it forever from time `1`.

## Check the proofs

With [Elan](https://github.com/leanprover/elan) installed, run from the repository root:

```sh
lake exe cache get
lake build
lake env lean Play.lean
```

`Play.lean` shows theorem statements, axioms and worked examples.
The [planetary prediction theorem](research/R16-integration.md#reproduction)
and [foundation checks](GUIDE.md#checking-against-flyryans-foundation)
have separate build steps. See the [proof audit and regression checks](scripts/README.md)
for the full suite.

## Explore the research

- [Results and worked examples](GUIDE.md) — formulas, simulations and verification commands.
- [Active research](ACTIVE.md) and [problem register](RESEARCH.md) — open questions and proof status.
- [Research drafts](paper/README.md), [prior work](PRIOR_WORK.md) and [computational costs](COST.md).
