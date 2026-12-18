# R18-window · A temporary excursion and a permanent exit

**TB-87 · [Version 1](https://github.com/stefan-ernst/three-body/blob/b97f8bd2748b8957df7261f9a3cb5eeaebf56c5d/research/R18-window.md) · 18 December 2026** · [Register](../RESEARCH.md) ·
[Comparison and stop rule](../PRIOR_WORK.md#tb-87--last-diameter-exit-from-a-launch-block) ·
[Go](../cmd/lastvisit/main.go) · [Lean](../foundation/WindowReturn.lean)

**Question.** Can a launch alone supply a certified last visit after
a genuine return, without following the intervening trajectory?
Use the [R18 event](R18.md#event-and-domain): `D` is the maximum of
the three distances and `τ_R` the greatest nonnegative time with
`D ≤ R`. The answer for the launch below is

```
D(0) < R,   D(1/8) > R,   D(7/8) < R,   7/8 ≤ τ_R < 1.
```

Body 0 escapes from both other bodies. The binary 1–2 stays bounded
and separated after time 1. The solution is ordinary for all future
time. The first exit cannot be permanent. Here it is the changing
projection of a rotating pair that causes the return in **diameter**.
This example does not require the escaper to turn back toward the
pair's center or make a second close encounter.

## Reproduce

From the repository root, with the pinned Lean toolchain, Mathlib
cache, Python 3 and Go 1.24 or later:

```sh
git submodule update --init foundation/three-body-lean
lake build
lake env lean Play.lean
cd foundation
python3 window_sources.py
lake build EscapeWindow checkEscape
lake env lean CheckWindow.lean
cd ..
work=$(mktemp -d)
go build -o "$work/lastvisit" ./cmd/lastvisit
launch=$(cat cmd/lastvisit/testdata/return.launch)
R=117129/8192
"$work/lastvisit" predict "$launch" "$R" "$work/w.cert" > "$work/w.window"
cmp "$work/w.window" cmd/lastvisit/testdata/return.window
window=$(cat "$work/w.window")
"$work/lastvisit" replay "$launch" "$R" "$window" "$work/w.cert"
```

`predict` needs only the Go binary, launch and threshold; use a fresh
output path. Its stdout is the clipboard record. Only `accepted`
and exit status zero from `replay` report successful verification.
The working directory for replay is the repository root. No simulation
or network access is needed to check a saved artifact after building.

**Negative control.** Test the temporary exit itself with
`go test ./cmd/lastvisit -run TestTemporaryExit -v`. The saved `1/8`
readout exceeds the threshold but fails the barycenter cut. A failed
guard alone would be inconclusive. The full replay recomputes this
readout and proves a subsequent strict visit. Changing the event,
e.g. `"$work/lastvisit" replay "$launch" 15 "$window" "$work/w.cert"`,
must reject the binding before starting Lean.

## Choosing the launch

In inertial units with `G=1`, no translation on input, use the
[exact record](../cmd/lastvisit/testdata/return.launch):

| Body | Mass | Position | Velocity |
|---|---:|---|---|
| 0 | `1/256` | `(7,0,0)` | `(81/256,0,0)` |
| 1 | `7/32` | `(-891/128,-61/512,0)` | `(-23/512,-15/1024,-21/512)` |
| 2 | `1/32` | `(-931/128,427/512,0)` | `(161/512,105/1024,147/512)` |

The pair has mass `k=1/4`, center `(-7,0,0)` initially at rest,
relative displacement `X=(-5/16,61/64,0)` and relative velocity
`W=(23/64,15/128,21/64)`. With the center-to-outer vector `y`,
the triple product `(y × X)·W` is nonzero. Body 2, the light member,
is initially farthest from body 0. Its range squared is
`F=|y−(7/8)X|²`, so

```
F(0) = (14+35/128)² + (427/512)²
R    = (1+ceil(8192 sqrt(F(0)))) / 8192 = 117129/8192.
```

This fixes the threshold from launch, before looking at any dates.
For `b=x₀−x₂`, `F′/2=b·b′`, `F″/2=|b′|²+b·(a₀−a₂)`.
The radial launch speed nearly cancels the x component of body 2's
velocity. This leaves a small positive first derivative of the range
(about `0.008`); attraction of the light member toward body 1 makes
the second derivative negative. Thus a small early excursion is
plausible. The outer radius `ρ=|y|` starts about `0.298` below `R`,
less than the ballistic advance `81/256` over the block. The speed
also has room for the [radial inequality](../foundation/three-body-lean/ThreeBody/SpaceFlyoutEquivalence.lean#L29-L34)
`3ρ(ρ′)² > 16(m₀+k)`. These are design criteria only. No Kepler
orbit, Taylor remainder estimate from these two derivatives, or
stored crossing time enters the decision.

## A bounded search

Use one [R16-block](R16-block.md) proposal at launch, unit positive
horizon, degrees `96,48,36` for the state, derivative and kernel.
Keep the `112`-bit grid and the five scalar budgets of that proposal.
The trial is restricted to the [existing one-block domain](../cmd/predict/README.md#trial-and-limits).
Check `D(0)<R` by squaring. Read all 18 components at the eight
rational addresses `i/8`, `i=1,…,8`, by Horner evaluation of the
same state coefficients, flooring at 36 fractional bits. None of
these evaluations initializes another. Choose `p=32`: even a
componentwise allowance of `2⁻³²` costs at most `2√3·2⁻³²` in a
distance, far below the `1/8192` design scale. Always check actual
margins. The residuals cover the entire block; a grid comparison
alone would not prove continuation or exclude a later return.

* Choose the first `E<1` with `|x₀−x₂|>R` and `ρ<R` certified.
  Choose the last subsequent `L<1` with `L≥1/2` and all three
  distances strictly below `R`. Set `U=1`, so `U≤2L`.
* At `U`, require `ρ>R` and all six strict [tidal signs](../foundation/WindowBoxes.lean#L101-L138):
  binding, outward motion, distance, radial speed, work and torque.
  Both implementations use rational balls, accounting for products
  by `rad(ab)=rad(a)(|center(b)|+rad(b))+|center(a)|rad(b)`.
* A failed sign, missing witness, failed block check or exhausted
  budget returns inconclusive. One proposal, eight addresses, no
  retries or change of escaper. The producer deadline is 120 s and
  the Lean subprocess deadline 300 s; the artifact cap is 32 MiB.

The table gives rounded differences from the exact polynomial
readouts, in physical length units. The decisions use strict rational
comparisons, never the displayed decimals. `1/4` and `3/8` are too
early for the width; `1/2` through `3/4` are superseded by `7/8`.

| Address | `D−R` | `ρ−R` |
|---:|---:|---:|
| 0 | −0.000192 | −0.297974 |
| 1/8 | +0.000241 | −0.258433 |
| 1/4 | −0.000346 | −0.218912 |
| 3/8 | −0.001805 | −0.179412 |
| 1/2 | −0.003984 | −0.139931 |
| 5/8 | −0.006725 | −0.100470 |
| 3/4 | −0.009870 | −0.061029 |
| 7/8 | −0.013254 | −0.021607 |
| 1 | +0.027109 | +0.017795 |

## What replay proves

The [portable window](../cmd/lastvisit/testdata/return.window) is
`TB1W R18.1 R 0 E L 1 32 LAUNCH`, using [TB-85's exact encoding](R16-replay.md#version-1-format).
The `0` identifies the escaper. The artifact consists of this line
and LF, then an unmodified `TB1C` artifact for the upper date with
its embedded `TB1S` answer and SHA-256. The digest covers the inner
artifact. The requested launch, threshold and window are matched
explicitly; Lean rechecks the window inequalities on the bound data.

[CheckEscape](../foundation/CheckEscape.lean) uses the staged
[TB-85 decoder](../CheckBlock.lean) and calls the same Boolean
`Window.verify` as [the theorem](../foundation/WindowReturn.lean).
`Collect.replay_eq` supplies `BlockCheck.check` at `U`. Twice
`reuse_checked` gives that same check at a new date, after recomputing
the readout and verifying launch, sign and budget. Thus the large
arrays need to be checked only once. Replay verifies the three
witness dates, not the producer's choice of first or last grid index.

`Window.verify_sound` proves the implication for **any** accepting
input. [Window.sound](../foundation/EscapeWindow.lean) joins the
ordinary prefix to the [permanent tail](../foundation/WindowTail.lean)
and maximizes the closed visits. `Future.unique` identifies both
earlier endpoints on that future. In particular for every `t≥U`,
`D(t) ≥ ρ(U) + ρ′(U)(t−U)/2 > R`. This excludes every later visit,
including tangencies. The proof uses only `propext`, `Classical.choice`
and `Quot.sound`; `CheckWindow.lean` fails on any additional transitive
axiom. The saved instance is native execution of a proved checker.
Parsing, staging, I/O, compiler and runtime are trusted. There is no
numerical trajectory comparison in this result.

This is one supported input. [R18-strip](R18-strip.md) studies a
different question with unbounded flights and two close encounters;
[R18-survivors](R18-survivors.md) treats a distribution of launches.
Neither rate is assigned to this program.

## Saved result

18 December 2026, macOS arm64, Go 1.27.5 and Lean 4.36.0.
`/usr/bin/time -l` on the two commands above, excluding compilation:

| Command | Wall time | Maximum RSS (bytes) | Result |
|---|---:|---:|---|
| `predict` | 2.37 s | 75,202,560 | [window](../cmd/lastvisit/testdata/return.window), 5,339,856-byte certificate |
| `replay` | 163.30 s | 96,174,080 | `accepted` |

The single trial includes the unused addresses. The original Go
artifact was saved before Lean replay; its SHA-256 is
`3bb1fbb4e77599d96dbc17db39f905a9068ea7a7eed35445fbd7b86d75ec3887`.
The temporary-exit control passed, and replay with the changed
threshold returned `inconclusive: event or launch mismatch`.
