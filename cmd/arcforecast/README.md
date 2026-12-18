# TB-90 · Eight time units from the original launch

**Cheb.1, version 1 · 18 December 2026.** At `T=8` the [same spatial
launch](../predict/testdata/turn.launch) as TB-88 has a two-body
reference phase of 6 radians, nearly one revolution. The [saved
forecast](turn8.state) matched independent Cartesian simulation at
`p=32`. The comparison uses all 18 coordinates together, in the original
physical units. No rescaling of the masses or launch velocities.

This uses a different prediction method. TB-88's `R16.1` block ends at
one. `Cheb.1` solves for an entire polynomial arc at once, including
interior values of trial curves. It does not advance a state from one
date to the next. It is **slower than direct simulation** and encodes
the intervening motion. Its check is exact integer arithmetic in Go
with the argument below; it does not have TB-85's Lean replay.

## Reproduce

From the repository root, with Go 1.24 or later:

```sh
work=$(mktemp -d)
go build -o "$work/arcforecast" ./cmd/arcforecast
go build -o "$work/statecompare" ./cmd/statecompare
launch=$(cat cmd/predict/testdata/turn.launch)
"$work/arcforecast" -launch "$launch" -cert "$work/turn8.cert" > "$work/turn8.state"
forecast=$(cat "$work/turn8.state")
"$work/arcforecast" -launch "$launch" -cert "$work/turn8.cert" -check "$forecast"
"$work/statecompare" -launch "$launch" -forecast "$forecast"
cmp "$work/turn8.state" cmd/arcforecast/turn8.state
shasum -a 256 "$work/turn8.cert"
```

The predictor takes only a canonical `TB1L` launch. The date and
precision are fixed at 8 and 32. Inputs must be multiples of `2^-224`,
positions and velocities bounded by 8 in absolute value, with distinct
positions and positive masses of sum ≤3/4. The formula tag `Cheb.1`
distinguishes the new record from `R16.1`. The artifact is the forecast
line followed by 21 rows of 257 coefficients, one signed decimal integer
per line, divided by `S=2^224`. Rows are the nine positions, nine
velocities and three reciprocal distances `01,12,02`. Each magnitude
uses at most 232 bits. Rejection is inconclusive.

## One predeclared comparison

[Plan and sources](../../PRIOR_WORK.md#tb-90--one-longer-arc-against-direct-propagation).
One trial on macOS arm64, Go 1.27.5, excluding compilation. The forecast
and artifact were written and rechecked before starting the simulator.
Peak RSS and wall time from `/usr/bin/time -l`:

| Operation | Wall | Peak RSS (bytes) |
|---|---:|---:|
| Forecast including check and output | 8.26 s | 12,091,392 |
| Go check from saved artifact | 0.25 s | 10,059,776 |
| Direct comparison process | 0.01 s | 4,718,592 |

The proposal alone took 7.962 s. The 154,147-byte artifact has SHA-256
`29689336084dd688d22b1adb8d44eaaf4ec9c5c1656bb855534472a12bb3c1d4`.
Both checks reported maximum residual coefficient one-norm `< 2^-204`.

The [simulator](../statecompare/solver.go) used only the two clipboard
records. Classical RK4 from launch at 2048, 4096 and 8192 equal steps
ends exactly at 8 on all grids. All three integrations took 2.505 ms
combined. Successive Euclidean changes were `1.16048e-11` and
`6.66643e-13`. Charge the entire last change plus `1e-12` as empirical
uncertainty. The result was

```
discrepancy   + allowance     = combined      < target
3.1550341e-11 + 1.6666431e-12 = 3.3216984e-11 < 2.3283064e-10
```

The numerical allowance is not a rigorous simulator enclosure. The
following separate argument uses no simulator result.

## Why the check suffices

Write `s=t/4−1`. [Proposal](propose.go): start with constant positions.
For 80 iterations evaluate the acceleration on the previous trial at
257 Chebyshev–Lobatto nodes, interpolate it, integrate twice in `s`
with factor four and impose the original launch after each integration.
Use degree 256 and floor to the grid. The proposal alone clips trial
gaps below 3/4. Finally interpolate the reciprocal lengths. No convergence
or node accuracy claim is required.

[Check](check.go): use `2T_i T_j = T_(i+j) + T_|i−j|` without truncation
through degree 1024. Differentiate by the exact Chebyshev recurrence,
dividing by four for physical time. Bound the following polynomials by
`e=2^-88` in coefficient one-norm, hence uniformly since `|T_k|≤1`:

```
X' − V
V'_i − sum_{j≠i} m_j (X_j−X_i) w_ij³
w_ij² |X_j−X_i|² − 1
```

The first two checks are componentwise. Require exact launch at `s=-1`,
`w(-1)>0` and coefficient one-norm of `w` at most `9/8` on each pair.
Then `w` cannot change sign, and trial separation `r` satisfies
`r ≥ sqrt(1−e)/(9/8) > 7/8`. Applying the mean value theorem to
`u^(3/2)` near 1 gives `|(wr)³−1| ≤ 2e`. Substituting the physical
force costs at most `2e/(7/8)²` per unit mass in Euclidean norm.

Use the maximum over bodies of Euclidean position error and one third
Euclidean velocity error. In this norm the trial's physical residual is
at most `max(√3, (√3 + (3/4)·2/(7/8)²)/3) e < 2e`. Until error 1/16
every point on the segment from trial to solution has gaps ≥3/4. The
derivative of `z/|z|³` has eigenvalues `1,1,−2` divided by `|z|³`.
The acceleration Lipschitz bound is thus `2·2·(3/4)/(3/4)³ < 9`,
so the first-order system has bound 3 in the scaled norm. Grönwall
from zero error gives `2e(exp(24)−1)/3 < 2^-52`. This excludes first
exit. Bounded states and positive gaps give ordinary continuation
through the closed interval, with uniqueness by local smoothness.

Finally sum coefficients at `s=1`, floor the 18 values to 36 binary
places and require exact agreement with the pasted answer. Total
Euclidean error is at most `√30·2^-52 + √18·2^-36 < 2^-32`.
This implication trusts decoding and the Go calculation. It yields
no general horizon or efficiency bound.
