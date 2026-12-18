# One-block spatial prediction · R16.1

**TB-88 · version 1.** Predict the three positions and three velocities
at one signed physical date from a pasted launch. A successful command
writes one exact forecast line to stdout, a human-readable approximation
to stderr and a separate binary certificate. The launch, forecast and
certificate can travel separately. Run proof replay on the actual saved
records; the decimal display is not the claim.

[Longer comparison at T=8](../arcforecast/README.md) uses the same
turn launch with a different global polynomial and a Go residual check.

## Reproduce

From the module root with Go 1.24 or later:

```sh
work=$(mktemp -d)
go build -o "$work/predict" ./cmd/predict
go build -o "$work/statecompare" ./cmd/statecompare
turn=$(cat cmd/predict/testdata/turn.launch)
back=$(cat cmd/predict/testdata/backward.launch)
"$work/predict" -launch "$turn" -time 1 -p 32 -cert "$work/a.cert" > "$work/a.state"
"$work/predict" -launch "$back" -time=-13/16 -p 32 -cert "$work/b.cert" > "$work/b.state"
a=$(cat "$work/a.state")
b=$(cat "$work/b.state")
```

The files give the exact input rule: `TB1L G1 0`, three masses, nine
positions, nine velocities. Each group of nine is in body order 0,1,2
and within each body in x,y,z order. No centering. Use reduced fractions
or integers separated by single spaces. The first launch is the
[TB-86 spatial turn](../../research/R16-block.md#1-query-and-physical-scale).
The second is independent: two bodies at opposite ends of the x diameter
and a third at `(0,2,1)`, with velocity differences spanning space with
the initial position differences. Its negative target falls between
frames at 60 Hz. Both use physical time from zero with `G=1`.

### Independent proof replay

The predictor does not invoke the verifier. From the root, using the
repository's Lean toolchain:

```sh
lake build checkBlock
go build -o "$work/blockcert" ./cmd/blockcert
"$work/blockcert" replay "$turn" "$a" "$work/a.cert"
"$work/blockcert" replay "$back" "$b" "$work/b.cert"
```

`blockcert` checks the digest, framing and exact text bindings.
[CheckBlock](../../CheckBlock.lean) decodes rational fields and signed
coefficients, compares the answer with the pasted values and runs
[the collected check](../../ThreeBody/BlockReplay.lean). The Lean
equivalence to `BlockCheck.check` connects acceptance to the soundness
theorem. The record parsers, native execution, I/O and resource
accounting are trusted. A checksum alone proves no error bound. A
timeout at 300 s is inconclusive. The replay input contains data only.

### Numerical comparison

Only after saving the forecasts, in a separate process:

```sh
"$work/statecompare" -launch "$turn" -forecast "$a"
"$work/statecompare" -launch "$back" -forecast "$b"
```

The [comparison](../statecompare/solver.go) evaluates the three
Cartesian inverse-cube forces afresh at every RK4 stage, integrating
from launch independently with 64, 128 and 256 steps. It does not
open the certificate. It requires exactly representable binary64
inputs, answers and half-step times. The dates above are dyadic, so
the grids end exactly at the requested dates. Let `d1,d2` be successive
Euclidean differences in the entire state. Require `4 d2 ≤ d1` or
`d2 ≤ 10^-13`. Charge `u = d2 + 10^-13` (the whole last difference
plus a roundoff allowance), and require the fine-grid discrepancy
plus `u` to fit `2^-p`. This is an empirical uncertainty estimate for
these smooth, short arcs. Only the certificate addresses rigorous error
and existence. The reported solver time includes all three integrations.

### Failure paths

```sh
"$work/predict" -launch "$turn" -time 1 -max-bytes 1024 -cert "$work/small.cert"
"$work/statecompare" -launch "$back" -forecast "$a"
"$work/blockcert" replay "$back" "$a" "$work/a.cert"
```

Expect nonzero status: `inconclusive` for the producer and numerical
comparison, `launch binding mismatch` for replay. A failed forecast emits no
prediction. Use a fresh certificate path: existing files are never
overwritten. No conclusion about collision or solvability follows.

## Trial and limits

* One trial, depth and rate exponent zero, width one, horizon one.
  Positive masses at most 8, distinct positions, all position and
  velocity components in `[-8,8]`. Every launch scalar must be an exact
  multiple of `2^-112`. `-time` takes up to 80 characters, integer or
  fraction with positive denominator, `|T| ≤ 1`, reduced denominator
  at most 128 bits. `-p` is 0 through 42 (default 32). These are
  eligibility limits, not a guarantee of success.
* [Proposal](../../internal/oneblock/propose.go): use the **signed**
  field on 18 physical coordinates and the three reciprocal gaps
  `01,12,02`. Keep physical velocities, including at negative dates.
  Compute 96 normalized orders at launch, 48 derivative orders and
  the two-time kernel through total degree 36 by its source recurrence
  and diagonal. Use exact products and floor to 112 fractional bits.
  Evaluate the state once at `|T|` by rational Horner evaluation,
  then floor to `p+4` fractional bits. No sampling of a trajectory,
  second launch, stepping fallback or cached coefficients.
* [Precheck](../../internal/oneblock/check.go): apply the
  [depth-zero tests](../../research/R16-block.md#3-exact-decision-without-the-expanded-lists)
  with `(r,δ,M,ε,B)=(2^-46,2^-112,2^17,1/8,2^-66)`. The strict budget
  ratio is `1/2 + 2^-48`, and `p ≤ 42` implies `10·2^p·r ≤ 1`.
  Check positive-root brackets, launch, rounding and all polynomial
  tests, including cancelled powers and the source residual through
  total degree 84. Multiplying masses by the same `S=2^112` as the state
  allows a common denominator `S^5` for the full perturbed field. The
  time denominator in the final sample contributes at most `96·128`
  extra bits. No convergence rate is assumed.
* The [fixed-shape ledger](../../research/R16-block.md#5-resource-ledger-and-go-handoff)
  bounds storage and work. Limit each stored magnitude to 8. The
  payload is 333,687 signed 128-bit integers, 5,338,992 bytes before
  framing. `-max-bytes` caps the entire artifact at 32 MiB or less.
  `-timeout` can lower the 120 s deadline. Go has a 512 MiB soft memory
  target; compare measured peak RSS against 2 GiB per process.
* [TB-69](../../ThreeBody/BlockCheck.lean#L154-L174) proves the result
  **if the exact check accepts**: a unique ordinary solution on the
  signed segment and Euclidean error at most `2^-p` across all 18
  coordinates together. [TB-73](../../research/R16-integration.md)
  bounds a particular scheduled binary search on a positive fraction
  of fine planetary grids. This proposal bypasses that search and its
  compiler. Neither its success theorem nor its long horizon transfers.

Run `go test ./...` for the Go checks. The two bounded runs follow the
[predeclared comparison](../../PRIOR_WORK.md#tb-88--a-launch-only-go-forecast).

## Saved examples and measurements

18 December 2026, macOS arm64, Go 1.27.5. One attempt each. The two
producer processes ran concurrently; both had exited successfully
before any comparison or replay. Times exclude compilation. Use
`/usr/bin/time -l` before each executable for process wall time and
peak resident bytes. The solver's internal timer covers the three
integrations (each whole comparison process was under 0.01 s).

| Launch → exact forecast | T | Forecast wall | Peak RSS (B) | Artifact (B) | Direct RK4 | Discrepancy + uncertainty |
|---|---:|---:|---:|---:|---:|---:|
| [Turn](testdata/turn.launch) → [A](testdata/turn.state) | 1 | 1.67 s | 83,951,616 | 5,339,628 | 80 µs | 4.033e-11 + 8.383e-12 |
| [Backward](testdata/backward.launch) → [B](testdata/backward.state) | −13/16 | 1.55 s | 74,727,424 | 5,339,648 | 71.166 µs | 3.062e-11 + 1.131e-13 |

**Independent replay accepted both saved outputs.** These were the
actual [Go records](https://github.com/stefan-ernst/three-body/tree/69526e97815f85e3f78f09cda0732b758dada450/cmd/predict/testdata)
and the artifacts hashed below. The two `blockcert replay` processes
ran concurrently, with the [TB-85 checker](https://github.com/stefan-ernst/three-body/blob/d74a464d810ba988bbb958deef017e613a01ccce/CheckBlock.lean).
Each result covers the entire 18-vector at the stated physical date,
including the velocities.

| Record | Replay wall | Peak RSS (B) | Euclidean error bound |
|---|---:|---:|---:|
| A | 223.33 s | 100,450,304 | ≤ 2⁻³² |
| B | 218.64 s | 98,336,768 | ≤ 2⁻³² |

Both numerical comparisons met `2^-32 ≈ 2.3283e-10`. The successive
differences were `(1.330e-10,8.283e-12)` and `(2.046e-13,1.309e-14)`.
Direct propagation was faster even before charging replay. It estimates
error; it supplies no certificate. Neither measurement is a scaling
result. The 1024-byte limit and the mismatched launch failed as required.

Check the regenerated records and SHA-256 of the two binary artifacts:

```sh
cmp "$work/a.state" cmd/predict/testdata/turn.state
cmp "$work/b.state" cmd/predict/testdata/backward.state
shasum -a 256 "$work/a.cert" "$work/b.cert"
```

```text
68be52d871bd811aa1651eb92be7183be1979b0a37bea82bb6ad16a0ccc27e17  a.cert
4c4dd7d977a54d8ba576f679c668fea109c0a71162f0cdb4e7f911d4832298f7  b.cert
```
