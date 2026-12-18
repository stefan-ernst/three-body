# R16-replay · Check one block, then reuse it

**TB-85 · Version 1 · 18 December 2026** · [Register](../RESEARCH.md) ·
[Prior work](../PRIOR_WORK.md#tb-85--portable-one-block-replay) ·
[Go predictor](../cmd/predict/README.md)

Can a verifier check a saved state prediction without rerunning its
producer, and when can it share that work across different launches?
**Yes.** At address depth zero, early collection gives exactly the
original decision. Once a block passes, changing the date, precision
or even the initial state can cost only scalar checks and state
readout. The same masses and time direction are required for this
shortcut; the new launch must pass the physical and reciprocal tests.

## Run from the repository root

With the pinned Lean toolchain and Go 1.24 or newer:

```sh
lake build checkBlock
work=$(mktemp -d)
go build -o "$work/blockcert" ./cmd/blockcert
"$work/blockcert" fixture "$work/local.cert" > "$work/records"
launch=$(sed -n '1p' "$work/records")
forecast=$(sed -n '2p' "$work/records")
"$work/blockcert" inspect "$launch" "$forecast"
"$work/blockcert" replay "$launch" "$forecast" "$work/local.cert"
```

`inspect` requires only the two copyable strings. It labels all 18
exact components **unverified**. A simulator can parse the same pair with
[`blockrecord.ParseForecast`](../internal/blockrecord/record.go),
compare at the exact physical date and retain a separate numerical
uncertainty estimate. No shared directory, digest service or proof file
is needed for that comparison. Visual or numerical agreement does not
establish the error guarantee. `replay` needs the third, binary artifact.
Only `accepted` with exit code 0 reports successful proof replay.

The fixture instantiates [BlockStart.seed](../ThreeBody/BlockStart.lean#L103-L129):
the state is constant, reciprocal gaps are floored at 32 binary places,
the Jacobian is empty and the kernel is the identity. It exercises the
interface at `T=2⁻⁴⁰,p=8`. It says nothing about useful horizons or speed.

### Reuse without paying for another kernel

The following checks the original artifact once, then makes two new
readouts. In the second, body 2's z-velocity changes from zero to
`1/200000`. Increase the launch allowance `δ` to `1/160000`. This
fits the remaining budget; the previous `1/256000` would fail.

```sh
near='TB1L G1 0 1 1 1 0 0 0 3 0 0 0 4 0 0 0 0 0 0 1 0 1 1/200000'
"$work/blockcert" reuse "$launch" "$forecast" "$work/local.cert" \
  "$launch" 0 7 1/256000 \
  "$near" 1/2199023255552 8 1/160000
```

Supply 1–16 groups `NEW_LAUNCH T P DELTA`. A successful batch prints
`accepted` followed by one bound `TB1S` line per group. Every line
embeds its own launch. Rerun the batch with the original three records
and requested groups to reproduce it. The original file remains bound
to the original forecast; passing a new forecast as the original is
an error. The command emits no partial successes. No persistent cache
of trusted decisions is involved.

For the [unit turn](R16-block.md), for example, the strict budget ratio
with new `δ` is `1/2 + 2⁶⁴ δ`. Thus `δ < 2⁻⁶⁵` is necessary and
sufficient for this **one** inequality at nonnegative `δ`. Holding
positions fixed and using `δ=2⁻⁶⁶`, every rational perturbation of
each velocity by at most `2⁻⁶⁶` fits the launch test: the physical
initial state was exact and the bracket already holds at `2⁻¹¹²`.
All rational dates in `[0,1]` and `0≤p≤42` fit the other scalar bounds
with the floored readout. This example follows by inequalities; the
CLI also enforces text and batch limits. Such launches are close enough
to use the **same** prediction at this accuracy. This does not resolve
their differences or solve [TB-67's continuous cell problem](https://live.windshift.dev/workspace/TB/item/67).
For substantially different launches generate a fresh proposal.

## Version 1 format

All text is ASCII with single spaces, no surrounding whitespace. When
stored one line per file, remove the terminating LF before passing a
record as an argument. A rational is a base-ten integer or `n/d` in
lowest terms, `d>1`, no `+`, leading zeros or negative zero. No decimal
point, exponent, implicit base or float conversion. Naturals use the
same unsigned integer spelling. The tags fix inertial Cartesian units
with `G=1`, physical time from zero and no recentering. The caller
uses the same length and mass units in both processes; the time unit
is fixed by `G=1`. Body order is 0,1,2, then x,y,z within each body.

```
TB1L G1 0 m[3] x[9] v[9]
TB1S R16.1 T p predicted_x[9] predicted_v[9] <entire TB1L record>
TB1C R16.1 d Y A K bits r delta M epsilon B
```

Brackets denote field counts, not literal syntax. `TB1L` is itself the
canonical launch ID. This keeps the state record self-contained and
makes binding a byte comparison, without assuming collision resistance.
`T` is a signed rational; velocity always means **physical** velocity.
`p` specifies absolute Euclidean error `≤2⁻ᵖ` over all 18 entries.
`TB1W` is reserved for escape windows and rejected by this state reader.

The artifact is exactly `TB1C line || LF || TB1S line || LF || payload`
followed by the 32 raw SHA-256 bytes of that concatenation. The digest
detects transport corruption; anyone can recompute it. The payload is
the [R16-block §5](R16-block.md#5-resource-ledger-and-go-handoff)
layout generalized to smaller degrees. Each integer is 16 bytes signed
two's complement, most significant byte first, representing that
integer divided by `2^bits`. The coefficient count is exactly

```
21·Y + 441·A + 441·(K+1)(K+2)/2 + 18.
```

Use the 18 physical slots followed by inverse lengths 01,12,02. Store
`Y[l,j]`, `A[l,b,j]`, `K[l,i,b,j]` and `answer[18]`, with the rightmost
index fastest. `Y,A` are counts including the constant; `A=0` means
empty lines. Kernel exponents `i,j` are nonnegative with `i+j≤K`.
Include every zero. Each entry becomes a width-one column with its
coefficient as row, 1 as terminal and no steps. There is one time
cell, rate `2^d`, horizon `2^(-d)`. The five rational budgets have
the original [Candidate meaning](R16-check.md#finite-interface-for-the-constructor).
`pack LAUNCH T P HEADER RAW FILE` constructs a forecast from the last
18 payload entries and wraps those exact bytes; packing is unverified.

Limits: 160 bytes per rational, 4096/8192/1024 bytes for launch,
forecast and header, `p,d≤256`, `1≤Y≤97`, `0≤A≤49`, `0≤K≤36`,
`0≤bits≤126`, artifact ≤32 MiB. Unsupported dimensions and timeout
are inconclusive. Use the built binary for exit codes: 1 for rejection,
2 for resource limits or unavailable checker. A killed process, crash
or missing output is inconclusive. The parent enforces a 300 s checker
deadline. RSS is measured, not a hard allocator limit. Run with a
2 GiB process budget for the resource comparison.

## What is proved

1. [BlockCollect](../ThreeBody/BlockCollect.lean) proves that a hash
   table fold preserves the syntactic key set **and** the sum against
   every rational test function on keys. Insertion adds the old and
   new coefficient even when the result is zero. Nested sums show that
   this relation survives convolution; testing against the indicator
   of a key recovers its exact collected coefficient. The time-only
   fast key and the optional nonzero 21-axis exponent vector are proved
   interchangeable with `Power`.
2. At depth zero the order mask reads 1 on the unique empty word and
   there are no joins. Energy is a single square. `same_test` proves
   equivalence with the original `Poly.test`, including the nonnegative
   bound and exact key count. In particular it avoids materializing
   the 108,470,495,616 raw field terms of one degree-96 reciprocal defect.
3. [Collect.replay_eq](https://github.com/stefan-ernst/three-body/blob/d74a464d810ba988bbb958deef017e613a01ccce/ThreeBody/BlockReplay.lean#L105-L107)
   lifts this to equality of the returned `Option Answer` for **all**
   `Arrays 0`, queries, budgets, rate exponents and answers. There is no
   premise about widths, sparsity, coefficients, geometry or convergence.
   The original launch, budget and rounding tests run unchanged.
4. [reuse_checked](https://github.com/stefan-ernst/three-body/blob/5627753c76d2747b6d6a283a36d8a5804c4ca946/ThreeBody/BlockReplay.lean#L111-L146)
   applies at **any depth** after an initial `check` success. The arrays
   test depends on the query only through the masses and sign. With
   those fixed, update `δ`, floor the sampled answer at `p+4` fractional
   bits, and check the new scalar budget, positive masses and gaps,
   launch bracket and rounding. Success implies the original checker
   would accept this retargeted candidate. For a batch the array work
   is paid once. Each extra query evaluates state lines at zero and the
   new fraction, with no kernel or Jacobian convolution. New dates with
   large denominators can still increase rational arithmetic cost.
5. [BlockCheck.sound](../ThreeBody/BlockCheck.lean#L154-L174) gives
   ordinary existence, uniqueness on the signed segment, and the
   full-vector bound. Failure proves none of their negations.

**Trust boundary.** The [Go reader](../internal/blockrecord/record.go)
checks the envelope, digest, exact launch/forecast match and frame size.
The [driver](../cmd/blockcert/main.go) forwards the actual argument
strings, header and those same payload bytes to the prebuilt
[Lean executable](../CheckBlock.lean). Lean parses again, reconstructs
the query and arrays, compares all 18 stored answers exactly with the
forecast before and after checking, and rejects trailing bytes. No
source code, theorem, executable path or callback comes from a record.
Trust the chosen checkout and binary, both decoders, indexing and I/O,
the compiler/runtime, native arithmetic and process supervision. The
equivalence proofs are kernel checked; each concrete replay is a
native execution, not a newly elaborated kernel proof about file bytes.
The producer and numerical solver supply no premises.

## Two signed checks and reproducibility

The [predeclared](../PRIOR_WORK.md#tb-85--portable-one-block-replay)
verification used a single fixed proposal for each launch. To
regenerate both payloads and their portable records from the root,
after building `blockcert` above:

```sh
python3 -B - "$work" <<'PY'
import sys
from pathlib import Path
from research.r16_block import propose
root = Path(sys.argv[1])
(root / 'turn.raw').write_bytes(propose())
(root / 'tilt.raw').write_bytes(propose((3,1,2), (0,0,0,0,0,4,-2,0,1), -1))
PY
turn='TB1L G1 0 1/2 1/16 1/16 0 0 0 1 0 0 0 4 0 0 0 0 0 0 3/4 -3/8 0 0'
tilt='TB1L G1 0 3/16 1/16 1/8 0 0 0 1 0 0 0 4 0 0 0 0 0 0 1/2 -1/4 0 1/8'
h='TB1C R16.1 0 97 49 36 112 1/70368744177664 1/5192296858534827628530496329220096 131072 1/8 1/73786976294838206464'
a=$("$work/blockcert" pack "$turn" 1 32 "$h" "$work/turn.raw" "$work/turn.cert")
b=$("$work/blockcert" pack "$tilt" -1 32 "$h" "$work/tilt.raw" "$work/tilt.cert")
"$work/blockcert" replay "$turn" "$a" "$work/turn.cert"
"$work/blockcert" replay "$tilt" "$b" "$work/tilt.cert"
```

On macOS arm64 the two [d74a464](https://github.com/stefan-ernst/three-body/commit/d74a464d810ba988bbb958deef017e613a01ccce)
replays ran concurrently, timed separately by `/usr/bin/time -l`.
Both printed `accepted`. The second has different mass ratios, a
different inner speed, and nonzero outer z-velocity. Its relative
inner z is about `−0.479` instead of `+0.682`.

| Query | Artifact bytes | Wall seconds | Peak RSS bytes |
| --- | ---: | ---: | ---: |
| Turn, `T=1,p=32` | 5,339,628 | 221.41 | 99,844,096 |
| Tilt, `T=−1,p=32` | 5,339,638 | 207.14 | 96,043,008 |

SHA-256 of the complete artifacts, in order:

```
68be52d871bd811aa1651eb92be7183be1979b0a37bea82bb6ad16a0ccc27e17
a488122cb7455337e09ee591113b8d0dc8ab799bf4fd54e04bcc6695671f1209
```

The [independent Go producer](../cmd/predict/README.md#saved-examples-and-measurements)
gave the same turn artifact and another geometry at `T=−13/16`.
Direct numerical propagation was faster for those short arcs. The
saving here is over the literal certificate expansion and over repeated
verification of the same arrays. These are individual acceptances,
not a success rate or a test for the family in R16c.

Run `lake build`, `lake env lean Play.lean` and
`go test -count=1 -v ./cmd/blockcert` after building the checker.
The [integration tests](../cmd/blockcert/main_test.go) include offline
inspection, changed launch, changed precision binding, a changed
answer outside tolerance with a fresh digest, binary answer mismatch
inside tolerance, broken identity kernel, truncation, timeout handling
and positive/negative reuse cases. Both new public proof reports use
only `propext`, `Classical.choice`, `Quot.sound`.
