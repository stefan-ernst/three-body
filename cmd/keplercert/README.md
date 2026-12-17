# keplercert (TB-54)

Produce one distance enclosure at a rational physical time. Replay takes
the **expected query** from the command line and one JSON certificate on
stdin. It recomputes the launch checks, reduction, residual and endpoints
without rerunning the root search.

From the repository root:

```sh
go test ./cmd/keplercert
go run ./cmd/keplercert -time 15339865081 -bits 13 |
  go run ./cmd/keplercert -check -time 15339865081 -bits 13
go run ./cmd/keplercert -time 15340227734 -bits 13 |
  go run ./cmd/keplercert -check -time 15340227734 -bits 13
```

| Time | Replayed BC distance | Residual upper bound |
| ---: | ---: | ---: |
| 15339865081 | `[33552889,33555975] / 2^25` | `2^-49` |
| 15340227734 | `[18872825,18875911] / 2^25` | `2^-49` |

Both fit the independent [Demo.jump](../../foundation/SurvivorExample.lean)
intervals. At `-bits 14` both requests fail: twice the tidal radius
alone exceeds `2^-14`. `-bits b` always refers to **full width**. A
nonzero exit supplies no certificate. The Go arithmetic is not kernel
checked; the physical implication used here is
[`Launch.certify`](../../foundation/Survivor.lean).

For the **same launch and dates**, `-cubic` uses
[`Cubic.certify`](../../foundation/CorrectedTide.lean) with the
[equal-mass specialization](../../foundation/CorrectedTideReplay.lean).
It requires `d≥8`. At `-bits 44` the results are:

| Time | Replayed BC distance | Residual upper bound |
| ---: | ---: | ---: |
| 15339865081 | `[72057594036807295,72057594036810575] / 2^56` | `2^-80` |
| 15340227734 | `[40532396646401682,40532396646404962] / 2^56` | `2^-80` |

```sh
go run ./cmd/keplercert -cubic -time 15339865081 -bits 44 |
  go run ./cmd/keplercert -check -cubic -time 15339865081 -bits 44
```

Both reject 45 bits because of the corrected tidal width. These are
precision comparisons; no runtime speedup is implied.

## Inputs

Numbers are decimal integers or `numerator/positive-denominator`.
The default `survivor` mode uses the following tagged family (G and all
masses one), with `-gap d` (default `4294967296`), `-speed s` (default
`6/5`), `-time t` required and `-bits b` defaulting to 10:

| Body | Position | Velocity |
| --- | --- | --- |
| A | `(d+2,0,0)` | `(5,0,0)` |
| B | `(-1/2,0,0)` | `(0,0,-s/2)` |
| C | `(1/2,0,0)` | `(0,0,s/2)` |

These are the pin's [sites and velocities](../../foundation/three-body-lean/ThreeBody/SpatialTidalExample.lean).
For [sample](../../foundation/three-body-lean/ThreeBody/SpatialTidalWitness.lean),
`(L,w,v,j)=(2,1,4,3/8)`, the minimum is `9/256` and
[`Box`](../../foundation/TidalBudget.lean) holds. Require `t≥0`, `d≥1`.
The outer speed is 5 with surplus `25−6/d ≥ 19`. The remaining
[launch margins](../../foundation/three-body-lean/ThreeBody/SpatialTidalBounds.lean)
are `s ≥ 3/8 + 3/(4d²)` and `(2−s²)d² > √2/2`, checked exactly.
With `K²=4−s²`, set `a=2/K²`, `ν=K³/2`, `p=0`, `q=1−K²/2`.

`-scalar` evaluates only the exact ellipse, allowing negative dates,
arbitrary rational `p,q` and positive rational `a,ν`. Both modes require
`p²+q² ≤ 9/16`. For example:

```sh
go run ./cmd/keplercert -scalar -p 3/5 -q -2/5 -a 3 -nu 2 -time -23/4 -bits 192
```

## Evidence and replay

The trial is `u = 2π·turns + x`, with `x = angle / 2^angle_bits`,
`|x| ≤ 4`. The returned interval is `[lo,hi] / 2^endpoint_bits`.
For `M=νt−p`, the producer picks a nearby whole turn and searches for
a correction of magnitude at most `3/4` to the reduced mean, using
safeguarded Newton steps and bisection. Replay works for **any** integer
turn count and trial passing the checks, even at a wrap. No sign decision
or nearest-turn assumption from the search enters the bound.

* Enclose the physical `M` directly by integer square root of scaled
  `M²=K⁶t²/4`; scalar `M` is rational. For `2π` use
  `32 atan(1/5) − 8 atan(1/239)` with outward-rounded alternating terms
  and a signed first-omitted-term bound. Subtract `turns·[2π]` with
  signed interval arithmetic.
* Enclose sine and cosine at `x` by outward fixed-point Taylor terms.
  Through degree `j−1` both remainders are at most `|x|^j/j!`.
  Recompute with 16 extra bits over proposal precision, including for
  argument reduction. Round up the absolute residual
  `ρ = |x − p cos x − q sin x − (M − 2π·turns)|` to the angle grid.
* The mean derivative is ≥ `1/4`, so the exact inverse is within `4ρ`
  of `u`. Require `4ρ ≤ 2^-b`. Enclose `a(1+p sin x−q cos x)` and
  expand both ends by `tidal_radius + 16ρ` for the physical case,
  where `tidal_radius = (8+55296t)/d²` by default or
  `(256+117504t)/d³` with `-cubic`. In scalar mode use `3aρ`
  instead, since the radius derivative has magnitude at most `3a/4`.
  Round outwards to dyadic endpoints and check the resulting full width.
  Replay compares all fields with the recomputed certificate.

## Cost and limits

Let `B,H` count launch/parameter and time bits. For positive remaining
width `S=2^-b−2·tidal_radius`, choose `w` from the bit lengths of its
reduced numerator and denominator so `2^-w ≤ S` with at most two extra
bits. At equality use `w=b` and require an exact fit. The endpoint grid
has `w+8` fractional bits; angle work `n` is `w+32` plus a magnitude
allowance for `a`. Reduction uses `P=n+h+O(log(n+h))` bits, with
`h` bounding `log₂(max(1,|M|))`. The angle precision alone is insufficient
for huge dates.

One proposal uses one reduction and at most `2n+8` trials. One check
uses another reduction and one sine/cosine pair. Production includes a
check; a separate replay pays for a fresh check and input processing.
Machin uses `O(P)` terms and each trig pair `O(n)` terms. With
`N=B+H+P`, intermediates have `O(N)` bits, including before rounding.
Using schoolbook quadratic arithmetic (including division and GCD),
a conservative bit-work allowance is `O((P+n²)N²)` for production and
`O((P+n)N²)` for replay, including rational setup, integer square root
and decimal conversion. Live numerical data and an honest certificate
each take `O(N)` bits, excluding runtime and allocator overhead.

This is a bounded search with arbitrary-precision integers, subject
to machine indices and available memory. Iteration or width failure
returns an error. The large-date regressions include `2^220` turns,
mixed coordinates, both sides of a wrap and an irrational frequency
with an enlarged gap. Enlarging the gap changes the launch; it does
not extend the fixed demo's tidal horizon.
