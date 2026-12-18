# tidalclock · direct prediction for a hierarchical triple

## One fixed launch at every date (TB-136)

`-lock k` selects the [R7-lock](../../research/R7-lock.md) family.
Choose an integer `k≥524288`. The masses are `(1/2,1/2,1)`, the center
and boost vanish, and the two Jacobi positions are `(1,0,0)` and
`(2k²,0,0)`. The tag also fixes the two perpendicular velocities by
the convergent series in §1. They need not be rational. This is a
different launch from `-bound`, even for the same initial positions.
Use `-time 0` to read the launch to the requested precision.

```sh
k=340282366920938463463374607431768211456
date=$(python3 -c 'print(2**2048)')
go run ./cmd/tidalclock -lock "$k" -time "$date" -p 68 |
  go run ./cmd/tidalclock -lock "$k" -time "$date" -p 68 -check
```

`R7-lock.1` records `k`, the signed rational date, `p`, then nine
positions and nine velocities in body order. The paper joint radius
is `2^(−p)`; the CLI accepts `0≤p≤2^24`. Replay recomputes the series
and compares the entire record. `-check` does not invoke Lean.
At the same `k=2^128`, try `2^771`: removing the third body while
keeping the actual inner launch changes the relative position by
more than `1.16`. Both frequencies are recovered afresh for each
query, with no supplied period or stored orbit.

## Moving orbital planes and eccentricity (TB-133)

`-spatial k` evaluates the [R7-spatial](../../research/R7-spatial.md)
formula for masses `(1/2,1/2,1)`, semimajor axes `1` and `R=2k²`
and rational normalized outer angular momentum length. The program
uses exact rational coefficients of one slow-time Taylor polynomial,
then translates the two Kepler phases. The launch below has both
eccentricities `3/5`, mutual inclination cosine `2/3`, `R=2³¹`,
and `T=R³/1024`.

```sh
launch='TB1L G1 0 1/2 1/2 1 1/5 0 0 -1/5 0 0 8589934592/15 4294967296/15 -8589934592/15 0 1 0 0 -1 0 -1/24576 1/24576 -1/49152'
go run ./cmd/tidalclock -spatial 32768 -launch "$launch" -time 9671406556917033397649408 -order 10
```

Output: nine rational position entries and nine velocity entries, in
body order. **Estimate only.** There is no certified radius or `-check`
mode for this branch. It accepts signed `|T|≤R³` and degrees 1–64,
and rejects a Kepler correction outside the `4/5` contraction cap.
The local polynomial may be inadequate even inside those limits.
The asymptotic theorem has additional compactness hypotheses and
uses a disk transformation for longer slow times.

## Bound outer returns (TB-129)

`-bound` evaluates [R7-return](../../research/R7-return.md). Both
Jacobi orbits start circular in the same plane and direction. The
outer velocity relative to the inner midpoint must be `√(2/R) Jn`,
where `n` is the launch direction from that midpoint and `J` is a
quarter turn from the inner relative position to its velocity.
Require rational `R≥2^101`, `|T|≤R³`. The common mass, frame and
record conventions are below. `TB1S Return.1` uses
`p=⌊log₂ R⌋−92` for the joint Euclidean radius `2^−p`.

Example: at `R=2^101`, `T=2^303`, the predicted inner shift is
`5/4` radians and the joint radius is `1/512`.

```sh
launch='TB1L G1 0 1/2 1/2 1 1/2 0 0 -1/2 0 0 2535301200456458802993406410752 0 0 0 1/2 0 0 -1/2 0 0 1/1125899906842624 0'
date=16296287810675888690147565507275025288411747149327490005089123594835050398106693649467179008
go run ./cmd/tidalclock -bound -launch "$launch" -time "$date" |
  go run ./cmd/tidalclock -bound -check -launch "$launch" -time "$date"
```

The [Lean reductions](../../ThreeBody/ReturningClock.lean) check the
mode, spin and angle calculations from explicit hypotheses. The full
physical error proof and bit analysis are on paper.

## Radial departure (TB-126)

Predict all three positions and velocities from one rational launch and
a physical date. Example: `R=2²⁰`, `t=R³`, departure direction
`(4/5,0,3/5)`. Omitting the third body misses the relative inner
position by more than 1.29. The returned **joint radius is 1/256**.

```sh
launch='TB1L G1 0 1/2 1/2 1 1/2 0 0 -1/2 0 0 4194304/5 0 3145728/5 0 1/2 0 0 -1/2 0 4/5 0 3/5'
go run ./cmd/tidalclock -launch "$launch" -time 1152921504606846976 |
  go run ./cmd/tidalclock -check -launch "$launch" -time 1152921504606846976
```

Omit the pipe and second command to see `TB1S Tide.1 T p`, then nine
positions and nine velocities in body order, then the original launch.
Each triple is Cartesian. All entries are exact rationals. The replay
compares the full line (including newline) against recomputation from
the expected query. It uses the same evaluator.

The `TB1L G1 0` fields are masses, positions, velocities, in canonical
integer or reduced `n/d` form. The shared parser caps the launch at
4096 bytes and each field at 160 bytes. Require masses `(1/2,1/2,1)`,
orthonormal relative inner position and velocity, and a third body at
rational distance `R≥2²⁰` from the inner midpoint, departing radially
relative to it at speed in `[1,2]`. For negative dates apply the
departure test after reversing velocities. Require `|T|≤R³`.
The joint Euclidean radius is `2^−p`, `p=⌊log₂ R⌋−12`.

[R7-tide](../../research/R7-tide.md) derives the physical and rounding
bounds. [Lean](../../ThreeBody/TidalClock.lean) checks the phase step
given scalar inequalities. The remaining estimates are paper proofs;
Go replay is not a Lean proof of Newtonian motion.
