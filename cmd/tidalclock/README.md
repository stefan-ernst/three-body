# tidalclock · TB-126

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
