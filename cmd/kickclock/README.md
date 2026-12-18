# Three clocks for a vertical kick

`-kick` is the signed vertical speed of the middle mass **relative to**
the midpoint of the other two. The command generates the compensated
[launch and three rotations](../../research/R20a-kick.md), including
the fixed masses. Both inputs take integers or fractions `n/d` with
positive denominator. Require `0 < |kick| ≤ 2⁻²⁰` and
`|time|·kick² ≤ 14`.

At the one-radian lag (`kick=2⁻³⁰`, `time=14·2⁶⁰`), run from the root:

```sh
go run ./cmd/kickclock -kick 1/1073741824 -time 16140901064495857664 |
  go run ./cmd/kickclock -check -kick 1/1073741824 -time 16140901064495857664
```

Omit the pipe and second command to see the prediction. `TB1S Kick.1`
is followed by time, precision `p`, nine positions then nine velocities
(body order, xyz), and the exact `TB1L` launch. The joint Euclidean
radius is `2⁻ᵖ`, here `2⁻⁵¹`. Negative dates work directly.

`-check` compares the entire line with exact integer replay. The
[Lean estimates](../../ThreeBody/KickClock.lean) use local differential
bounds. The Newtonian derivation, arithmetic accuracy and bit costs
are proved on paper. The rounded join table is optional in the proof;
the program keeps just the current rotation for each calculation.

## Two independent actions

Use `-split x,y,z,v` instead of `-kick` for [Split.1](../../research/R20a-split.md).
The four rational entries are radius minus one, radial speed, relative
vertical position and relative vertical speed. The clockwise tangential
speed is `1/(1+x)`. Let `e` be the maximum absolute input entry.
Require `0<e≤2⁻⁸⁰`, `|time|·e²≤14`. Both oscillators may start at
arbitrary phase. The joint radius is `2^(62−2⌊log₂(1/e)⌋)`.

For opposite radial and axial speeds of magnitude `2⁻⁸⁰`, this returns
radius `2⁻⁹⁸` at the positive horizon:

```sh
launch=0,1/1208925819614629174706176,0,-1/1208925819614629174706176
date=20461022922632640854851587658027962275183055601664
go run ./cmd/kickclock -split "$launch" -time "$date" |
  go run ./cmd/kickclock -check -split "$launch" -time "$date"
```

Replay uses the same format with tag `Split.1`. The [two action
estimates and midpoint rule](../../ThreeBody/SplitClock.lean) are
checked in Lean; the force estimates and Cartesian error are on paper.
