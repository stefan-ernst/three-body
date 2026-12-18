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
