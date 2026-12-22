# R24-launch · A rational determining orbit

Version 1 · 22 December 2026 · TB-228 · [Register](../RESEARCH.md) ·
[Prior work](../PRIOR_WORK.md#tb-228--a-determining-spatial-orbit-from-rational-launch-data)

Can one certify an individual rational spatial launch for the polynomial
comparison problem, with no future data? [Duff, Ordinary §10](https://github.com/flyryan/three-body-lean/blob/8f22ebf4c4/albouy/problem3/ordinary/paper/source/Ordinary.tex#L505)
explains the obstacle: even a countable union of proper exceptional
families might contain every specified rational launch.

## One answer

Use gravity 1, masses 1, 2, 3, and the centered positions and velocities

```
(-1,-2,0)    (-10,-20,-15)
( 2,-2,0)    ( 20,-20,-15)
(-1, 2,0)    (-10, 20, 15)
```

The energy is 148343/60 and the angular momentum is (180,90,0).
Each distance exceeds 5(1+t)/2 for every nonnegative physical time.
Every polynomial equation on **any ordinary arc through this state**
holds on the whole centered spatial level with those constants.
This covers the two consecutive gaps and their rates, also with the
three distances and reciprocals. It is a statement about identities,
not topological density.

For dates s + rᵢ t, let both s and t vary subject to all observations
lying in the arc. For every nonempty finite list of distinct real rates,
any polynomial identity, even including s and t, holds for independent
states on that level and unrestricted s,t. One rate may be zero.
The same orbit works before choosing the list.

## Finite certificate

Write X,Y for consecutive gaps and U,V for their rates at launch.
For positive masses of sum M and positive G require d,a positive,
3GM < ad², three different squared lengths and (X × Y) · V ≠ 0.
On each of the three edges, including the sum edge, some position
component must exceed d and the corresponding rate exceed d+2a.
Number the coordinates from zero. Require U₀,V₁ > a and

```
(|U₁|+a)(|V₀|+a) < (U₀−a)(V₁−a)
Σᵢ (|Uᵢ|+a)² < (V₁−a)².
```

For d=5/2, a=3 the example has 18 < 75/4, squared lengths
9,25,16, triple product 360 and final tests 99 < 999, 1107 < 1369.
These conditions give an open set in all twelve relative coordinates
for fixed physical parameters and bounds. The level varies with the
state. Checking supplied rational data and bounds uses a fixed number
of rational operations and comparisons.

Before any first deviation of a in the six velocity components,
the sum edge loses at most 2at from free flight per component.
Thus distances exceed d(1+t). Each acceleration component of a
consecutive gap is bounded by 3GM/(d²(1+t)²). The integral to the
alleged first exit is strictly below a. Bounded time then gives a
compact set of states away from collisions, so continuation and
uniqueness give one ordinary motion containing the entire future ray.
The impulse after s ≥ 0 is at most a/(1+s), so gap velocities converge
and the gaps divided by t have the same limit. The two inequalities
on U,V keep a minor nonzero and the corresponding squared speeds
distinct throughout the limiting box.

This supplies the hypotheses of [Escape, Thm 1](https://github.com/flyryan/three-body-lean/blob/8f22ebf4c4/papers/escape/Statements.md).
The triple product excludes any fixed plane. The resulting orbit ideal
transfers to every arc through the launch, so [Several Dates, Thm B](https://github.com/flyryan/three-body-lean/tree/8f22ebf4c4/albouy/problem3/dates)
applies on each arc. See the [Lean proof and reproduction guide](https://github.com/stefan-ernst/three-body-lean/tree/7fce5343d65c5f7174e2cd41778d77c40e38f241/papers/escape/launch)
and [independent contracts](https://github.com/stefan-ernst/three-body-lean/blob/7fce5343d65c5f7174e2cd41778d77c40e38f241/papers/escape/launch/OutwardAudit.lean).

## Remaining obstruction

For each prescribed countable family of lists of distinct nonzero
rates, the possible exceptional fixed origins form a countable set.
It could contain zero. [R24](R24.md)'s specified-launch question
therefore still needs a proof about t and 2t **at launch origin**, or
an extra equation for those readings. The certificate tests a class of
algebraic prediction rules; it does not evaluate the state at a date.
