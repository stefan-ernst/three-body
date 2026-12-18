# R7-return · Two clocks through repeated outer returns

Version 1 · TB-129 · [Register](../RESEARCH.md) · [Prior work](../PRIOR_WORK.md#tb-129--two-physical-clocks-through-repeated-outer-returns)

**Question.** [R7-tide](R7-tide.md) skips the revolutions of a binary
while the perturbing mass departs. What replaces decay if that mass
keeps coming back? In particular, can we resolve the resulting phase
at a physical date, including the *absolute* position of the outer body?

**Result (paper).** For coplanar circular Jacobi launches as below,
two rotations give joint error `≤2^90/R` through `|T|≤R³`. Neither
period is supplied or fitted. There are order `R^(3/2)` outer and
`R³` inner turns at the horizon. The launch varies with `R`. We prove
confinement on this interval, not permanent stability. These are
repeated revolutions at large separation, not close encounters.

[Lean](../ThreeBody/ReturningClock.lean) proves the oscillatory
estimate, spin recovery, radial identity and phase reduction from scalar hypotheses.
[Independent contracts stress the inputs](../scripts/contracts/TidalClock.lean).
The Newtonian estimates supplying them, numerical constants and bit
costs are paper arguments. [Run and replay](../cmd/tidalclock/README.md).

## 1. Launch and formula

Take `G=1`, masses `(1/2,1/2,1)`, `x=q₁−q₂`, `Y=q₃−(q₁+q₂)/2`.
In any oriented plane let `J` be the positive quarter turn and `e,n`
any two unit directions, not necessarily distinct. Require

```
x(0)=e,    x'(0)=Je,    Y(0)=Rn,    Y'(0)=√(2/R) Jn,    R≥2^101.
```

The center `c` and its velocity are arbitrary; use `c(T)=c(0)+Tc'(0)`.
Write `ε=1/R`, `ν=√(2ε³)`, `C₀=2(e·n)²−1`. With `Rot` the plane
rotation in radians, compute

```
φ = [1 + (9C₀/4 − 1) ε³] T,       X = Rot(φ)e,
ψ = ν [1 + 3ε²/8] T,              Z = R Rot(ψ)n.
```

Return `c−Z/2±X/2, c+Z/2`; for velocities replace `c,X,Z` by
`c',JX,νJZ`. This is a separate velocity approximation. Prove the
positive-time statement; for negative time reverse velocities and
orientation, then undo velocity reversal. The centered configuration
remains in the plane by reflection and uniqueness.

For `n=e`, `T=R³`, the phase shift from the same isolated binary is
`5/4` radians in the formula. The true relative position misses that
isolated answer by more than `1.16`, since `2 sin(5/8)>1.17` and the
error below is smaller than `0.01`. The outer phase shift is only
`3√2/(8√R)`, but ignoring it costs order `√R` in position. Both
corrections matter. The relative angle sweeps through many turns,
so the triangle changes shape.

## 2. Two Kepler units

Use physical time `t` for `x`, and `τ=νt` for `y=Y/R`. In this
section a dot on each vector denotes differentiation in its **own**
time. Put `r=|x|`, `ρ=|y|`, and let `θ,η` be continuous angles of
`x,y` in the plane. Write `Δ=θ−η`, `C=cos(2Δ)`, `S=sin(2Δ)/2`.
The letters `h,H` denote the signed specific momenta `x×ẋ,y×ẏ`,
`d,D` the radial moments `x·ẋ,y·ẏ`, and `l,L` the magnitudes of the
Kepler eccentricity vectors in the respective units. Both spins
start at one, all four other scalars at zero.

For `f(y)=y/|y|³` the normalized equations are

```
ẍ = −f(x)+F,   F = ε²[f(y−εx/2)−f(y+εx/2)],
ÿ = −f(y)+G,   G = f(y)−[f(y−εx/2)+f(y+εx/2)]/2.
```

Bootstrap on `0≤t≤ε⁻³` the three inequalities

```
|h−1|≤4ε³,           l≤2^40 ε²,           L≤8ε².                 (1)
```

Conservation of angular momentum gives `H−1=−√(ε/8)(h−1)`.
For either pair, the eccentricity vector is `A=−ihẋ−x/r` in complex
notation (`J=i`); hence `|h²/r−1|≤l`, `|hd/r|≤l`. Substitution gives

```
|r−1|≤1.01l+9ε³,   |d|≤1.01l,    |θ'−1|≤3l+25ε³,
|ρ−1|≤9ε²,         |D|≤9ε²,      |η'/ν−1|≤20ε².               (2)
```

Here and below a prime means physical time. In particular the radii
lie in `[0.999,1.001]`. Rates are `θ'=h/r²`, `η'=νH/ρ²`.

In each radial and positive tangential frame the forces satisfy

```
F/ε³ = (r/ρ³) (1/2 + 3C/2, −3 sin(2Δ)/2) + error,
G/ε² = (r²/ρ⁴)(−3/16 − 9C/16, 3 sin(2Δ)/8) + error,             (3)
```

each error of norm at most `64ε²`. Indeed the leading terms before
projection are `−Df(y)x` and `−D²f(y)[x,x]/8`. For a tail check,
set `u=y/ρ`, `v=x/r`, `z=εr/(2ρ)`. The function
`(u+zv)(1+2z u·v+z²)^(-3/2)` is analytic on `|z|<1` and of norm
at most `3` on `|z|=1/4` since both quadratic roots have modulus one.
Cauchy's estimate and parity bound the two unscaled tails by
`6ε²ρ⁻²(4z)³/(1−4z)` and `3ρ⁻²(4z)⁴/(1−4z)` respectively.
The same estimate for exponent `−1/2` bounds the potential tail below.

## 3. Bounding the actual eccentricities

We do not substitute Kepler angles in (3). For either orbit, resolving
the perturbation into radial and tangential components `P,Q`, the
exact eccentricity derivative in its own time is

```
Ȧ = exp(iθ) [2h Q − i(h P + d Q)].
```

This follows by differentiating `−ihẋ−x/r`, using `ḣ=rQ`.
Let `B₁,B₂` be the two bracketed force pairs of (3) converted by
`(P,Q) ↦ 2Q−iP` and multiplied by `exp(iθ), exp(iη)` respectively.
Their Fourier modes `exp(i(kθ+jη))` have indices

```
inner: (1,0), (3,−2), (−1,2),     sum of coefficient norms ≤5;
outer: (0,1), (2,−1), (−2,3),     sum of coefficient norms ≤2.
```

In physical time the eccentricity derivatives differ from
`ε³ θ' B₁` and `ε² η' B₂` by at most

```
ε³ (16l + 512ε²),              ν ε² · 2^46 ε².                 (4)
```

For details, `|hr/ρ³−h/r²|≤3.1(|r−1|+|ρ−1|)` and
`|Hr²/ρ⁴−H/ρ²|≤3(|r−1|+|ρ−1|)` by differentiation on the radius
box. Multiply by at most `4,2`, respectively. The extra radial
moment terms cost at most `2l,10ε²`, the force remainders at most
`140ε²` in either bracket. This gives (4) by (2).

**Mode estimate.** For `Z=exp(i(kθ+jη))`, set `w=kθ'+jη'`.
Choose a primitive `−i a Z` for a predicted derivative `a q Z`.
The mismatch costs `|a| |q−w|`. If the sum of `|a|` is at most `M`
and the mismatch plus residual is bounded by `K|A|+b`, then

```
|A(t)| ≤ M + gronwallBound(M,K,KM+b,t)                         (5)
```

when `A(0)=0`. Subtract the primitives, apply Grönwall to the
remainder, then add them back. [ReturningClock.modes](../ThreeBody/ReturningClock.lean)
checks this for any finite list. No lower bound on a perturbed
frequency is needed.

For an inner coefficient `c`, take `a=ε³ c/(k+jν)`,
`q=(k+jν)θ'`. Then `M=10ε³` suffices. The rate mismatch summed
over the modes is at most `20ε³ |η'−νθ'|`, where
`|η'−νθ'|≤ν(3l+21ε²)`. Thus take `K=17ε³`, `b=513ε⁵`.
Using `Kt≤17` and `exp(17)<2^25`, (5) gives `l<2^36 ε²`.

For an outer coefficient `c`, take `a=ν ε² c/(k+jν)`,
`q=(k+jν)η'/ν`. The `(0,1)` coefficient has norm `3/16`
before scaling and **zero mismatch**. The other divisors have
magnitude above one, so `M=ε²` suffices. The mismatch costs at most
`4ν ε² |θ'−η'/ν|`. Thus `K=0`, `b=2^47 ν ε⁴` work by (1),(2),(4).
Since `νt≤√2 ε^(−3/2)`, (5) gives `L≤2ε²+bt<3ε²`.

## 4. Recovering spin without integrating torque

In four times the centered energy, the Kepler parts are
`(l²−1)/(2h²)` and `4ε(L²−1)/(2H²)`. The remaining potential is

```
U = −2ε (1/|y+εx/2| + 1/|y−εx/2| − 2/ρ)
  = −ε³ (1+3C) r²/(4ρ³) + error,        |error|≤200ε⁵.
```

The coefficient follows by expanding the same quadratic as in §2.
Since `|r²/ρ³−1|≤4(|r−1|+|ρ−1|)`, replacing the ratio by one costs
at most `2^44 ε⁵`. For either Kepler part before scaling,

```
|(l²−1)/(2h²) + 1/2 − (h−1)| ≤ l² + 2(h−1)²
```

by expansion near one. [ReturningClock.spin](../ThreeBody/ReturningClock.lean)
checks this quadratic bound for both spins at least `9/10` and
combines it with the potential defect and the two conservation laws.
Subtract launch energy, apply (1), then use
`4ε(H−1)=−ν(h−1)`. We obtain

```
|(1−ν)(h−1) − 3ε³(C−C₀)/4| ≤ 2^81 ε⁴,
|h−1 − 3ε³(C−C₀)/4| ≤ 2^82 ε⁴.                                (6)
```

The second line uses `ν|h−1|≤4νε³`. In particular `|h−1|<2ε³`,
closing (1) strictly along with §3. The solution cannot cease first
on this finite interval: (2) bounds both radii away from zero, the
two remaining distances are at least `Rρ−r/2`, and the velocities
are bounded by the eccentricity identities. Continuation and the
first-exit argument prove all estimates throughout the interval.

This is the step that replaces decay in [R7-tide](R7-tide.md).
Equation (6) is pointwise. There is no factor counting outer
revolutions in its error.

## 5. Two signed phase estimates

For either pair in its own time the exact radial identity is

```
r²(θ̇−1+3(h−1)−2ḋ+2x·F)
 = −(r−1)² + 3(h−1)(r²−1) − 2(h−1)² − 2d².
```

Use `r²ḋ=h²+d²−r+r²x·F`; see `ReturningClock.radial`.
The following table gives inputs to `ReturningClock.phase` with
`α` the angle, `m` the spin, `p` the radial moment, `s` the local
time and `B` the oscillatory primitive. All time-dependent functions
are read in that local time.

```
|m−1−a(C−C₀)| ≤ U,    |dα/ds−1+3(m−1)−2dp/ds+β+γC| ≤ V,
|dB/ds−C| ≤ W.

                    inner                              outer
s, α, p, B          t, θ, d, S                         τ, η, D, νS
a, β, γ             3ε³/4, ε³, 3ε³                     0, −3ε²/8, −9ε²/8
U, V, W             2^82 ε⁴, 2^85 ε⁴, 2ν               2ε^(7/2), 2^47 ε⁴, 2ν
```

Indeed (6) and conservation give the spin bounds. In the radial
identity the absolute right side divided by radius squared is at
most `2^84 ε⁴` inside and `512ε⁴` outside by (1),(2). In `2x·F`
and `2y·G`, (3) gives `β+γC` times the **same** factor `r²/ρ³`,
up to `130ε⁵,130ε⁴`, respectively. Finally `S'=(θ'−η')C`
and `|θ'−1|+|η'|≤2ν` by (1),(2). No assumption about the number
of returns enters these bounds.

Subtracting `2p−(3a+γ)B` from the angle and integrating yields

```
|α(s)−α(0)−(1−β+3aC₀)s|
 ≤ 2|p(s)| + |3a+γ| |B(s)−B(0)| + (3U+V+|3a+γ|W)s.
```

Thus `|θ(t)−θ(0)−φ|≤2^87 ε` and `|η(t)−η(0)−ψ|≤64ε²`.
For the latter use `2^47√ε≤1`, `τ≤√2 ε^(−3/2)`. The chord
inequality and (2) give `|x−X|≤2^88 ε`, `|Y−Z|≤80ε`.
The velocity formula `ẋ=i(A+x/r)/h` and its outer analogue give
the same bounds for physical velocities (outer factor `Rν<1`).
For positions and velocities separately the squared joint error is
half the squared inner error plus three quarters the squared outer
error. This proves the claimed `2^90/R` bound.

## 6. Construction, replay and scope

For rational launches the evaluator checks the inner frame, rational
radius and the outer unit direction's membership in the frame, then
checks equality in Cauchy–Schwarz against `Jn` with positive projection
and squared speed `2/R`. These are exact tests. They give rational
`ν=(Y'(0)·Jn)/R`. Rejection precedes the rotations.

For `B=⌊log₂ R⌋+1`, [the same squaring bound](R7-tide.md#5-arithmetic-and-cost)
with `m=8B+16` gives complex error `<2^(−2B−12)` for either angle
(`|φ|,|ψ|≤2^(3B+1)`, so `2·2^m a≤2^(6B+3−m)` in that proof).
Even the outer position after multiplication by `R` costs `<1/R`.
Floor each output to the `2^(−B−8)` grid. Including arithmetic the
joint radius is at most `2^(93−B)`. The deliberately large minimum
radius pays for the crude exponential in §3; it is not a physical
threshold.

For the full bit length `N` of the query, construction and exact
replay each take `2m` complex squares and a fixed number of rational
operations outside them. Operands have `O(N)` bits, including drift
and unreduced products. Schoolbook arithmetic with ordinary gcd gives
a conservative `O(N⁴)` bit cost and `O(N)` working space including
output. Replay compares the canonical line with recomputation. This
analysis includes launch checks; there is no search, fitted data or
intermediate state. It concerns the algorithm with unbounded inputs;
the Go parser has finite input limits and is not formally verified.

Take `R=2^(2j+1)`, aligned standard axes, `T=R³`, so the outer speed
is `2^(−j)`. Then `N=O(j)` while even one visit per outer revolution
costs `Ω(2^(3j))` visits. At `j=50` the program returns radius
`1/512` after 1664 squarings. [Regression checks](../cmd/tidalclock/main_test.go)
compare both signs against independent decimal argument reduction,
including the absolute outer position. They test the formula, not
the Newtonian estimates.

**What remains.** The physical objective is general prediction.
The reusable mechanism is algebraic recovery of an action from
conserved quantities and bounded shape variables, followed by
integration of only the mean and bounded derivatives. The eccentricity
estimate uses finitely many nonresonant modes at the required order;
it does not require a Diophantine hypothesis on all harmonics. At
nonvanishing eccentricity the quadratic shape energy can itself
change the mean at leading order. With inclination, angular momentum
is a vector and mutual tilt enters the spin relation. The next question
is whether a computable secular shape law can supply the missing
time integral including the moving plane. This result does not cover
arbitrary precision at one fixed launch or infinitely many returns
at fixed separation. To close the Lean chain one must still derive
the normalized equations and invariant bounds, force and mode
estimates, continuation, and physical readout including rounding.
