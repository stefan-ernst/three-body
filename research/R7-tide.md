# R7-tide · Which point on the binary after the third body departs?

Version 1 · TB-126 · [Register](../RESEARCH.md) · [Comparison](../PRIOR_WORK.md#tb-126--a-resolved-tidal-phase-from-finite-separation)

**Question.** Can a finite launch determine an order-one change in
physical phase across many revolutions, with vanishing absolute error
even on the escaping body? [R7](R7.md) treats much broader fixed launches
by encoding a turn history. Here we ask for a formula without that history.

**Yes on the following spatial family (paper).** The evaluator needs
one rotation, one logarithm and rational arithmetic. It integrates no
trajectory and fits no parameters. [Lean](../ThreeBody/TidalClock.lean)
checks the scalar phase estimate from differential inequalities;
the Newtonian estimates supplying them and the outer calculation below
are paper proofs. The [program](../cmd/tidalclock) replays the formula
in rational arithmetic.

## 1. Inputs and output

Take `G=1`, masses `(1/2,1/2,1)`. Write `x=q₁−q₂`, `Y=q₃−(q₁+q₂)/2`.
Let `e,v` be any orthonormal pair in three dimensions, `n` any unit vector.
Use

```
x(0)=e,   x'(0)=v,   Y(0)=Rn,   Y'(0)=wn,   R≥2²⁰,  1≤w≤2.
```

Allow arbitrary center position and velocity. For a negative query
reverse all velocities before this test, use `t=|T|`, then reverse
output velocities. For either sign, the chosen ray is ordinary forever.
Let `P` project onto `span(e,v)`, `k=e×v`, `Jx=k×x`, and set

```
g₀ = (n·e)² − (n·v)²
φ  = (1 + 9g₀/(4R³)) t
X  = e cos φ + v sin φ,                       U = JX
V  = w − 2/(wR) − 2/(w³R²) − 4/(w⁵R³)
I  = (Pn + (1 − 5|Pn|²/2)n)/(4wR³)
W  = V n + I
Z  = (R + 2 log(1 + Vt/R)/V²)n + t W.
```

For `0≤t≤R³` replace `(x,x',Y,Y')` by `(X,U,Z,W)`. With exact
center `C=C₀+tC'₀`, return `C−Z/2±X/2, C+Z/2` and the same combinations
of `C'₀,W,U` for velocities. The **joint Euclidean error in all 18
entries is ≤2048/R** before arithmetic rounding. The displayed velocity
is a separate approximation, not the derivative of the displayed position.

For example take standard `e,v` and `n=(4/5,0,3/5)`, `w=1`, `t=R³`.
Then `φ−t=36/25` exactly. Relative to the *same* isolated inner launch
the unit vectors differ by `2 sin(18/25)>1.3` (use `sin y≥y−y³/6`).
The true inner position difference exceeds `1.29` by §3. Even the
outer position correction transverse to `n` has size `3/25` by §4.
This triangle changes shape: one edge stays near one, two diverge.
The projected angle increases through `R³/(2π)+O(1)` turns.

## 2. Uniform bounds from launch

All norms here are Euclidean or induced multilinear norms. Put
`r=|x|`, `u=x'`, `f(y)=y/|y|³`. The equations are exactly

```
u' = −x/r³ + F,      F = f(Y−x/2) − f(Y+x/2)
Y'' = −f(Y−x/2) − f(Y+x/2).
```

Let `s=R+wt`. For estimates only let `λ''=−2/λ²`, `λ(0)=R`,
`λ'(0)=w`. Energy gives `λ'=√(c²+4/λ)` with `c=√(w²−4/R)`,
so `0.99s≤R+ct≤λ≤s`, `s−λ≤3t/R`. Put `D=Y−λn`.
Bootstrap `0.99≤r≤1.01`, `|u|≤1.01`, `|D|≤100t/R³`.
Throughout each force expansion the argument has length at least
`0.98s`. Here `|Df|≤3/s³`, `|D²f|≤27/s⁴`, `|D³f|≤230/s⁵`:
differentiating gives coefficients bounded in sum by `2,24,204`
respectively before the radius factors (for the first use eigenvalues).
Thus `|F|≤4/s³` and by symmetric Taylor expansion

```
|D''| ≤ 6|D|/s³ + 8/s⁴.
```

Use `∫₀^∞ s^(-j) dt = R^(1−j)/(w(j−1))` for `j>1`. Integration
gives `|D'|≤(8/3+600/R)/R³≤3/R³`, `|D|≤3t/R³`.

Let `H=x×u`, `L=u×H−x/r`, `d=x·u`. Since `H'=x×F` and
`L'=F×H+u×(x×F)`, we get `|H−k|≤3/R²`, `|L|≤5/R²`.
Use `r=|H|²/(1+L·x/r)`, `d=−r L·u`, `r²u=H×x+dx` to obtain

```
|r−1|≤12/R²,    |d|≤6/R²,    |k·x|≤4/R²,    |u−Jx|≤36/R².
```

These strictly improve the bootstrap (for `D` at zero use `D'(0)=0`).
On every finite interval the velocities and positions stay bounded
and the gaps stay positive. Ordinary continuation proves the ray claim.

## 3. The launch term in the clock

Put `a=n·x`, `b=n·Jx`, `B=ab`, `g=a²−b²`, `h=k·H`, `p=λ⁻³`.
Expansion about `Y` then replacement by `λn` gives

```
|F − p(3an−x)| ≤ 11/s⁵ + 83/(R³s³)
|h' − 3pB| ≤ 12/s⁵ + 84/(R³s³).
```

Indeed the odd Taylor remainder costs `230r³/(24s⁵)`, and moving
the derivative costs `27r|D|/s⁴`. Since `J²x=−Px`, we have
`|a'−b|≤36/R²`, `|b'+a|≤40/R²`, hence `|g'−4B|≤155/R²`,
`|B'+g|≤78/R²`. Both `|g|,|B|≤1.03`. The essential cancellation is

```
(h − 3(pg+p'B)/4)' =
     h' − 3pB − 3[p(g'−4B) + p'(B'+g) + p''B]/4.
```

Thus the corrected momentum changes by at most `M=80/R⁴`.
Indeed take `E(0)=0`, `E'` the sum of the absolute terms on the
right (keeping `h'−3pB` together). Use `p≤1.04/s³`, `|p'|≤7/s⁴`,
`|p''|≤52/s⁵`. This also bounds `E(t)` by `M` at every earlier date.

Let `θ` be the continuous polar angle of `Px` from `e` towards `v`,
starting at zero. With `z=k·x`, `ρ=|Px|`, `θ'=h/ρ²` and
`d'=|u|²−1/r+x·F`, direct expansion yields

```
r²(θ'−1+3(h−1)−2d'+2x·F)
 = h z²/ρ² − (r−1)² + 3(h−1)(r²−1) − 2|H−k|² − 2d².
```

Therefore `|θ'−1+3(h−1)−2d'|≤600/R⁴+9/s³`. Let `A(0)=0`,
`A'` equal this absolute defect plus `9(|pg|+|p'B|)/4`.
Then `A(t)≤600t/R⁴+8/R²`. Integrating the corrected angle and using
the momentum estimate, [TidalClock.phase](../ThreeBody/TidalClock.lean)
gives

```
|θ−φ| ≤ 2|d| + A(t) + (3M + 9|p'(0)B(0)|/4)t ≤ 900/R.
```

In particular the `p(0)g(0)` term cannot be discarded along with
the oscillations. By §2 and the unit circle chord bound both
`|x−X|, |u−U|≤901/R`. Also `θ'>0`.

## 4. The outer impulse and the logarithm

Write `Q(x)=3(2a x+(r²−5a²)n)/4`. Taylor expansion gives

```
|D'' − Q(x)/s⁴| ≤ 18/(R³s²) + 11/s⁵ + 240/(Rs⁴).
```

Indeed `Q/s⁴=−D²f(sn)[x,x]/4`. The three charges are for
`−2(f(Y)−f(λn))`, third derivatives at offsets `±x/2`, and moving
the quadratic coefficient over `|Y−sn|≤4s/R`.
The integrated cost is below `102/R⁴`.

For `K=a Jx + b x`, `|K|≤3`, differentiate to get
`|K'−2(b Jx−a x)|≤155/R²` using §2 (`|Ju+x|≤40/R²`). Also
`a x+b Jx=(xxᵀ+(Jx)(Jx)ᵀ)n` differs from `Pn` by at most
`40/R²`: the plane block is `ρ²P`, the two cross terms cost
`2ρ|z|`, the last `z²`. Thus `a x=Pn/2−K'/4` up to `60/R²`;
dot with `n` for `a²`. Consequently

```
Q(x) = Q₀ + [3(−2K+5(n·K)n)/16]' + error,
Q₀ = 3(Pn+(1−5|Pn|²/2)n)/4,      |error|≤400/R².
```

Against the decreasing weight `s⁻⁴` the derivative costs at most
`8/R⁴` on any initial interval by parts. Hence
`|D'−∫₀ᵗ Q₀/s⁴|≤111/R⁴`. Replacing this integral by its infinite
value `I` costs at most `1/s³` since `|Q₀|≤3`. Integrating once more,
`|D−tI|≤111t/R⁴+1/R²`. This controls absolute, not relative, position.

Finally put `l=R+ct`. From the square root formula
`0≤λ'−c≤2/(cλ)` and `|λ'−c−2/(cλ)|≤2/(c³λ²)`.
Thus `λ−l≤2 log(l/R)/c²`. Replacing `λ` by `l` in `2/(cλ)`
and integrating costs at most `4/(c⁴R)` since
`∫₁^∞ log(y)/y² dy=1`. Therefore

```
|λ − l − 2 log(l/R)/c²| ≤ 7/R.
```

Taylor's theorem on `√(1−y)` for `0≤y≤4/R` gives `|c−V|≤12/R⁴`
(fourth coefficient in absolute value at most `0.04`).
On `[0.99,2]` the derivative in speed of `2 log(1+vt/R)/v²`
has magnitude at most `10t/R` by `log(1+y)≤y`.
It follows `|Y−Z|≤140/R`, `|Y'−W|≤4/R`. For each position or
velocity triple the squared joint error is exactly half the squared
inner error plus three quarters the squared outer error. This proves §1.

## 5. Arithmetic and cost

[Tide.1](../cmd/tidalclock) accepts exact rational Cartesian launches
with **rational** `R` (square test on reduced numerator and denominator)
and a rational date. Cauchy equality with positive dot product checks
the departure direction exactly. Put `B=⌊log₂ R⌋+1≥21`. The output
radius is `2^(13−B)`. In addition to the paper bound, charge the
following arithmetic errors:

* For the rotation, take `m=8B+16`, `δ=2^(−2m)`. Start with `1+iφ/2^m`
  floored componentwise to mesh `δ` and square `m` times, flooring
  after each square. Against the exact unit roots the complex errors
  satisfy `e₀≤(φ²/2+1)δ` by the integral Taylor remainder and
  `e_{j+1}≤2e_j+e_j²+2δ`. Put `a=(φ²/2+3)δ`.
  Then `e_j≤2·2^j a`: after dividing by `2^j`, the initial error plus
  rounding costs at most `a`, and, inductively, the quadratic terms
  cost at most `2·2^m a²`. Here `2^m a<2^(−B−4)` since `|φ|≤2^(3B+1)`.
  Thus both vector errors are below `1/R`. The same squarings work
  irrespective of proximity to a multiple of `2π`.
* Write the log argument as `2^k u`, `1≤u<2`, `k≤2B+1`. For `u`
  and `2` use `2∑ z^(2j+1)/(2j+1)`, `z=(u−1)/(u+1)≤1/3`,
  with `N=B+10` terms. The tail is below `3·3^(−2N−1)`.
  Flooring each new odd power to mesh `2^(−3B)` costs at most
  `9/8` mesh units cumulatively per power by contraction by `1/9`.
  Including the quotient floors and factor two costs at most `5N`
  mesh units per series. Even after multiplication by `k+1` the
  combined error is below `1/R`. The position multiplier `2/V²<3`.
* The final floor on each entry costs less than `2^(−B−8)`. By the
  joint norm identity and triangle inequality the total is below
  `2053/R ≤ 2^(13−B)`.

Let `L` be the bit length of the entire query. All tests and the
rational vector formula use a fixed number of operations. There
are `m` complex squares and `2N` log terms. The floors keep every
operand at `O(L)` bits, including the exact products with the original
log argument, center drift and the grids themselves. With schoolbook
arithmetic and ordinary Euclidean reduction this admits a conservative
`O(L⁴)` bit time and `O(L)` working space implementation (allow
`O(L³)` per reduced rational operation). Replay recalculates the same
answer and compares its canonical encoding. No failed searches,
supplied orbital elements or preprocessing tables. Wrong geometry
is rejected before series evaluation. This is an algorithmic bound,
not a verified complexity theorem about Go or its allocator. The CLI
inherits the finite `TB1L` parser limits; the asymptotic statement
uses the same arithmetic with unbounded input lengths.

At `R=2^j, t=2^(3j)` in §1, `L=O(j)` while even one visit per inner
turn would require `Ω(2^(3j))` visits. At `j=20` the program uses
184 squarings and 62 log terms per evaluation including the reduction
to `log 2`; replay costs the same. This comparison counts visits,
not a lower bound on other direct methods. [The checks](../cmd/tidalclock/main_test.go)
exercise the oblique shift, outer impulse, reversal and rejection.
They test the formula, not its physical proof.

## 6. What can transfer?

The reusable question for [TB-1](../ACTIVE.md) is whether a fast action
can be corrected by local functions of state **before** bounding its
drift. For a date `T`, the [scalar contract](../scripts/contracts/TidalClock.lean)
charges `T` times total residual spin variation, but only the integral
of the direct clock defect and the endpoint radial momentum. The
initial value of the correction determines the secular shift. The
outer impulse needs the same separation of a constant part from a
bounded derivative. Neither step assumes the fast phase is close to
its unperturbed value.

Here the weights decay along one outgoing leg. For a returning third
body, the absolute integrals need not be small and the mean impulse
need not be constant. The first missing implication is a launch
construction controlling the **signed accumulated drift and its time
integral** through many returns without listing their phases. Even
in escape, this result varies the launch with the horizon; it gives
neither arbitrarily high precision at fixed `R` nor an all-time
formula at one fixed launch. For full Lean verification the first
missing step is the bootstrap in §2, followed by the force and
moment estimates, outer comparison and arithmetic.
