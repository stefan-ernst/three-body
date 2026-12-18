# R7-spatial · Restoring the orbital clocks when both planes move

Version 1 · TB-133 · [Register](../RESEARCH.md) · [Comparison](../PRIOR_WORK.md#tb-133--spatial-clocks-through-secular-change)

**Question.** Does the launch determine both fast phases at a physical
date even if the shape changes by a nonvanishing amount? Approximating
the outer orbit to small *relative* error can still miss its position
by more than the entire inner orbit.

**Result (paper).** For a spatial hierarchical family with arbitrary
positive masses, the endpoint is two Kepler translations of **one
slow Cartesian state**. Its generator is given below entirely by launch
data. The change of the outer plane is retained. Through any fixed
number of secular time units the joint absolute error is `O(R^(-1/2))`.
Even through `log log R` slow units the error tends to zero with
polynomial bit cost in the launch and date length. No list of
revolutions or approximate fast trajectory is used.

The result uses classical averaging. The parts to check beyond an
averaged shape prediction are the two different initial action
corrections, the resulting phase shear and the absolute length scale.
[Lean](../ThreeBody/SecularClock.lean) checks the shear, weighted
stability and nonradial estimates, not the entire physical theorem. The
[finite readout](../cmd/tidalclock/spatial.go) illustrates the generator;
it does not certify an error radius for a particular finite `R`.

## 1. Scope and units

Take `G=1`. Write `M=m₁+m₂`, `μ=m₁m₂/M`, and

```
γ=m₃/M,      b=m₃/μ,      c=√(1+γ),       κ=c/b,
R=outer osculating semimajor axis at launch,    d=R^(-1/2).
```

Use `x=q₁−q₂`, `Y=q₃−(m₁q₁+m₂q₂)/M`, and the normalized Cartesian
pairs

```
z₁=(x,u),   u=x'/√M,     z₂=(y,v),   y=d²Y,   v=Y'/(d√(M+m₃)).
```

Primes here denote physical derivatives. For a requested signed `T`
put `t=√M T`, `s=d⁶t`. For either pair `(r,w)` let

```
E=|w|²/2−1/|r|,     action=(−2E)^(-1/2),
momentum=r×w,       eccentricity vector=w×(r×w)−r/|r|.
```

Denote the two actions by `L,P`, momenta by `h,H`, inner eccentricity
vector by `e`, `G₂=|H|`, `N=H/G₂`. Thus `P₀=1`. Keep `P` variable
when differentiating. Subscript zero means launch evaluation.

Fix positive compact mass bounds. Assume `L₀` in a fixed compact
subinterval of `(0,∞)`, both energies negative, and for fixed `σ>0`

```
G₂₀ ≥ σ,                   |h₀·N₀| ≥ σ.                         (1)
```

All constants can depend on these bounds. There is no lower bound on
eccentricity or inclination. For all sufficiently large `R`, the
ordinary interval contains `|s|≤log log R`. Positions and velocities
are measured in the original units. The center and boost are free.
This is a family limit, not a prescribed all-time orbit at fixed `R`.

## 2. The formula

Let `K₁(φ),K₂(ψ)` be advances by **mean anomaly increments** on
the respective unit-gravity Kepler pairs. They are the `2π`-periodic
Hamiltonian actions of `L,P` under their individual canonical brackets:
`E=−1/(2L²)` gives Kepler velocity `L⁻³ X_L`. They extend smoothly
through circular and zero-inclination data. They are not rigid spatial
rotations for eccentric orbits.

Use the combined bracket ` { , }₁ + κd { , }₂`, where
`{f,g}=df X_g` and each separate bracket is canonical. Define

```
n=y/|y|,
U=−γ (3(x·n)²−|x|²)/(2|y|³),
B=L²(|h|² Id−hhᵀ)/2 + 5L⁴ eeᵀ/2,
A=−γ (3nᵀBn−tr B)/(2|y|³),
Q=−γ (tr B−3NᵀBN)/(4P³ G₂³).
```

Here `U` is the instantaneous quadrupole, `A` its inner average and
`Q` its double average. **Freeze only the quantities marked zero**:

```
F = (P/P₀)³ Q − 3(U₀−A₀)(L−L₀)/L₀ − 3 A₀(P−P₀)/P₀.             (2)
```

Take `Z(s)` to be the launch series in §5 for `dZ/ds=X_F(Z)`,
`Z(0)=z₀`. The answer in normalized variables is

```
K₁(t/L₀³) K₂(c d³ t/P₀³) Z(s).                                 (3)
```

Undo the two scales, use the exact center `C(T)=C(0)+TC'(0)` and
the inner center `D=C−m₃Y/(M+m₃)`. Return `D+m₂x/M, D−m₁x/M, D+Y`
and the same linear combinations of velocities. For `|s|≤S` fixed
the inner normalized error is `O(d²)` and the outer one `O(d³)`.
Multiplication by `R` leaves `O(d)` absolute error outside. At
`|s|≤log log R` the joint error is `O(d (log R)^C)` for a fixed `C`.

To check the averages, use eccentric anomaly `E₁` and periapsis axes
for the inner ellipse. Its two nonzero coordinates are
`L²(cos E₁−|e|, √(1−|e|²) sin E₁)`. The probability weight is
`(1−|e| cos E₁)dE₁/(2π)`, giving second moment `B`. For the outer
ellipse use true anomaly `f` with weight `|y|² df/(2π P³ G₂)`.
Then `1/|y|=(1+e₂ cos f)/G₂²`; the odd term integrates to zero
against `nnᵀ`. Thus the mean of `nnᵀ/|y|³` is
`(Id−NNᵀ)/(2P³G₂³)`. Continuity gives the circular limits.

## 3. Why both launch corrections matter

We give the averaging argument including the powers used below.
Dividing the centered Jacobi energy by `μM` and using `t` as clock
gives the combined bracket above: the kinetic terms have coefficients
`1,b d²`, and `dy/dt=c d³ v`. On compact products of bound nonradial
ellipses, saturated by both Kepler actions, the Hamiltonian is

```
H₀ + d⁶ U + O(d⁸),      H₀=−1/(2L²)−b d²/(2P²).                (4)
```

Indeed the outer attractions have displacements `−m₂x/M,+m₁x/M`
from `Y`. The dipoles cancel; the mass-weighted second coefficient
is `μ`. The next term need not vanish for unequal masses. The expansion
is analytic in `d` on an open neighborhood of the compact set, with
bounded derivatives of each fixed order. Use slightly nested such
neighborhoods in the following finite construction.

Write `Dᵢ` for differentiation along `Kᵢ`, `⟨·⟩ᵢ` for its average,
and `Sᵢ` for the integral over `[0,2π]` with weight `(a−π)/(2π)`
along that same action. Integration by parts gives
`DᵢSᵢV=V−⟨V⟩ᵢ`. These are the periodic primitives in the
[prior comparison](../PRIOR_WORK.md#tb-133--spatial-clocks-through-secular-change).
All transformations below map new coordinates to old by unit
Hamiltonian flow. The change of `H₀` to first order in a generator
`χ` is `−L⁻³D₁χ−c d³P⁻³D₂χ`.

1. For powers `m=6,…,15`, take the current coefficient `V_m` and
   generator `d^m L³ S₁V_m`. This removes just its inner oscillation
   at that order. The other frequency costs three additional powers.
   The remaining coefficients below order 16 are now inner invariant.
2. In the same increasing order use `d^(m−3) P³ S₂V_m/c` on these
   current coefficients. Each generator commutes with `L` exactly.
   It changes the coefficient of order `m` to its outer average.
   Brackets against perturbations of order at least six cost at
   least `m+3`; repeated brackets against `H₀` start with order `m`
   and then gain at least three. No order seven is generated in
   either pass.

These are finitely many transformations of analytic fields tending to
zero, with bracket coefficients bounded as `d→0`; Taylor expansion
with a uniform remainder on the smaller neighborhoods justifies the
order accounting, including first derivatives. The result is

```
H₀ + d⁶ Q + d⁸ B_d + d^16 J_d,
```

where `B_d` commutes with both actions and `B_d,J_d` have uniformly
bounded derivatives. The full coordinate change and inverse cost
`O(d³)` on the inner pair and `O(d⁴)` on the outer pair, since outer
Hamiltonian velocities have the extra factor `κd`. We use the maps
only in the proof. No Fourier cutoff or arithmetic condition on the
frequency ratio is needed.

Let bars denote transformed launch coordinates. The inverse maps
change an action by **plus** the corresponding angle derivative of
the generator, with the extra `κd` outside. Only the first inner
generator contributes at order six to `L`; no outer generator
changes `L`. For `P` the inner generators cost at most order `d⁷`,
and the first outer generator contributes at order four. Thus

```
L̄₀ = L₀ + d⁶ L₀³ (U₀−A₀) + O(d⁸),
P̄₀ = P₀ + d⁴ P₀³ (A₀−Q₀)/b + O(d⁶).                          (5)
```

In particular, replacing both mean actions by their osculating
values on the grounds that the change of variables is small would
miss an order-one inner angle and an order-`d` outer angle.

## 4. Phase shear, moving planes and ordinary continuation

Only `J_d` can drift the transformed actions. In `t` units their
derivatives are `O(d^16),O(d^17)`. Until first exit, let `Φ,Ψ` be
the integrals from zero of `L̄⁻³,c d³ P̄⁻³`. By (5),

```
Φ = t/L₀³ − 3s (U₀−A₀)/L₀      + O(d² (1+|s|)²),
Ψ = c d³ t/P₀³ − 3κd s (A₀−Q₀)/P₀ + O(d³ (1+|s|)²).           (6)
```

For example, for fractional action error `z`, leading launch change
`a`, initial residual `A` and drift rate `D`, the error against
`ω(1−3a)t` is bounded by

```
|ωt| [3(A+D|t|)+96(|a|+A+D|t|)²]
```

when `|a|+A+D|t|≤1/2`. This is
[SecularClock.action](../ThreeBody/SecularClock.lean), applied with
time reversal for the negative sign. Only the *leading* launch changes
are used by the evaluator.

Remove `K₁(Φ)K₂(Ψ)` from the transformed physical solution. Along
this one curve the phase derivatives cancel the entire `H₀` field.
The invariant perturbations are equivariant under the rotations.
The pullback of the remainder has bounded derivatives of the rotation
maps at **fixed angles** by periodicity; no differentiated time-of-flight
map occurs. In slow time the remaining equation is `X_Q` plus defects
`O(d²),O(d³)` in the two blocks. Initial differences from launch are
`O(d³),O(d⁴)`. Compare to `X_Q` from the original launch in the norm

```
max(‖inner error‖, ‖outer error‖/d).
```

The outer field has Lipschitz constant `O(d)` in *both* arguments,
so [SecularClock.recoil](../ThreeBody/SecularClock.lean) bounds
this norm by `O(d² exp(C|s|))`. This weighting matters: losing one
power in the outer block would leave a nonvanishing physical error.

Since `Q,L,P` commute, the linear-in-`s` corrections in (6) add the
Hamiltonians `−3(U₀−A₀)L/L₀` and `−3(A₀−Q₀)P/P₀` to `Q` in slow
time. Along that flow `Q=Q₀`, `P=P₀`, `L=L₀`. On this level the
differential of `(P/P₀)³ Q` is `dQ + 3Q₀ dP/P₀`. This proves exactly
the replacement by (2), including the sign of the outer correction.
In particular `P³Q` depends on the outer state only through `H`.
The remaining outer change is rotation of the ellipse, not a frozen
outer frame. Applying the periodic maps, restoring the small inverse
transformation errors and using (6) gives the claimed bounds.

To justify the compact sets used here, the `Q` and `F` motions both
conserve `L,P,G₂` and the vector `H+κd h`. For `G₂` use that rotations
about `H` leave the given Hamiltonians invariant; the vector identity
is simultaneous rotational symmetry with the weighted bracket.
Consequently

```
h·N = h₀·N₀ + κd (|h₀|²−|h|²)/(2G₂₀).
```

Since `|h|≤L₀`, (1) keeps `|h|≥σ/2` for small `d` **for all slow
times**. [SecularClock.nonradial](../ThreeBody/SecularClock.lean)
checks this implication for `κd L₀²≤σG₂₀`. Thus the comparison motions stay in a fixed compact subset
of nonradial Kepler pairs with margins. Choose larger saturated
compact neighborhoods in that region before averaging. The weighted
estimate is strictly smaller than the margins up to `log log R`
for sufficiently large `R`, ruling out a first exit. All mutual
distances stay positive (outer gaps are of order `R`), and velocities
are bounded on each such finite physical interval. Ordinary
continuation now proves the domain claim.

## 5. One launch series and the price of reading it

There is no secular ephemeris input. The following explicit field
also avoids element angles. Set `a=N·h`, `w=N·e` and

```
j=3a²−|h|²,      f=|e|²−3w²,      D=L²j+5L⁴f,
B*=−γ/(8P₀³G₂³),                     (P/P₀)³ Q = B*D.
```

Partial derivatives of (2) with respect to its invariant arguments
are

```
F_L = B*(2Lj+20L³f) − 3(U₀−A₀)/L₀,   F_P=−3A₀/P₀,
F_h = B*L²(6aN−2h),                    F_e=B*10L⁴(e−3wN),
F_H = (B*/G₂)[6L²a h−30L⁴w e+(−6L²a²+30L⁴w²−3D)N].
```

Here `B*` denotes a single coefficient. With `W=F_h+F_e×u`,
`r=|x|, ρ=|y|`, differentiate in slow time:

```
dx/ds = F_L L³ u + W×x + h×F_e,
du/ds = W×u + F_e/r − (F_L L³ + F_e·x)x/r³,
dy/ds = κd (F_P P³ v + F_H×y),
dv/ds = κd (F_H×v − F_P P³ y/ρ³).
```

After differentiation replace `L,P,G₂` by their constant values
and `1/r,1/ρ` by `(|u|²+L₀⁻²)/2,(|v|²+P₀⁻²)/2`. This is a
fixed-degree polynomial field `V` on the invariant shell. The
coefficients of `Z` at zero are given recursively by
`(j+1)Z_{j+1}=[s^j]V(Z)`. The local Taylor series suffices on a small
fixed disk. To get **one series** on longer intervals, use the uniform
compact bound above. On complex unit neighborhoods of the comparison
states the polynomial and its derivative are bounded by constants
computed from the coefficient and state bounds. Picard contraction
gives a common disk radius `r*>0`, for instance the reciprocal of twice
one plus twice the sum of those bounds. Disks centered on the real
axis glue by uniqueness to a bounded strip.

Choose a fixed positive rational `λ` with `λπ/4<r*`. Substitute
`s=λ atanh z`. Then `(1−z²) Z_z=λ V(Z)` on the unit disk and
`z=tanh(s/λ)` is known from the date. The coefficients obey the same
recursion with `λ V` and the extra `z² Z_z` term. With bound `M*`
the tail after degree `n` is at most `M* |z|^(n+1)/(1−|z|)`.
For `|s|≤log log R`, `(1−|z|)⁻¹≤1+(log R)^(2/λ)`. A polynomial
degree in `log R` therefore achieves normalized error `≤d⁴`. The
exponent and constants may be large. This is the classical strip
map applied **after** removing the two physical clocks.

For rational data of bit length `N` including the signed date,
the launch constants lie in a fixed-degree tower of square roots.
One may compute coefficients exactly in this tower: each multiplication
tree for degree `n` has `O(n+1)` nodes (recursion indices decrease
with total child index at most parent index minus one). Clear a
common denominator for the constants and multiplication table.
Its `O(n+1)`-st power times `n!` clears all new denominators: the
product of the derivative divisors divides `n!` by the multinomial
identity. Exponentially many bounded-arity trees cost only `O(n+1)`
additional magnitude bits, and convolution avoids enumerating them.
With fixed-degree algebraic arithmetic this is polynomial bit work.
Redundant square roots can be handled in a formal tower, rationalizing
the positive launch norms first. Standard root isolation or dyadic
intervals at polynomial precision suffice for readout. For example
evaluate inside the disk with point error `o(d⁴(1−|z|)²)` by the
coefficient derivative bound. The exact center is read separately.

For either remaining Kepler translation with action `L`, mean
increment `m`, solve

```
m = χ − (1−r/L²) sin χ + (x·u/L)(1−cos χ).
```

The right-hand fixed point for `χ−m` has contraction factor the
eccentricity, uniformly below one. Use `O(log R)` iterations with
guard digits, computing trigonometric functions by range reduction
or scaled squaring, with `O(log R)` extra bits for the unreduced
angles. The endpoint radius `r₁` is `L²` times the derivative of
the displayed right side. With `a=1−cos χ`, the new pair is

```
(1−L²a/r)x + [Lr sin χ + L²(x·u)a]u,
−L sin χ x/(rr₁) + (1−L²a/r₁)u.
```

Use the launch action, **not** an action recomputed from a truncated
series and then multiplied by the large date. Formulas are uniformly
Lipschitz in the slow state on the compact domain. This prices the
whole representation to the stated asymptotic accuracy, without
search or sampled revolutions. No small polynomial exponent or
implementation-level time bound follows.

## 6. A rational family with secular shape change

Take masses `(1/2,1/2,1)`, `R=2k²`, integer `k→∞`. In normalized units

```
x=(2/5,0,0),  u=(0,2,0),
y=(2/5)(2,1,−2)/3,   v=2(−2,2,−1)/3.
```

Use `Y=R y`, `Y'=v/k`; taking the initial inner midpoint at rest
at zero gives rational launches. Then `L=P=1`, both eccentricities
are `3/5`, `h=(0,0,4/5)`, `N=(1,2,2)/3`, `G₂=4/5` and
`κd=1/(4k)`. At launch §5 gives

```
d h_z/ds = −75/128,      d|e|²/ds = 15/16,     d|e|/ds = 25/32.
```

In the limit `d→0`, `h·N` is constant, so
`d cos(inclination)/ds = 125/256` at launch. Both derivatives
stay positive on a common small interval by uniform continuity.
Thus at a sufficiently small **fixed positive rational** slow date
the changes are bounded below independently of `R`, also for the
true motion by (3) and the error estimate. Moreover `H−H₀=−κd(h−h₀)`
has a nonzero leading term: freezing the outer plane misses an
order-`d` change in its normal. This family is not obtained by
tilting the whole coplanar solution.

[Exact coefficient tests](../cmd/tidalclock/spatial_test.go) check
the two rational slopes, conservation through degree four and both
[R7-return](R7-return.md) rates at circular conjunction. The finite
Go example uses the local series, fixed degree and a `4/5` contraction
cap. The user-selected degree need not achieve the theoretical tail;
the output is an estimate, not an enclosure.

**Boundary at a fixed launch.** Holding `d>0` fixed leaves a frequency
error multiplied by the date and nonzero defects in the slow generator.
Increasing the Taylor degree only evaluates that generator more
accurately. The unresolved implication is a launch-computable removal
or control of the integrated remainder for unbounded dates at the
same launch. The argument does not assume or prove convergence of the
successive averaging transformations. Nor does it handle radial
degeneration, comparable semimajor axes or close encounters.

[R7-lock](R7-lock.md) removes the integrated defect on a different
branch by solving for both clocks to every order. Its launch
velocities are selected by the even-harmonic condition, which does
not apply to the free eccentric and inclined data above.
