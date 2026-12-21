# R20d-gap · Which resonances can open near the eight?

Version 1 · 21 December 2026 · TB-179 · [Register](../RESEARCH.md) ·
[Comparison](../PRIOR_WORK.md#tb-179--a-curvature-test-on-a-bounded-variation)

**Question.** Does any of the instability intervals in
[R20d-resonance §3](R20d-resonance.md#3-which-exact-resonances-occur)
have positive length? Counting resonances of a long iterate overstates
the number of opportunities for instability.

**Partial answer on paper.** Use the matched equal-mass eight at the
fixed energy of [R16-tilt §§2–4](R16-tilt.md), with its external
inputs and paper normalization. Use the planar tori constructed as in
[R20d-torus §§1–2](R20d-torus.md), now after the longer **finite**
normalization below. Fix a small `t>0`, a Diophantine base translation
`α` in turns strictly inside the limiting two-frequency region, and
a closed scaled spin interval `U` strictly inside `(1,2)`. Let
`ρ=t/N` along the recurrent integers of that construction, and
`j=ρu` the physical angular momentum. For all sufficiently large
such `N`:

1. At most **one in `3N`** of the resonant labels, in the density
   sense of §2, can have an open interval. The others have bounded
   vertical products at the unique corresponding spin. None with
   `0<|k|₁≤67` can open.
2. The sum of the lengths in `u` of **all** uniformly hyperbolic
   intervals meeting `U`, measured inside `U`, is

   ```
   O(ρ^32 (1+log(1/ρ))²).
   ```

   For physical spin lengths multiply by `ρ`. The same estimate
   without this factor applies to the fraction of the physical spin
   band. This is an asymptotic estimate, not a numerical onset or
   a statement about the volume of a spatial launch box.

The second assertion uses quantitative parabolic reduction and
strict variation of the normal angle. It does not assume every
surviving resonance opens. Outside the open intervals the
[linear bound and prediction implication](R20d-resonance.md#4-physical-clock-date-metric-and-prediction)
apply pointwise; their constants need not remain bounded near an
edge. A nonzero width for even one surviving label remains open.

## 1. The shorter return really acts on the same torus

Use a noncollinear section as in R16-tilt. In the notation of
[Maissouradze (5)](https://arxiv.org/pdf/2612.29181), `q(t+4s)=G²q(t)`
on the reference eight. Follow the flight near a third-period and
undo the permutation, correcting time by the transverse section
condition. Call this local map `Q`. By equivariance, composition
and uniqueness of the nearby hit, `Q³` is the full labelled return.
Indeed the three corrected times add to a time near the reference
period, and the combined permutation is identity. The permutation
is canonical for equal masses and preserves angular momentum. The
sixth-period operation in R16-tilt includes a reflection reversing
the normal spin, so it cannot be substituted here.

All maps in this section can be conjugated by the same finite
normalization. At zero scaled radius, `Q` on fast Cartesian variables
is a symplectic cube root of the two fast rotations. It commutes
with their direct sum, so it is a rotation on each of the two
simple distinct eigenplanes. On body momentum its limit is identity:
the reconstruction rotation is identity at the marked state, and
the exact update is by its inverse. Thus at the planar pole the
odd block tends to identity. These limits also follow by scaling
the equivariant germ in [R16-tilt §3](R16-tilt.md#3-fixed-energy-and-the-unreduced-return).
The scaled normalizations tend to identity, and the sphere chart
has `u` bounded away from zero.

Write `M=3N`. At each spin consider the embedding `K` for `Q^M`
over translation by `α`. It is close in `C¹` to a constant-action
graph, and is Lagrangian by the planar construction. The image
under `Q` is another graph over the same fast angle torus, since
the limiting map translates angles. These two graphs **must meet**:

* The reduced planar `Q` is exact on the fast ball. It is symplectic
  by fixed-energy return and reduction, and its primitive difference
  is closed on a contractible domain. On passing to the annulus use
  the symmetric Cartesian primitive. The resulting action one-form
  has the same periods on both graphs because the map on their angles
  is homotopic to identity.
* The difference of the two closed graph forms is therefore exact.
  A primitive on the torus has a critical point, giving an intersection.

Both graphs carry minimal `Q^M` dynamics: `Q` commutes with `Q^M`
and the original translation is minimal. All intermediate hits are
defined on the compact annulus with slack, including one extra third
flight by ordinary dependence. The intersection orbit is dense in
both graphs, so they coincide. In `K` coordinates `Q` commutes with
the minimal translation. Subtracting the identity leaves an invariant
torus-valued function, hence a constant translation `ζ`.

Choose continuous real lifts over the spin interval. Then

```
M ζ = α + p,                  p ∈ ℤ².
```

In particular `p` and `ζ` are constant in spin for this `N,α`.
The proof did not presume uniqueness of all tori of a given frequency.

## 2. Exact selection rule

Use **line** rotations in half-turns. Let `r` be the rotation number
of the odd derivative of `Q` on this graph, with the lift given by
the small angular displacement. The long return has lifted line
rotation `R=M r`; it equals `2ϱ` of R20d-resonance with compatible
lifts. To see there are no hidden turns, the three short factors
are close to identity so their lifted product gives the small
one-circuit displacement. That displacement is `O(ρ)` uniformly
by the normalized return. Its sum over `N` circuits stays small
by the choice of `t`. In particular the swept range lies strictly
between consecutive integers. The signs of all angles can be
reversed consistently.

On an open instability interval the `M`-step cocycle is uniformly
hyperbolic. Its expanding line is invariant for the short step as
well: the short step intertwines the long products, with itself and
its inverse bounded, so it preserves the characterization by backward
decay. Write the lifted line angle as `k·x+v(x)` with periodic `v`.
Iterating its short invariance gives `r=k·ζ+l`, `l∈ℤ`. Its long
label is unique by the base divisors. Hence at a level `R=k·α+m`
we must have

```
m − k·p ∈ M ℤ.                                            (1)
```

This is equivalent to the short **arithmetic** resonance, not to
hyperbolicity. For `J` an open interval interior to the sweep,
the labels hitting `J` have density `|J|` in expanding integer
squares, by equidistribution of `k·α mod 1`. Those hitting it and
passing (1) are exactly `k·ζ mod 1 ∈ (J/M) mod 1`, of density
`|J|/M`. Indeed `ζ` is totally irrational since `Mζ=α+p`; the
nonconstant character averages are products of geometric averages
with at least one tending to zero. Their ratio is `1/M`. By
R20d-resonance §3 all rejected interior levels are singletons with
zero parabolic shear. This density counts **labels**, not widths.

Also, for any fixed short-resonant label `k`, taking three steps
gives `3r=k·(3ζ) mod 1`. As `ρ→0`, `3r→0` and `3ζ` tends modulo
integers to the two full-circuit fast turns. The latter follows
from `C⁰` closeness of the graph's angular parametrization to the
identity and of the full return to the limiting rotation. Thus
any finite set of labels nonresonant for that rotation is excluded
for all sufficiently large `N`. No infinite-order arithmetic claim
on the eight is involved.

## 3. Fast divisors from the matched archive

Use [Kapela–Simó](https://arxiv.org/pdf/1105.3235) and their
[CAPD archive](https://ww2.ii.uj.edu.pl/~kapela/papers/KAM/KAMstability.tar.gz),
specifically `result/eight.tex` at energy `−1.292970857122000`.
The [orbit match](R16-tilt.md#2-matching-the-two-finite-inputs)
and unit-circle certification are external to the finite check here.
Read the upper-half eigenvalues as `(x+i y)/10⁸, (−z+i w)/10⁸`:

```
99859998 ≤ x ≤ 99859999,         5289684 ≤ y ≤ 5289685,
29759666 ≤ z ≤ 29759667,        95469169 ≤ w ≤ 95469170.
```

The two positive turns are `X=atan(y/x)/(2π)` and
`Y=1/4+atan(z/w)/(2π)`. Taking the other eigenvectors negates
the corresponding indices. [Lean](../ThreeBody/TidalGap.lean)
uses alternating series at the rational endpoints and bounds on `π`
to verify

```
0.00842271 ≤ X ≤ 0.00842274,     0.29809251 ≤ Y ≤ 0.29809254.
```

For `(p,r,q)=(7,248,832)` and `(42,1486,4985)` both `|p−qX|`
and `|r−qY|` are at most `0.014`. If `aX+bY=m` for integers with
`|a|+|b|≤67`, then `|pa+rb−qm|≤0.938<1`. Both integers vanish.
Eliminating `m` gives `49a+72b=0`, so `72` divides `a`, forcing
`a=b=m=0`. The two rows were found by bounded rational search;
the proof checks their implications directly from the archive boxes.

## 4. Why a high-order bound needs no high-order orbit data

The frequency enclosures exclude all nonzero rotation differences
of fast index length at most 67. Only their nonvanishing is used.
We need no lower bound valid at all orders. Work before angular
momentum reduction in the coordinates of R16-tilt §4, with
`λ=√ρ`, `L=λ²m`, `z=λZ`. The normalized map is a fast rotation
followed by the identity plus the first effective field at order
`λ²`. Continue its finite construction as follows.

Inductively factor out the rotation and the retained Hamiltonian
flows of orders less than `d`. The remaining map starts at identity
plus `λ^d V_d`. It is symplectic and equivariant, so contraction of
`V_d` with the symplectic form is closed and left invariant. It has
weight `d+2` for the dilation `(m,Z)↦(a²m,aZ)`: the form has weight
two and conjugating by the dilation replaces `λ` by `aλ`. This
identity persists under the homogeneous changes and factored flows.
Contract the one-form with the Euler field and divide by `d+2`.
Cartan's formula gives a Hamiltonian independent of the group
variable, polynomial of weighted degree `d+2` by analyticity at
the origin.

In fast complex coordinates each monomial has rotation index of
length `≤d+2`. For `d≤65` remove all terms of nonzero index by
the rotation difference equation, using §3. Conjugation by the
order-`d` Hamiltonian flow changes just this coefficient at that
order: cross terms with earlier positive orders are higher order.
The zero-index terms depend only on `m` and the two fast actions.
Retain their actual order-`d` flows as factors, without assuming
they commute with one another. Pair conjugate coefficients for
reality and average the changes under orbital-plane reflection as
in R20d-torus §1. This reflection is exact and commutes with the
rotation and each retained factor. The terms retained at odd
weighted degree vanish by parity. In particular nothing changes
the leading twist or top coefficients of R16-tilt.

These are finitely many analytic changes. On the pole `m=u e₃`
each retained flow fixes the actions and translates the fast angles,
and its odd derivative is a constant matrix for each `(I,u)`.
Indeed reflection fixes the pole and the reduced Hamiltonian has
no fast angles. The sphere area factor is identical at both ends.
On a fixed smaller complex annulus the single full-circuit equations
and odd derivative thus have the form

```
I' = I + O(ρ^33),          θ' = θ + θ₀ + ρ F_ρ(I,u) + O(ρ^33),
B  = D_ρ(I,u) + O(ρ^33),
F_ρ = A I + O(ρ),          D_ρ = Rot(ρνu) + O(ρ²).
```

Here angles are in radians, `θ₀` is the limiting fast increment,
and `D_ρ` has determinant one. The error is `λ^66` since we
normalized through `d=65`. Derivative bounds follow by shrinking
fixed domains; the scaled sphere charts stay regular.

**Passing to the long return.** For `N=t/ρ` the action error at
step `i≤N` is `O(iρ^33)`. The angle error is
`O(iρ^33(1+iρ))` since the retained shift has action derivative
`O(ρ)`. In the odd block `∂_I D_ρ=O(ρ)` as well. Telescoping
with partial products bounded by `(1+Cρ)^N` gives

```
Q^M on pole:   (θ + e_N + t F_ρ(I,u), I) + O(ρ^32),
odd block:     D_ρ(I,u)^N + O(ρ^32),                           (2)
```

where `e_N=Nθ₀ mod 2π→0` with the chosen lift. Choose `t` and
complex margins as in R20d-torus §1. The drift bounds prevent
first exit uniformly and give the same estimates on smaller
domains with spin derivatives. No rate for `e_N→0` is needed.

**Keeping the prescribed base.** Solve
`e_N+t F_ρ(I_*,u)=2π α` by the implicit function theorem around
the limiting interior actions. Its Jacobian tends to the fixed
invertible `tA`. Start the planar Newton argument of R20d-torus
§2 at this graph, **not** at the limiting actions. Its residual
is `O(ρ^32)` with uniform twist, strip and base divisors. The
summed corrections are `O(ρ^32)` by the quadratic schedule there,
also with one spin derivative on a smaller complex domain. Thus
along the exact graph the odd map is

```
A_u(x) = D_ρ(I_*,u)^N + O(ρ^32).
```

The constant tends to `Rot(tνu)` with its first derivative.
It is uniformly elliptic away from `±Id` on our spin band. A
bounded analytic real determinant-one change makes it `Rot β(u)`
with `β→tνu` in `C¹`: take real and imaginary parts of a simple
eigenvector chosen close to the limiting one, orient and normalize.
Use the sign of the eigenangle consistent with that orientation.
The change can be chosen close to identity in `C¹`. Denote the
resulting cocycle by `Â_u`. Its difference from this rotation is
`O(ρ^32)` on a fixed strip, including the spin derivative.
All constants here are uniform along the recurrent sequence for
the fixed base. Finite normal form constants could be very large.

## 5. Total width, including arbitrarily high labels

Work on a slightly larger spin interval so that all levels meeting
`U` have both endpoints interior to the larger sweep. This follows
from the strict model slope and uniform convergence of the lifted
rotation numbers. Orient the parameter for positive slope.

First, every plateau has length `≤Cρ^32`: the rotation number
in radians differs from `β(u)` by at most the largest one-step
displacement error, and `β'` is bounded below by a fixed positive
number. This estimate alone cannot be summed over infinitely many
labels.

For a second estimate freeze a projective reduction `W` at the
lower edge of a nontrivial plateau with label `k`. Apply
[Leguil–You–Zhao–Zhou Thm 3.2 and Remark 3.1](https://arxiv.org/pdf/1712.04700)
to `Â` there. The constant comparison is now a rotation, the
perturbation size `ε≤Cρ^32`, and the base and widths are fixed.
In their strip units take fixed `0<r<r₀` and `r″=r/4`. In this
frame the edge acts on lines by `[1 κ;0 1]` with

```
|κ| ≤ ε^(3/4) exp(−2πr |k|),
sup_real ‖W‖ ≤ C exp((3π/2) r″ |k|).
```

The label convention is `2ϱ=k·α mod 1` as in R20d-resonance;
constant changes do not shift it. Signs of lifts do not affect
the following projective calculation. Use radians here.

On the real torus the angular parameter derivative of `Â_u` on
every direction is at least `c>0` by (2) and the `C¹` estimates.
In the **same frozen** frame `W(x+α)⁻¹ Â_u(x) W(x)` it is at
least `c/K`, where `K=sup_real ‖W‖²`. Indeed the angular derivative
of a determinant-one matrix `B` on a unit vector `v` is `1/|Bv|²`,
and `‖W⁻¹‖=‖W‖`. At the edge take the displacement lift fixing
the horizontal line. Its absolute value is at most `|κ|` by
integrating the shear flow, whose angular speed has modulus at
most one per unit shear. At spin distance `d` within the plateau,
the displacement therefore increases by at least `cd/K` in every
direction. If `cd>K|κ|` it is strictly positive everywhere, hence
has positive drift by compactness. But the lifted drift in this
frame remains zero: its degree shift is fixed and the original
rotation number constant. Consequently

```
width_k ≤ K |κ|/c ≤ C ρ^24 exp(−c₁ |k|₁)
```

with `c₁>0` after any fixed norm conversion. This compares spin
directly, not the energy parameter of a Schrödinger operator.

Finally split at `|k|₁=L=⌈C₂ log(1/ρ)⌉`. The `O((1+L)²)` low
labels cost at most `Cρ^32` each. The tail costs at most
`Cρ^24 (1+L) exp(−c₁ L)`, so choose `c₁ C₂≥8`. Every uniformly
hyperbolic parameter in `U` is counted by the line argument, and
each label gives at most one interval by monotonicity and the short
sweep. This proves the total bound without needing independence of
the labels. The selection rule in §2 is separate; density alone
would not justify multiplying this width estimate by `1/M`.

## 6. Checks and remaining obstruction

[Lean](../ThreeBody/TidalGap.lean) and the [independent contract](../scripts/contracts/TidalTilt.lean)
check nonresonance through 67 from the four published coordinate
boxes, the arithmetic equivalence in (1), and the scalar width
implication given the angular inequalities. The archive, orbit
match and analytic reducibility inputs are external. The shorter
section, graph argument, finite normalization, analytic error
estimates and application to spin are paper arguments. No
membership test, thresholds for particular masses or numerical
gap widths are supplied.

**Open.** For a label passing (1), can one prove a nonzero resonant
coefficient of the actual odd return with a remainder smaller than
that coefficient, or an exact identity forcing it to vanish? The
finite normalization only bounds the remainder from above. An
abstract perturbation that opens a gap need not be Newtonian.

**Follow-up.** [R20d-window](R20d-window.md) gives an all-orders
test for simultaneous cancellation on a window with two good
endpoints. One separated moment gives a lower bound on the total
unstable length there.
