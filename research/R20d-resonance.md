# R20d-resonance · Linear growth or exponential instability

Version 1 · 20 December 2026 · TB-179 · [Register](../RESEARCH.md) ·
[Comparison](../PRIOR_WORK.md#tb-179--a-curvature-test-on-a-bounded-variation)

**Question.** In [R20d-torus §2](R20d-torus.md#2-the-planar-embedding-with-a-free-spin-parameter)
the planar torus exists before we impose any normal frequency
condition. What happens to the two remaining vertical directions
if we keep the spin instead of adjusting it to pass that test?

**Answer on paper.** Retain the Diophantine **base** translation
and the sufficiently small analytic perturbation of a rotation
in that construction. For each eligible torus, with no arithmetic
condition on its **normal** rotation number, exactly one holds:

1. The odd two-dimensional return is uniformly hyperbolic. There is
   exponential vertical growth and no [R20d §2](R20d.md#2-the-spatial-statement)
   date budget retaining these directions for all dates.
2. The whole centered spatial derivative is `O(1+|T|)` on a fixed
   complex phase strip for both signs of physical time. An analytic
   normal metric with the required one-step gain exists. The same
   spatial probe argument as in R20d-torus applies.

The alternatives are pointwise in the torus. The second includes
actual resonant endpoints, even when the response there is unbounded.
The first obstructs this sufficient metric criterion, not prediction
by every method. We do not establish that any particular instability
interval opens in the Newtonian family.

The main estimate is for analytic `SL(2,ℝ)` maps and uses an external
quantitative theorem. The Newtonian application also uses the
[matched eight inputs and weighted normalization](R16-tilt.md)
and the planar embedding proof, with the [premise audit](premise-audit.md)
qualifications. No spatial KAM volume theorem is used.

## 1. The two scales needed from the literature

Write `A(x)` for the determinant-one normal map, `x∈𝕋²` in turns,
`x₊=x+α`. Put `A_n(x)=A(x+(n−1)α)…A(x)` and take the Euclidean
operator norm. Require

```
dist(k·α,ℤ) ≥ γ |k|₁^(−τ)        (0≠k∈ℤ²)
```

and `A` analytic and sufficiently close in strip norm to a constant
rotation. Fix the strip widths and `γ,τ` first. We use
[Ge–You–Zhou v2, Prop. 3.2, (3.4)–(3.9)](https://arxiv.org/pdf/2407.05490v2#page=16)
(GYZ) and their finite-resonance interpretation just after (4.1).
Use the smallness for their iteration with a fixed positive loss
from `h` to `h̃` (the printed threshold uses `h₊`; the proof specifies
the successive losses starting at `h₀=h`). We need only existence
of a sufficiently small neighbourhood, not a numerical threshold.
Here are the precise inputs so this dependency can be checked
separately:

* Either the cocycle is analytically reducible to a real constant,
  or there are successive resonant lengths `m_j→∞` and analytic
  projective changes of frame on one common strip with

  ```
  B_j(x₊)⁻¹ A(x) B_j(x) = D_j exp f_j(x),
  ‖f_j‖ ≤ C exp(−a m_{j+1}),                  a>0.
  ```

  Signs of lifts have no bearing on the norms. Work on a double
  cover when necessary. `D_j` is real of determinant one.
* On that strip `‖B_j‖ ≤ C exp(C m_j)` and on the real torus
  `‖B_j‖ ≤ C(1+m_j)^C`. These follow from the factorization,
  (3.6)–(3.8) and the complex norm of the rotation factor. The
  same holds for the inverse by determinant one.
* In the fixed complex basis of GYZ the constant is the exponential
  of `[i t_j, ν_j; conjugate(ν_j), −i t_j]`, with `t_j` real and
  `|ν_j| ≤ C exp(−b m_j)` for some `b>0` by (3.4). The basis
  change is unitary up to a scalar. Differentiating squared norm
  along this matrix exponential bounds `s_j=‖D_j‖ ≤ exp |ν_j|`,
  since the Hermitian part has norm `|ν_j|`. In particular
  `s_j−1 ≤ C exp(−b m_j)`.

This last small quantity is crucial. [Date metric §8](../paper/date-metric.pdf)
used bounded constants for a polynomial estimate. Paying for the
change of frame on an entire `O(n)` bound would again lose powers.
We pay for it separately on the bounded and growing terms.

## 2. A fixed strip and an at-most-linear product

Assume the real cocycle is **not** uniformly hyperbolic. For a
constant reduction the constant must have spectral radius one,
so Jordan powers give the result on a smaller fixed strip.
Consider the infinite sequence instead.

**Shortening the strip once.** For every `η>0` there is a fixed
positive strip width with

```
‖B_j‖ ‖B_j⁻¹‖ ≤ Cη exp(η m_j) =: S_j .
```

Apply three-lines to each matrix entry between the real domain
and a smaller interior boundary of the original strip, along
complex lines in each desired imaginary direction. The exponential
rate is multiplied by the fractional width; absorb the real
polynomial with the rest of `η`. The width does not depend on `j`.

**Radius of the constant.** Write the reduced factors as `D+E(x)`
and let `ε=C exp(−a m_{j+1})` bound `‖E‖` on the strip. If the
spectral radius of `D` is `1+g>1`, the eigenvalues are real with
moduli `1+g,(1+g)⁻¹`. The eigenprojections have norm `O(1/g)` by
the difference quotient of `D` and a scalar matrix; `‖D‖` is bounded.
In a basis of unit eigenvectors the error is therefore `O(ε/g)`.
If `g²>C₀ε` for a sufficiently large fixed `C₀`, on `|v|≤|u|`
each coordinate error is at most `g|u|/4`. The first modulus grows
by at least `1+3g/4` and the second is at most `(1+g/4)|u|`.
The inverse matrices have the same estimate on the opposite cone:
in this basis inverse is adjugate, linear in the entries. These
strict expanding cones give uniform hyperbolicity (nested direction
intervals shrink by determinant one and exponential expansion).
Conjugating back gives the forbidden splitting. Thus the radius
`r` satisfies `1≤r≤1+C√ε`. This argument needs no lower bound on
the angle between real eigenlines.

**Cost of shear.** In a unitary triangularization let the upper
entry have modulus `w`. The squared Frobenius norm is both
`s_j²+s_j⁻²` and `|λ₁|²+|λ₂|²+w²`. Since the eigenvalue moduli
multiply to one,

```
w ≤ s_j−s_j⁻¹ ≤ 2(s_j−1) ≤ C exp(−b m_j).
```

The upper entry of the `k`-th power has modulus at most `k w r^k`
by the triangular recurrence, including a repeated eigenvalue.

**Paying for the two changes of basis.** For large `n`, take the
last `j` with `m_j≤K log n`, with `aK>6`. Then `ε≤C n^(−6)`
and `r^n≤C`. Fix `η` above so `ηK<1/2` and `η<b/2`. For `k≤n`
we have `‖D^k‖≤C(1+k w)≤P=C(1+n w)`. If `U_i` is the perturbed
product up to `i`, freeze the next `k` factors at `D`. Induction
using `D^k U_{i+1}=D^(k+1)U_i + D^k E_i U_i` yields

```
‖D^k U_i‖ ≤ P + i P ε (2P)       (i+k≤n),     provided n P ε ≤ 1/2.
```

Indeed the case `k=0` at the preceding stage gives `‖U_i‖≤2P`.
The smallness holds for large `n`. Undoing the frames gives

```
‖A_n‖ ≤ 2C(S_j + n S_j w)
      ≤ C' (n^(1/2) + n exp(−b m_j/2)).
```

This is even `o(n)` in the infinite-scale case since `m_j→∞`.
No bounded ratio of adjacent scales is needed. Enlarge the constant
for the initial lengths. Negative products have the same supremum
by determinant one and translation of the starting phase.

## 3. Which exact resonances occur?

Use the fixed energy, fixed iterate `N`, and scaled positive spin
`j=ρu` of [R20d-torus §§1–2](R20d-torus.md). Keep only the `n=0`
divisors there; the first embedding iteration never uses any other
ones. Fix a base `α=ω/(2π)` in the interior frequency region with
these bounds. There is an entire compact `u` interval with interior,
on which the odd map is arbitrarily close on a fixed strip to
`Rot(tνu)` **with its first spin derivative**. The derivative
includes the change in the planar embedding. This is the holomorphic
free-parameter conclusion of that iteration. Choose `t` small and
the interval so the model angles stay strictly between zero and
`π/2` in absolute value. Reverse the parameter direction if needed.
Choose the recurrent iterate once, large enough for both theorems
used here. Their smallness can be taken uniform near the rotations.
The planar motions are nonperiodic even modulo rotations regardless
of the odd derivative.

Denote the continuously lifted fibre rotation number in turns by
`ϱ(u)`; see [Leguil–You–Zhao–Zhou §§2–3](https://arxiv.org/pdf/1712.04700)
(LYZZ). For clarity:

* On real unit vectors `v`, `det(A_u v, ∂_u A_u v)` is uniformly
  positive after orienting the parameter, by closeness to the model.
  Thus angular lifts are ordered, hence so are their iterates and
  rotation numbers. Continuity follows also by taking weak limits
  of invariant probabilities on the compact base times circle:
  the integrated continuous lift displacement gives the same value
  for each such probability. Indeed the base marginal is Haar by
  irrationality, and the `n`-step displacements over a given base
  point differ by at most one turn, by monotonicity and degree one.
  Integration and division by `n` give independence. Ordering follows
  by the same comparison of displacements.
* The range has interior since each displacement is uniformly
  close to the model and the two model endpoints are separated.
  Shrink the error so `2ϱ` avoids integers. In uniform hyperbolicity
  there is a continuous invariant unstable **line**. Its angle in
  half-turns lifts to `k·x+p(x)` for integer `k` and periodic `p`.
  Invariance and iteration give `2ϱ=k·α mod 1`. The degree remains
  fixed in a neighbourhood by persistence of the strict cone fields
  for a sufficiently long iterate. Thus `ϱ` is locally constant there.

Consequently for every label `k` with `k·α mod 1` interior to the
range of `2ϱ mod 1` there is a closed level interval, possibly
a single point. There are infinitely many such labels by density.
Neither endpoint can be uniformly hyperbolic, since the value
would then persist past the endpoint. By LYZZ Theorem 3.2 and
Remark 3.1, at any point on that level without uniform hyperbolicity
an analytic projective conjugacy reduces the map to

```
± [1 κ; 0 1].
```

The sign is immaterial on lines. This is the theorem for maps,
not its continuous-time analogue. The label refers to the specified
`N`-return section; it need not be primitive for a shorter section.

**Single point versus interval.** Fix the conjugacy at that parameter
and vary `u` while keeping it fixed. In a local lift with positive
diagonal at the reference point, angular speed in the parameter
is still strictly positive, since a real determinant-one change
acts by an orientation-preserving projective diffeomorphism.
The change in rotation number is preserved under this fixed frame
(the degree contributes only a fixed offset).

* If `κ=0`, the two parameter directions move all angles strictly
  to opposite sides of identity, so the level is a singleton.
* If `κ>0`, the reference displacement on lines has the sign of
  `det(v,Pv)=−κ v₂²` with `P` the displayed unipotent. Use the
  lift fixing the horizontal line, with displacement between
  `−π` and zero in radians. A small decrease makes it strictly
  negative everywhere, changing the rotation number. For a small
  increase `d>0` the entries are
  `[1+O(d), κ+O(d); c(x)d+O(d²), 1+O(d)]` with `inf c>0` by
  angular speed at the horizontal line. In coordinates
  `v₂=√d y` both off-diagonal entries are positive of order `√d`.
  The positive cone expands in the sum norm by at least `1+c₀√d`;
  the inverse has the same property on the opposite-sign cone.
  This gives uniform hyperbolicity and zero projective drift in
  this frame, since the cone is invariant with no whole turns.
  Thus the level extends to this side. For `κ<0` reverse parameter
  and reflect the second coordinate, giving the same conclusion
  with sides exchanged.

It follows that a singleton has bounded odd products; a nontrivial
level has linear growth at both edges and uniform hyperbolicity in
its interior. At a nonzero shear the lower bound follows by powering
the constant and using bounded real conjugacies. These statements
concern levels interior to the swept range. No widths are inferred
from approximate frequencies. In particular, even angles **not**
equal to a label but arbitrarily well approximated by labels are
covered by §2: they cannot be uniformly hyperbolic.

## 4. Physical clock, date metric and prediction

Restore the full vertical vector as in [R20d-torus §4](R20d-torus.md#4-physical-time-and-all-four-vertical-directions):
remove `F(WF)⁻¹W x` and carry its conserved two entries separately.
The kernel `ker W` projects isomorphically to the odd plane. Spin
is fixed positive on each torus. Only bounded transports enter this
identification. The planar derivative has at most linear growth
on a strip by the transported Lagrangian frame.

There is no need to use a complex *first return time* selector.
Use the straightened suspension clock in turns. For initial clock
phase `y` and time `T`, take an integer `l` so `Re(y+T/τ−l)`
is in `[0,1]`, starting with `Re y` bounded. The representations
at these two bounded clock phases differ by `l` section maps;
their section phases are `x−yα` and `x−yα+lα`. Flight offsets are
`τy−h(x−yα)` and the corresponding final expression, with `h`
the roof correction. Thus the odd physical transport factors as
an inverse bounded initial flight, the `l`-product and a bounded
final flight. This identity at real phases follows by telescoping
the roofs. On overlapping charts with each chosen integer held
fixed it continues analytically: the bounded flights have fixed
complex margins, and the real translation does not increase any
imaginary width. Equivalently the formula supplies the continuation
of the variational solution by uniqueness. Axial rotation acts
trivially on vertical entries. Since `|l|≤C(1+|T|)`, §2 proves
the asserted growth bound. At positive-width level edges the
vertical norm is also bounded below by `c|T|` for large `|T|`.

In the other alternative, the expanding line gives exponential
growth through real flights, since the roofs are bounded above
and below. The full vertical block survives the centered graph
quotient. Iterating the R20d inequality would bound its squared
gain by `exp(1/8)` times the chart condition budget, whose logarithm
is polynomial in the **bit length** of the date. This contradicts
exponential growth along large integer dates.

In the at-most-linear alternative a proof witness for time sign
`σ` and `H≥max(1,|T|)` is the discounted form

```
Q_z(v) = ∫₀^∞ exp(−s/(16H)) |U_z(σs)v|² ds
```

on the full vertical block. A fixed short initial interval gives
a uniform positive lower bound relative to `|v|²`. Continue squares
bilinearly; the linear bound makes the integral holomorphic on a
fixed strip of norm `O(H³)` by integration of `C(1+s)²`. The form
is intrinsic to the state and descends from any finite phase cover.
At a signed subdivision step of magnitude `h=|T|/M`, the cocycle
identity shifts the lower integration limit to `h`. Consequently

```
Q_next(Uv) ≤ exp(h/(16H)) Q_z(v) ≤ (1+1/(8M)) Q_z(v).
```

Combine with the invariant planar quotient form from R20d-torus §4
and rescale by a fixed constant. This proves the analytic metric
condition without requiring an exact invariant frame. The infinite
integral is **not** a query operation.

For any fixed qualifying torus the complex derivative bound gives
the [R20d-torus §5](R20d-torus.md#5-cost-and-limits) application
of [R16c §§2–5](R16c.md): for a sufficiently small fixed `ε>0`,
nearby exact rational spatial launches at distance `<ε H⁻⁴` from
the torus admit the polynomial bit bound for the requested signed
date and accuracy. This uses the independent paired-block stopping
test, not an algorithm to decide the alternatives. Bounds need not
be uniform as a spin varies. No extra ambient volume or rational
point on an exact resonant torus is claimed.

## 5. Proof boundary and next question

[Lean](../ThreeBody/TidalResonance.lean) and the
[independent contract](../scripts/contracts/TidalTilt.lean) check
the singular-value scalar estimate, triangular recurrence, perturbed
product estimate in a normed ring including both endpoint costs, and
gain after discounting. The analytic reductions are external; the
strip argument, level classification, physical transfer and prediction
implications are on paper. No orbit simulation is used.

**Open.** Does any nontrivial level interval actually occur for the
Newtonian odd map here? A rigorous nonzero edge shear or a uniform
expanding cone at one interior spin would suffice. Proving collapse
of all levels would instead remove the remaining instability
alternative for rotation numbers interior to the swept range.

**Follow-up.** [R20d-gap](R20d-gap.md) excludes labels created
solely by taking a long iterate and bounds the total length of
possible instability intervals along the small-spin sequence.
