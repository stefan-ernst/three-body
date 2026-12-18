# R16-jet · Can truncation preserve the source inverse in coefficient norm?

[Register](../RESEARCH.md) · [Local Taylor data](R16-cell.md) ·
[Learner](R16-learn.md) · [Prior work](../PRIOR_WORK.md#tb-75--reference-residuals-in-coefficient-norm)

**[Version 1, 18 December 2026](https://github.com/stefan-ernst/three-body/blob/39a143559e4d3b46484502216000b3d4ad771848/research/R16-jet.md) (TB-75).** The checker sums absolute
coefficients **after** collecting like monomials. Even a polynomial
that vanishes at both endpoints can have arbitrarily large coefficient
mass. Does the actual degree-`D` reference built from launch derivatives
pass all the analytic bounds in [`Form.Local`](../ThreeBody/BlockReference.lean),
including the polynomial inverse and its time derivative?

**Yes, under the same cell and tube hypotheses.** Import
`ThreeBody.JetUniform`. The theorem
[`ThreeBody.BlockLearn.Cell.local_jets`](../ThreeBody/JetUniform.lean)
uses the exact `Cell.data` and `Cell.slope` of [R16-cell](R16-cell.md).
It discharges the local reference estimates needed to compare the
learner's rounded columns with exact ones. It requires no accepted
certificate or separate bound on a fundamental matrix.

## The uniform statement

Fix a rational mass vector, chart constant `m`, dyadic depth `d`, and
real `R ≥ 1`. There is a natural `a` such that the following holds for
**every** setup with depth `d ≤ m`, `n ≥ 20m+10` and `2^box+1 ≤ R`.
Take any query with these masses, distinct initial positions (positive
squared gaps), either sign `σ`, and step `h = σ/2^d`. Assume:

- [`Safe`](../ThreeBody/CellLift.lean) for that step and `R`, i.e.
  `5 |h| S R⁵ ≤ 1/4` with `S` the field coefficient bound of R16-cell;
- [`Motion`](../ThreeBody/CellData.lean) for the mesh and real flow:
  exact graph launch, flow identities on the stated balls, and bounded
  real one-cell solutions including off-graph starts;
- [`Chart.Tubes`](../ThreeBody/ChartPromise.lean) for that mesh and flow,
  `r ≥ 0`, `ρ ≤ 2^m/(2ⁿ |h|)⁴`. In particular, the complex bounds
  have to hold for perturbations of all 21 lifted coordinates.

Then for **every** `J : ℝ` and `g : ℕ`, writing `F = Cell.data c q mesh
flow R J g`, the result is

```
Form.Local F (Cell.slope F) q (2^(a*(n+1))).
```

This covers `D = 16u` even for `u = 0`. The stronger order and radius
margins used by `Cell.learner` are needed for its other conclusions.
Here `H = 2^(a*(n+1))` is a reference bound, distinct from the tail
constant `F.H = R` and from the physical horizon `2ⁿ |h|`.
The coefficient argument itself needs no mass sign assumption. In the
Newtonian application masses are positive and the motion is ordinary.

## 1. What meets at a cell boundary?

Use local time `T ∈ [0,1]`. At cell `i`, let `z` be the full formal
series of the signed field at `mesh i`. Column `b` of `U` is obtained
by differentiating each coefficient with respect to `s` at zero, using
the start

```
flow i (mesh 0 + s e_b).
```

Differentiation is with respect to the **original** launch. Replacing
it with differentiation at `mesh i` would restart `U` at identity in
every cell. [JetLinear](../ThreeBody/JetLinear.lean) differentiates
finite Cauchy products coefficientwise to get `z′ = h f(z)` and
`U′ = h Df(z) U`. No Jacobian of a fitted long-time polynomial occurs.

Set `δ = 2^(-3n-2m-4)`. [JetSeam](../ThreeBody/JetSeam.lean) gives
entrywise bounds `R 4⁻ʲ` and `(R/δ) 4⁻ʲ` at every order `j`. The latter
also controls launch derivatives on an open interval around zero by
Cauchy's estimate on the complex launch line. For sufficiently small
real `s`, the flow Lipschitz estimate puts the shifted start in the
one-cell ball. The endpoint expansion and the real semigroup identity
therefore hold on a neighborhood of zero. Summability permits
differentiation there. At an interior boundary the sums at `T=1` are
the next constant terms, with truncated tangent mismatch at most
`2(R/δ) 2⁻ᴰ`. A pointwise bound on state error would not justify
differentiating that error.

## 2. A polynomial inverse before truncation

For edge `e` write `wₑ` for the reciprocal coordinate, `gₑ` for squared
distance, `W(z) = ∏ₑ wₑ³` and `x = mesh 0`. In formal series,
[JetInverse](../ThreeBody/JetInverse.lean) proves

```
wₑ² gₑ = 1,                 det(U) W(x) = W(z),
V = (∏ₑ (x.wₑ wₑ gₑ)³) adj(U),
U V = I,                    V′ + V h Df(z) = 0.
```

The graph error satisfies a scalar homogeneous equation. Formal
Jacobi differentiation gives Abel's equation for the determinant;
`W(z)` has the same logarithmic rate, expressed without division.
Both errors vanish by coefficient induction from zero constant terms.
The multiplier times `W(z)` equals `W(x)`, which is nonzero by launch
separation. This proves the inverse identity by adjugation. Differentiating
the identity gives backward transport. The graph constraint is used on
the central solution, **not** on the independent launch perturbations.

At launch the actual tangent constant is identity. The
[absolute Cauchy product](../ThreeBody/JetEndpoint.lean) passes graph
and determinant identities through each seam, proving the required
[constant terms for every cell](../ThreeBody/JetCell.lean).
This induction justifies a property of the reference. It does not
prescribe computing successive mesh points to answer a query.

## 3. Why the coefficient tails are small

[`Agree N p s`](../ThreeBody/JetTail.lean) requires a univariate source
polynomial representing `p` and matching the full series `s` below
order `N`. Testing on a coordinate line alone would miss monomials
in other variables. [JetMap](../ThreeBody/JetMap.lean) transfers the
field, its directional derivative, determinant and adjugate through
this relation, endpoint summation and dilation.

[JetCancel](../ThreeBody/JetCancel.lean) identifies the reference at
the actual binary address. It matches `z,U,V` through order `D`, even
though the polynomial inverse built from truncated inputs can have
degree larger than `D`. Differentiation costs one order. With hats for
the finite factors and `A = σ Df(ẑ)`, the following polynomials have
no terms below `D`:

```
σ f(ẑ) − 2^d ẑ′,       2^d V̂′ + V̂ A,       I − Û V̂.
```

The sign follows from `2^d h = σ`. Write `|p|₁` for coefficient mass,
`jet(p) = |p|₁ + |∂src p|₁`, and `dbl` for doubling all variables.
Every surviving source monomial contributes at least `2ᴰ` times as
much mass after doubling. Thus `|p|₁ ≤ 2⁻ᴰ |dbl p|₁`. For coefficients
bounded by `L 4⁻ʲ`, both ordinary and doubled first jets are bounded by
`4L`, since `∑ (1+j) 2⁻ʲ = 4`. Also `|dbl(∂src p)|₁ ≤ jet(dbl p)`.
Only one derivative is charged.

[JetCost](../ThreeBody/JetCost.lean) bounds the doubled expressions
by fixed sums, products, powers and maxima in `2^d` and
`B = max(A₀,4R/δ)`, where `A₀ = max(3,4R,∑ |massᵢ|)`.
[JetQuadratic](../ThreeBody/JetQuadratic.lean) separately propagates
the base, full change and first-order remainder through multiplication.
For every rational `|s| ≤ 1` this bounds the nonlinear residual in
the independent error variables by `K s²`, with `K` depending only
on `A₀`. [JetLocal](../ThreeBody/JetLocal.lean) assembles all ten
fields; `JetUniform` absorbs these fixed expressions into one exponent.

## Scope and checks

The [prior comparison](../PRIOR_WORK.md#tb-75--reference-residuals-in-coefficient-norm)
links the variational enclosure and weighted convolution precedents.
The additional step here is to cancel the actual undamped inverse
residuals in formal series before bounding their finite coefficient mass.

`lake build` and `lake env lean Play.lean` pass. All 97 new public
theorems were checked for axioms (at most `propext`, `Classical.choice`,
`Quot.sound`). A separate Lean check specializes `local_jets` to
[TB-73's `JetLaw`](https://github.com/stefan-ernst/three-body/blob/634e533b9bb3342df4b31b5d732267bcb61e1ae1/ThreeBody/PredictionPhysical.lean)
with `R = 2^k+1`, `u = t⁴`, `J = Cell.loss m n R`, `g = t²`.

This resolves the reference estimate. Constructing the physical tubes
and bounding actual machine execution of the trial remain separate.
The theorem gives no unconditional fast prediction for arbitrary
bounded or oscillatory motion.
