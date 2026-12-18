# R16-cell · Which analytic data does the learner actually need?

[Register](../RESEARCH.md) · [R16-P](R16-P.md) · [R16-learn](R16-learn.md) ·
[Prior work](../PRIOR_WORK.md#tb-74--local-polynomial-data-for-the-undamped-lift)

**[Version 1, 18 December 2026](https://github.com/stefan-ernst/three-body/blob/e0c134377e790cb95ae56145c82e3a9d3471827f/research/R16-cell.md) (TB-74).** Do bounded real one-cell
solutions, the real flow identities and the same complex tubes used
for (P) imply the learner's local polynomial, endpoint and true
launch-derivative assumptions? The learner perturbs all 21 coordinates
independently, even at starts where the three reciprocal lengths no
longer match the positions.

**Yes, in Lean.** Import `ThreeBody.CellVariation`. In namespace
`ThreeBody.BlockLearn.Cell`, [learner](../ThreeBody/CellVariation.lean)
proves `F.Analytic q ∧ F.Variation (slope F)` for the **same** data
`F`. These are two of the inputs of
[`Uniform.Horizon`](../ThreeBody/BlockUniform.lean). The proof applies
to the undamped spatial lift with either time direction. No KAM or
normal-form assertion is used to derive the local Taylor formula.

## Quantifiers and inputs

Use sup norms. Fix chart constant `m`, dyadic depth `d ≤ m`, input
scale `2^box` and chart half-width parameter `r ≥ 2⁻ᵐ`. There is a
single natural polynomial `Q` of degree at most two. For every
`n ≥ 20m+10`, `2u ≥ (n+1)²`, rational query `q`, mesh and flow,
let `D = 16u`, `s = 4u`, `h = q.σ / 2^d`. The horizon is `2ⁿ |h|`.
Assume:

1. `2^box+1 ≤ R ≤ 2ⁿ` and [Safe](../ThreeBody/CellLift.lean):
   `5 |h| S R⁵ ≤ 1/4` where `S` sums the absolute monomial
   coefficients of the 21 unscaled field components. For fixed
   masses and `R ≥ 1`, `Cell.depth` gives a single sufficient depth
   for all larger depths, signs, starts and Taylor orders.
2. [Motion](../ThreeBody/CellData.lean): the initial mesh point is
   `BlockArc.graph` of the input (positive reciprocals for distinct
   positions). The time-zero flow is the identity, mesh transport
   is exact and flow composition holds
   for admissible times on every closed start ball of radius `2⁻ˢ`.
   From each such start before the last mesh point there is a
   solution on `[0,1]` of `z′ = h field(z)`, bounded by `R`, ending
   at the specified one-step image. `Motion.at_mesh` specializes to
   exact adjacent mesh points.
3. [Chart.Tubes](../ThreeBody/ChartPromise.lean) at tracking
   `ρ ≤ 2^m / (2ⁿ |h|)⁴`, as in [R16-P](R16-P.md). Inputs here
   are scaled; outputs and all local polynomial arguments are
   unscaled.

The degree and log-height budgets for the long maps are both
`Q(n+4u)`. For the local polynomials they are **`5D+1` and `0`**.
The latter bounds absolute coefficient size, not denominator bits.
The data use `M = R+1`, tail constant `R` and
`J = R / δ²`, `δ = 2^(-3n-2m-4)`. The reserve `g` is arbitrary.
`Cell.margins` proves `J+1 ≤ 2^(2u)`. Bounds for the learner's
internal rational arithmetic are a separate question.

## A common derivation for every start

Let `v` be the step-scaled polynomial vector field and let `L`
be the derivation taking `Xᵢ` to `vᵢ`. Use

```
Pⱼ(p) = Lʲ p / j!,           Aₓ(p) = ∑ⱼ Pⱼ(p)(x) Tʲ .
```

[`CellLie.transform`](../ThreeBody/CellSeries.lean) is a ring
homomorphism into formal power series. Indeed `∂ Aₓ(p) = Aₓ(Lp)`.
At order zero multiplicativity is evaluation. At order `j+1`
compare the order `j` coefficients of the two derivatives, use
both Leibniz rules and the induction hypothesis for arbitrary
polynomials, then cancel `j+1`. Applied to the
[actual field](../ThreeBody/BlockArc.lean) this proves exactly the
formal ODE used by [`Cell.coefficients`](../ThreeBody/BlockTaylor.lean).
The executable program still uses rational convolutions.

Write `|p|₁` for the coefficient one-norm. Expanding the derivation
on each monomial gives

```
|Lp|₁ ≤ |p|₁ deg(p) maxᵢ |vᵢ|₁,      deg(Lp) ≤ deg(p)+5.
```

The [degree and mass bounds](../ThreeBody/CellLie.lean) hold
before evaluation. Dividing by `j+1` cancels the linear degree
factor. For `p = Xᵢ` the resulting bounds are

```
deg Pⱼ ≤ 5j+1,       |Pⱼ|₁ ≤ (5 |h| S)ʲ,
|Pⱼ|₁ R^(deg Pⱼ) ≤ R 4⁻ʲ .
```

The last expression controls evaluation throughout the real or
complex box. On a real segment the constant-vector derivation in
the displacement direction costs at most another degree factor
times the sup distance, giving Lipschitz constant `5R` for every
order.

For the endpoint, differentiate a **finite** expression along any
bounded one-cell solution:

```
d/dt ∑_{j=0}^D (1−t)ʲ Pⱼ(z(t)) = (1−t)^D (D+1) P_{D+1}(z(t)).
```

All lower orders cancel. The [mean value bound](../ThreeBody/CellBound.lean)
gives error at most `R 2⁻ᴰ`, including `D=0`. Thus
[`Safe.expansion`](../ThreeBody/CellLift.lean) needs no hypothesis
on the Taylor series or the analyticity of a supplied trajectory.

## True derivatives on the stencil

Fix one tracked graph point for the whole enlarged zone. Both
scaled starts lie in the inner quarter of its complex flow ball.
Cauchy's inequality and the convex mean value theorem give a
[Lipschitz constant](../ThreeBody/CellTube.lean) `2^(3n+2m+1)`
on the half-ball. Scaling the inputs is nonexpansive.

One subtlety is the order of choices. Asking the cell bound `R` to
dominate the crude complex estimate `2^m` would feed the chart
constant back into the required step depth, even though `m ≥ d`.
Instead [restrict the complex launch line](../ThreeBody/CellLine.lean)
to `|w| ≤ 4δ`. It stays in the half-ball and the flow changes by at
most one. The exact image of launch is a mesh point, so the image
of this disk fits `2^box+1 ≤ R`. This works for each label duration.

The true order-`j` scalar label therefore extends to the disk with
bound `R 4⁻ʲ` (use `j=0` for an endpoint). [Cauchy twice](../ThreeBody/CellStencil.lean)
on smaller disks, followed by real restriction, bounds its launch
derivative by `R 4⁻ʲ/δ` and its change from the derivative at zero
by `J t` for `0 ≤ t ≤ 2^(-6u-1)`. These are derivatives of the true
labels, never of the approximating polynomials for the long flow.

**Remaining work.** The [reference residuals and inverse identity](../ThreeBody/BlockReference.lean)
in `Form.Local` concern polynomials in cell time and the transported
fundamental matrix. They do not follow merely by inserting a scalar
endpoint error in a coefficient norm. The physical construction of
`Motion` and `Tubes`, and the full cost of executing the trial
program, also remain independent obligations.
