# R20d-frame · A vertical error bound through alignments

Version 1 · TB-179 · 20 December 2026 · [Register](../RESEARCH.md) ·
[Comparison](../PRIOR_WORK.md#tb-179--a-curvature-test-on-a-bounded-variation)

[R20d-tide](R20d-tide.md) found an obstruction for one scalar tide.
What if we use the three labelled directional tides and their signed
rates? There are two answers:

* In space they encode the entire centered state up to global inversion.
  This is a local change of data, not a way to find a distant state.
* On compact planar motion they give a short quadratic error bound
  on **all four centered vertical directions**, even for changing
  shape and through collinear configurations. At zero angular momentum
  the bound works for every date. With uniform margins it also works
  when angular momentum is sufficiently small for the requested date.

## 1. Recovering the local data

Use `G=1`, known positive masses, and ordinary spatial states. For a
relative displacement `d` let `v=d′`, `r=|d|`. From the off-diagonal
acceleration derivative remove the source mass to get

```
D = s (I − 3 d dᵀ/r²),       s = r⁻³.
```

Indeed the force from body `j` is `mⱼ d/r³` with `d=qⱼ−qᵢ`.
With the opposite Jacobi sign reverse the block first. Rates refer
to a fixed inertial basis and physical time. Since the eigenvalues
are `s,s,−2s`, recover `s=√(tr(D²)/6)` and
`s′=tr(DD′)/(6s)`. Differentiate `d dᵀ=r²(I−D/s)/3` using
`r′/r=−s′/(3s)`. This gives `P=d dᵀ` and `Q=v dᵀ+d vᵀ`.

Choose a largest diagonal entry of `P`, take a signed square root
and recover the remaining components from its column. Then
`v=(Qd−d tr(Q)/2)/r²`. Each edge admits just the simultaneous
sign change of `d,v`. Edges `01,12,02` obey `d₀₁+d₁₂=d₀₂`.
The first two signs must agree: opposite choices would force one
edge zero. This works even on a line. One can select the relative
sign by comparing the two squared residuals for the third dyad:
the two candidate dyads differ by `2(deᵀ+edᵀ)` for adjacent edges
`d,e`, with squared Frobenius norm `8(|d|²|e|²+(d·e)²)`.
Remove the mass center and center velocity to finish reconstruction.

Thus a rule using arbitrary signed directional data could implicitly
use almost the whole state. The substantive test is whether an explicit
short formula works **without** solving an auxiliary transport problem.

## 2. A rotation frame in phase space

Fix a plane, centered positions and velocities, and a compact invariant
set of ordinary planar states. Use orthonormal axes in the plane.
In body coordinates multiply entries by `√mᵢ` and take an orthonormal
basis perpendicular to `(√mᵢ)ᵢ`. Each scalar coordinate now has two
position and two velocity entries. The acceleration matrix on this
two-dimensional centered space is symmetric: before restriction its
off-diagonals are `√(mᵢmⱼ)/rᵢⱼ³` and its diagonals are
`−Σ_{j≠i} mⱼ/rᵢⱼ³`. Call the restriction `H`.

Write `u,v` for the two horizontal phase columns in `ℝ⁴`, `F=[u v]`,
and `ξ` for a vertical variation. With `J(q,p)=(−p,q)` set

```
L = [ 0 I ; H 0 ],     F′ = L F,      ξ′ = L ξ,
W = (JF)ᵀ,             K = W F = [ 0 j ; −j 0 ].
```

Here `j` is the signed physical angular momentum about the normal.
The vertical derivative of each squared gap vanishes on the plane.
Consequently there is no extra derivative-of-force-coefficient term
in this variational equation. Symmetry of `H` gives `LᵀJ+JL=0`,
so `Wξ` and `K` are conserved. For either sign of a short step, the
true vertical transport `U` satisfies `UF=F₊` and `W₊U=W`.
These identities do not require a return, frequencies or a torus.

Let `G=FᵀF`, `Δ=det G`. **`Δ` is uniformly positive.** If `F` lost
rank, all positions and velocities would lie on the same fixed line.
Uniqueness preserves that line. Before collision the order cannot
change. The separation of the two extremes has second derivative
at most `−(m_left+m_right)/diameter²`, using a uniform diameter
upper bound on the compact set. This contradicts positivity for
all future time. Compactness now gives a positive minimum. The
argument also applies on finite windows if a rank margin is supplied
separately. A position alignment alone need not cost anything.

For instance the [Chenciner–Montgomery eight](https://arxiv.org/pdf/math/0011268)
has zero spin, changing shape and repeated alignments. Its compact
periodic curve qualifies for the vertical estimate. This uses the
existence theorem, not a rounded launch or any claim of rationality.

## 3. Four directions, with a quantified spin allowance

Work with a positive lower margin on `Δ−j²`, automatic at zero spin.
Define the following matrices **at the local state**:

```
B = JF G⁻¹,     A = (adj(G) Fᵀ + K W)/(Δ−j²).
```

Then `AF=I`, `A JF=0`, `WB=I`. For example `K²=−j² I`,
`FᵀJF=−K`, and `adj(G) K=K G`. Applying `A` and then `W`
to a zero combination shows `[F B]` is invertible. In particular

```
a = Aξ,     w = Wξ,      ξ = F a + B(w−Ka).
```

The two entries of `w` are essential: bounding only the coefficients
of a rigid tilt would miss half the initial data. Reversing the global
sign in §1 negates `A,W` together and has no effect on either norm.

Fix an upper bound `h₀>0` on the short step. There is a constant
`C≥1` such that `‖A₊ U B‖ ≤ C |h|` for `|h|≤h₀`. At zero the
product is `AB=0`; at intermediate time its derivative is
`(D_f A + A L) U B`, where `D_f` differentiates along the base
Newtonian field. Thus one may take

```
C ≥ sup ‖D_f A + A L‖ · exp(h₀ sup ‖L‖) · sup ‖B‖ .
```

All suprema are static. This argument uses only a bounded short
interval, with the same estimate backward. It gives a uniform constant
across sets with common compact bounds, clearance and frame margin.

**One-step theorem.** For any signed date `T`, integer `N≥1`,
`h=T/N` with `|h|≤h₀`, put `R=64 C max(1,|T|)`. Require
`R |j| ≤ 1` everywhere on the carrier. Then the positive form

```
Q(ξ) = |Aξ|² + R² |Wξ|²
```

satisfies `Q₊(Uξ) ≤ (1+1/(8N)) Q(ξ)` at every start. Indeed

```
a₊ = a + A₊ U B (w−Ka),        w₊ = w,
|a₊| ≤ |a| + (|a|+R|w|)/(64N).
```

Squaring and using `2xy≤x²+y²` gives the claim. The number of
subdivisions does not tighten the angular-momentum restriction.
Iteration costs at most `exp(1/8)` in this squared length. The
reconstruction formula bounds `|ξ|² ≤ C₁ Q(ξ)` uniformly and
`Q(ξ) ≤ C₂ R² |ξ|²`. In ordinary coordinates the resulting growth
bound is **linear** in `1+|T|`, not uniform in time. Exact zero spin
works at all dates; this estimate does not cover arbitrarily large
dates for a fixed nonzero spin.

## 4. Scope for prediction

On a compact analytic planar carrier as in [R20d §2](R20d.md#2-the-spatial-statement),
retain the full vertical block (center and reciprocal graph constraints,
no additional vertical restriction). The tangent is planar; the
vertical reciprocal variation is zero. In the physical quotient,
vertical and planar transport split by reflection symmetry. Via
the graph identification the vertical form extends using fixed
linear projections and the analytic local formula. A constant
rescaling supplies the lower norm bound. Positive real margins
extend to a fixed complex neighbourhood by compactness; continue
the quadratic expression bilinearly. Its log size is `O(1+log R)`.
At zero spin this supplies the vertical part of R20d's metric for
all queries. A compatible planar quotient form can be added by
direct sum. For small nonzero spin the estimate concerns only the
eligible dates, and needs common margins for uniform constants.

At a rational lifted probe use the local positions and velocities
directly. Fixed rational masses and basis choices require at most
a fixed algebraic extension. Alternatively §1 uses a fixed number
of bounded-degree roots and arithmetic operations. Given static
bounds, a rational overestimate of `C` can be fixed by bounding the
displayed rational expressions and their derivatives on those bounds.
The weight and local evaluation cost polynomial bit work in the
probe length, date length and requested precision on fixed margins.
No intermediate states or long derivatives are inputs. Establishing
the margins and finding a suitable carrier from an arbitrary launch
are different problems. Nothing here computes a distant tidal block.

**Adversarial scope.** A single exactly planar launch can already be
restricted to its plane. The result concerns the cost of retaining
vertical errors. It is not nonlinear stability of nearby 3D motions.
At zero spin it realizes the [R20d §6](R20d.md#6-what-buys-a-short-normal-energy)
flag explicitly. The finite spin allowance prices the loss of exact
isotropy. Neither part treats an arbitrary planar normal equation or
generic nonplanar coupling. State width, planar control and efficient
static neighbourhoods are still needed for the R20d search.

[Lean](../ThreeBody/TidalFrame.lean) checks sign synchronization
from dyads and their rates, the phase Gram identity, coefficient
formula, Wronskian derivative, positivity and short-step gain under
explicit linear hypotheses. The [contract](../scripts/contracts/TidalTilt.lean)
states the latter using transported columns and a weight independent
of subdivision. The physical reduction, frame margins, static shear
bound, analytic extension and bit accounting are paper arguments.

**Next question.** At fixed nonzero spin the exact residual
`b=w−Ka` obeys `b₊=(I−K A₊ U B)b`. Can a local positive form
control these two entries on changing-shape carriers beyond the
inverse-spin horizon, without supplying long products?

**Follow-up.** [R20d-cycle](R20d-cycle.md) answers this for the
planar rotating eight near zero spin by using one bounded return.
