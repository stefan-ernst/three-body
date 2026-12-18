# R16-kam · From the secular jet to physical five-tori

[Register](../RESEARCH.md) · [R16d v2](R16d.md) ·
[Prior work](../PRIOR_WORK.md#tb-71--from-the-cylinder-theorem-to-spatial-five-tori) ·
[Generator comparison](../PRIOR_WORK.md#tb-79--realizing-the-spatial-quartic-generator)

**[Version 9, 18 December 2026](https://github.com/stefan-ernst/three-body/blob/f1d33d259bcd14465f641adb8bdf53da771177b6/research/R16-kam.md) (TB-79).** Can we prove the spatial
planetary existence theorem for the fixed unit-Kepler chart in Lean?

**Yes.** [newtonian_five_tori](../kam/SpatialKAM/Newtonian.lean)
has only the positive mass cap as input. This version derives the two
[mixed limits](#mixed-traces) by retaining both spin factors inside a
jointly analytic mean. [TB-73](https://github.com/stefan-ernst/three-body/blob/79396473da21b8311b3fd5a167657a8d1005259a/research/R16-integration.md#version-8-closing-the-proof)
also completes version 6, separating the spin drift and using a C²
extension at zero ratio. That proof supplies the downstream theorem on main.

**History.** [Version 1](https://github.com/stefan-ernst/three-body/blob/5f9ceeb923a5ba24516a1eaa023a8fd0cda33093/research/R16-kam.md)
needed matching `d : Secular` and `A : Chart d`.
[Version 2](https://github.com/stefan-ernst/three-body/blob/dcd3b37803a9caf4a58dcd8b479a785d7603c641/research/R16-kam.md)
constructed the unnormalized spatial chart, including its canonical
differential and Newtonian vector field.
[Version 3](https://github.com/stefan-ernst/three-body/blob/0e317fba6f1da22f4791ff1453ab20ddcc13387d/research/R16-kam.md)
reduced the average to the mutual potential and derived the sixth-order
bound from two derivative orders at zero.
[Version 4](https://github.com/stefan-ernst/three-body/blob/82bc2891bdd110be4c65f4fd0683113fab3e6c35/research/R16-kam.md)
diagonalized the spatial quadratic term, bounded the degree-four divisors
and isolated the inclination contribution to the quartic.
[Version 5](https://github.com/stefan-ernst/three-body/blob/808eba7bdfe4bd6f1cc2a6a4be6dcc49d8ad2619/research/R16-kam.md)
reduced the two derivative tests to a canonical change and a cubic
displacement equation.
[Version 6](https://github.com/stefan-ernst/three-body/blob/3e3098dc61228dd9de68be483144f511195ce587/research/R16-kam.md)
constructed that change from the [inclination coefficients](#spatial-torsion),
solved the homological equation and computed the torsion matrix.
[Version 7](https://github.com/stefan-ernst/three-body/blob/f062695bd7a8d754aedb68fbf9b67a00f146d6eb/research/R16-kam.md)
proved the [pure inclination limit](#pure-inclination) directly
from the Newtonian integral.
[Version 8](https://github.com/stefan-ernst/three-body/blob/167631e3b648125c7dc741db5873565aed7371a8/research/R16-kam.md)
constructed the seven analytic coefficients for all slow directions.

**Statement.** For every
real `cap > 0` there is a rational `0 < q < cap` such that the masses
`(1,q,q)` admit a Borel set of positive twelve-dimensional volume in
relative position and velocity space. Every point belongs to a whole
analytic five-torus in this set. Its period-one parametrization is
immersive and injective modulo periods. The flow is translation by
a Diophantine vector with an integer exponent, in physical time.
The axial component of angular momentum is positive at every phase.
The centered trajectories satisfy [ThreeBody.Solves](../ThreeBody.lean)
on all of ℝ. No orbit, torus or frequency is supplied.

This is the existence input used in the positive-measure application
of R16d. The later [Bounemoura–Farré normalization](https://arxiv.org/abs/2105.01297)
near each torus, approximation, constructor and cost are separate.
Neither a rational point on a torus nor a prediction algorithm follows
from this result alone.

## The checked spatial chart

[RPS.raw](../kam/SpatialKAM/RPS.lean) implements the two-planet
inverse of [Chierchia–Pinzari (CP), §§4–5 and Appendix A](https://www.mat.uniroma3.it/users/chierchia/REPRINTS/Invent11.pdf)
with unit Kepler masses. Positions precede momenta in Lean. Two
LeanPool planar Poincaré maps take longitudes, fast actions and
eccentricity pairs. Write `a,b` for the resulting positive angular
momenta `Iᵢ−Γᵢ`, `u,v` for the mutual and passive pairs, `r=|u|²/2`,
`G=a+b−r`. The domain requires `r < 2 min(a,b)` and `|v|²/2 < 2G`.

- [Tilt](../kam/SpatialKAM/Tilt.lean) proves the CP (4.8) rotations
  preserve dot and cross products. The two opposite inner tilts
  balance exactly to `G e₃`. [Inclination](../kam/SpatialKAM/Inclination.lean)
  recovers `a,b,G` as spin lengths and `v` from the transverse
  total spin. Undo the common tilt, read `u` from the first spin,
  then undo the inner tilts. [Regular](../kam/SpatialKAM/Regular.lean)
  proves this left inverse analytic even when both pairs vanish.
  Differentiating recovery gives rank. LeanPool supplies the planar
  lattice fibers and the regular circular limit. Total axial momentum
  is `I₀+I₁` minus the four oscillator actions.
- [Primitive](../kam/SpatialKAM/Primitive.lean) and
  [Canonical](../kam/SpatialKAM/Canonical.lean) prove symplecticity
  without polar coordinates. For frozen states with spin sum `G e₃`,
  pairing the states rotated by `T(w,c,s)` with the same states
  rotated by `T(w',c',s')` gives
  `G (cc' w·w' + ss') (w₂ w'₁ − w₁ w'₂)`.
  On the diagonal the wedge vanishes, so only the coefficient `2Gc`
  multiplies its differential. The two inner coefficients sum to
  one; the outer coefficient is one. Differentiate the resulting
  identity for `p·dq−q·dp` and subtract the reversed directions:
  the symmetric second derivatives cancel. Compose with LeanPool's
  `poincare_symplectic` on the two planar blocks.
- [Window.safe](../kam/SpatialKAM/Domain.lean) covers the closure
  of the entire longitude cylinder and closed passive disc for
  `0 < R`, `R² < l₀`, `lᵢ < uᵢ`, `4u₀ < l₁`. For example take
  `l=(1,9)`, `u=(2,10)`, `R=1/2`. Gram and energy give
  `(Iᵢ−Γᵢ)² ≤ 2|xᵢ| ≤ 4Iᵢ²`; the outer radius is strictly larger
  than the inner one regardless of the different inclinations.

In CP (2.1) write `xᵢ = Xᵢ − X₀`, `yᵢ = pᵢ/μ` in the center frame.
The scaled Hamiltonian for positive μ extends as

```
Σ (|yᵢ|²/2 − 1/|xᵢ|) + μ (|y₁+y₂|²/2 − 1/|x₁−x₂|).
```

This is the moving-Sun split of
[KAM-dev's planar assembly](https://github.com/scottnarmstrong/KAM-dev/blob/b6af80d73f92877f6320683c2a85987b5d765b6b/KAM/Planetary/PlanarAssembly/Data.lean)
applied in space. CP puts the self kinetic corrections into the
Kepler masses `Mᵢ=1/(1+μ)`, `m̄ᵢ=1+μ`. Here the common rotation
cancels from both interaction terms. [Hamiltonian](../kam/SpatialKAM/Hamiltonian.lean)
proves the exact pullback to `H₀+μP` with one fixed analytic,
periodic `P = RPS.perturbation`, evaluated at passive zero.
[Push](../kam/SpatialKAM/Push.lean) differentiates the inverse
radii and tests the result against `ThreeBody.accel`. On admissible
collision-free inputs the differential sends `(X_{H₀+μP},0)` to
`canonicalField μ` for **every real μ**.

## The checked average

Let `x₀,x₁` be the **planar** Kepler positions at longitudes `t₀,t₁`
with the two eccentricity pairs, and `u` the mutual inclination pair.
For `a,b,r` as above, [RelativeTilt](../kam/SpatialKAM/RelativeTilt.lean)
proves the upper-left block in CP (B.18)–(B.26) directly. The squared
distance in space and its potential mean are

```
c = (2(a+b) − r)/(4ab)
D = |x₀−x₁|² + 2c (u·x₀)(u·x₁)
V(I,p,q) = (2π)⁻² ∫_[0,2π]² −1/√D dt₀ dt₁.
```

`Window.radicand_pos` proves `D > 0` on the closed domain. The
kinetic energy of the momentum sum equals the planar value minus
`c (u·y₀)(u·y₁)` for the two planar momenta. Unlike a planar dot
product, this involves mixed components. Each projection has zero
mean by LeanPool's `integral_pmom`, so `avg_two` gives zero for
their product. Its `lemma64` gives the planar squared sum including
circles. [Average](../kam/SpatialKAM/Average.lean) checks continuity
and integrability and proves that the fixed split contributes
exactly `K(I) = 1/(2I₀²) + 1/(2I₁²)` in addition to `V`.

For an analytic canonical change `ψ` preserving both fast actions,
the Hamiltonian field of every linear combination of those actions
is fixed by `Dψ`. Integrate along a straight longitude line:
`ψ(z+longitude t) = ψ(z)+longitude t` for **every real** `t`.
Thus `ψ` takes slow pairs `z=(p,q)` to `s(I,z)` read at zero
longitude, and shifts the angle cell by a constant for fixed `I,z`.
[Change.average](../kam/SpatialKAM/Longitude.lean) proves CP n.49
in the fixed split using translation of the periodic cell:

```
secularAverage(P ∘ ψ)(I,z) = V(I,s(I,z)) + K(I).
```

Preservation of the sum of the slow actions transports the simultaneous
oscillator field. At time π this gives `s(I,−z)=−s(I,z)`. Shifting both
longitudes by π negates both Kepler positions under eccentricity reversal,
and `D` is unchanged when `u` is also negated. [Parity](../kam/SpatialKAM/Parity.lean)
proves `V(I,s(I,−z))=V(I,s(I,z))` for all three slow pairs.

## The first canonical change and the spatial jet

[Window.frame](../kam/SpatialKAM/Frame.lean) extends LeanPool's
[`p11cRotationLift`](https://github.com/LeanPool/lean-pool/blob/44167a341e1a72c107bf50790045832b41a12247/LeanPool/FixedSunPlanetaryKAM/Planetary/PlanarTorsion/Frame.lean)
by the identity on the mutual pair. It includes the longitude correction
from differentiating the horizontal frame with respect to the actions.
The symplectic form splits into the planar form and one extra pair.
Preservation of the sum of the three squared pair lengths sends the
discs of radius `R/2` into those of radius `R`. This gives a `Change`
on **every** window above. Its slow map is linear at fixed `I`; write
`w = rotated I z`. Let `F(z) = V(I,w)`.

[Horizontal](../kam/SpatialKAM/Horizontal.lean) identifies the integrand
at zero mutual inclination with LeanPool's `p11cHatFix` at unit masses.
The rotated horizontal jet through order five follows from `p11cB_R_jetEq`.
For an arbitrary ray `s w`, let `u` be the inclination pair of `w`,
`d` the planar distance at the scaled eccentricities, and `D` the
**squared** spatial distance. The two planar positions and the coefficient
`c` above depend on `s`. Define

```
L = c (u·x₀)(u·x₁),      D = d² + 2 s² L,
A(s) = ⟨2 L / (√D d (√D+d))⟩.
```

[Ray.split](../kam/SpatialKAM/PolarRay.lean) proves the exact germ
`F(sz) = F_horizontal(sz) + s² A(s)` by rationalizing the potential
difference. The quotient stays regular at zero. The proof of `C⁴`
for `A` uses the compact longitude cell and the open set of scales
for which the ray stays inside the discs.

At zero, put `a = I₀²`, `b = I₁²` and `e(t) = (cos t, sin t)`.
For `θ = t₀−t₁` the mean of `(u·e(t₀))(u·e(t₁))` over the common
angle is `|u|² cos θ / 2`. [Circle](../kam/SpatialKAM/Circle.lean)
integrates the first harmonic against the inverse cube of the
separation. LeanPool's `laplaceDef` is the **mean** of the cosine
times the kernel. This gives

```
A(0) = ((I₀+I₁)/(2 I₀ I₁)) a b⁻² laplaceDef(3/2,1,a/b) |u|²/2.
```

The coefficient of `|u|²/2` is exactly `−2 trace(p11cQ)`. Thus if
`x < y < 0` are twice the ordered horizontal eigenvalues, the full
frequency vector in oscillator units is `ω = (x,y,−x−y)`.
For each interior action and **every** direction `z`,
[Window.spatial_jet](../kam/SpatialKAM/SpatialJet.lean) proves

```
D²F(0)[z,z] / 2     = ω·J(z),
D⁴F(0)[z,z,z,z] / 24 = p11cQuartic(coefficients, horizontal w) + A″(0)/2.
```

[Window.divisors](../kam/SpatialKAM/Spectrum.lean) gives one `δ > 0`
on the compact action box for `|k·ω|` whenever `k ≠ 0`, `Σ kᵢ = 0`
and `Σ |kᵢ| ≤ 4`, precisely the indices in CP (7.17). If `k₂=0`
use `y−x`. Otherwise reverse the sign if necessary to get `k₂≥1`.
Then `k₀≤k₂` and `k·ω = (k₂−k₀)(y−x)−3k₂y ≥ −3y`. Minimize
`min(y−x,−3y)` by continuity. Herman's all-ones relation holds
exactly and is outside this index set.

## Spatial torsion

**Proved: `Nonempty SpatialKAM.RPS.InclinationJet`.** Take one
`I*` with `0 < I*₀` and `4 I*₀ < I*₁`. In the diagonal frame write
`A,B,C` for the squared norms of the three slow pairs and `D,E,F`
for their dot products `01,02,12`. The horizontal term is
`c₀A²+c₁B²+c₂AB+c₃D²+c₄AD+c₅BD` with known analytic `c(I)`.
[Axial.analytic_coeffs and Axial.expansion](../kam/SpatialKAM/AxialGram.lean)
give seven functions `dᵢ(I)` analytic at every `0 < I₀ < I₁` and
prove for each such action and all directions `z`,

```
½ (d/ds)² Ray.coeff I (rotated I z) 0
  = d₀AC + d₁BC + d₂CD + d₃E² + d₄F² + d₅EF + d₆C².
```

The only remaining test in `Axial.realization` is `det β(I*) ≠ 0`
for the explicit symmetric matrix

```
    [ 8c₀        4c₂ + 2c₃   4d₀ + 2d₃ ]
β = [ 4c₂ + 2c₃  8c₁         4d₁ + 2d₄ ].
    [ 4d₀ + 2d₃  4d₁ + 2d₄   8d₆        ]
```

**Separated-axis route.** Set `I=(t,1)` and let `t → 0⁺`. Divide
on both sides by `diag(t,t²,t)`. [PlanarLimit](../kam/SpatialKAM/PlanarLimit.lean)
identifies the upper block with LeanPool's `p11cBeta` via the spectral
projector. The imported relative error theorem at axes `(t²,1)` gives
scaled entries `3/4, −9/4, −3` in the limit. It now suffices to show

```
(4d₀+2d₃)/t² → 3,    (4d₁+2d₄)/t³ → 9/4,    8d₆/t² → −3/4.
```

[SpatialLimit](../kam/SpatialKAM/SpatialLimit.lean) proves these
three limits imply `det β/t⁸ → −27/16`, hence eventual nonvanishing.
All three limits suggested by CP (8.6–7) are proved directly for
the fixed chart. [inclination_jet](../kam/SpatialKAM/Newtonian.lean)
selects an action and `quartic_step` constructs the normalization.

### Analytic Gram expansion

[AnalyticMean](../kam/SpatialKAM/AnalyticMean.lean) proves joint
analyticity of the two-longitude mean from real analyticity at each
point over the central parameter. In finite-dimensional linear
coordinates complexify on a tube about the compact cell. Translate
the real cell by a common small complex increment, integrate
holomorphically, then restrict to the real parameter slice.

[Axial](../kam/SpatialKAM/Axial.lean) fixes the projector onto the
first coordinate. Its kernel has weight `U` equal to `relativeCoeff`
at pole `(r,0)` times the product of the first coordinates of the
two positions. Use `D²=d²+2r²U` and average `2U/(Dd(D+d))`. Write
`J(p,q,r)` for half its Hessian on the diagonal at zero, where
`p,q` are the two horizontal momentum and position vectors.

[AxialSymmetry](../kam/SpatialKAM/AxialSymmetry.lean) rotates the
pole to `(r,0)` by the same angle that rotates each horizontal pair
and translates both longitudes. Cell invariance gives the original
inclination correction as `r²J` on the aligned inputs. This needs
no division by `r`. Negating the longitudes flips `p` and preserves
the kernel; the sign of `r` also drops out. The parallelogram identity
therefore splits `J` into `J(p,0,0)+J(0,q,0)+r²J(0,0,1)`.
Evaluate both binary forms on the frame columns and their sum.
The three coefficients of the first form give `d₀,d₁,d₂`; the
second form minus the first gives `d₃,d₄,d₅`; `J(0,0,1)` gives `d₆`.
In particular each mixed column entry is
`2(J(v,0,0)+J(0,v,0))` for the corresponding frame column `v`.
`Axial.five_tori` needs just the two limits of these explicit traces.

### Mixed traces

Let `v` be either frame column. Rotate the first projected term by
π/2 in both longitudes. Adding the two orthogonal projections produces
the dot product. Set `x = s v₀/√t, y = s v₁`, let `X,Y` be the two
unit-axis positions at `x,y`, and write `K(x)=1−x²/2`. The actual
positions are `t²X,Y`. [Mixed.scale](../kam/SpatialKAM/MixedScale.lean)
identifies the sum of the two axial means near `s=0` as `t³ B/2`, where

```
d = |Y|, D = |t²X−Y|, P = X·Y,
B(t,x,y) = (1/K(x)+t/K(y)) mean[P (D⁻³−d⁻³)/t²].
```

The subtraction is exact. [UnitOrbit](../kam/SpatialKAM/UnitOrbit.lean)
proves that `Y/d³` has mean zero: in eccentric longitude `F`, put
`e=y√(1−y²/4)`, `J=1−e cos F`. Including the Jacobian, the integrand
is the derivative of `(sin F,−K(y) cos F)/J`. The longitude means
separate. [MixedKernel](../kam/SpatialKAM/MixedKernel.lean) rewrites
the divided difference including `P` as

```
P (2P−t²|X|²) (D²+Dd+d²) / ((D+d) D³ d³).
```

This is analytic near the central cell even at `t=0`, where it gives
`3P²/d⁵`. On each coordinate axis one orbit is circular. Integrate
that partner to get `3/2` times the mean of `|X|²` or `|Y|⁻³`.
[RadialMean](../kam/SpatialKAM/RadialMean.lean) transforms these to
the eccentric-longitude means of `J³` or `J⁻²`. Both equal
`1+u²g(u)` with `g` analytic and `g(0)=3/2`, where `u` is the
varying coordinate. Thus half the Hessian of `B` at zero has
[diagonal values](../kam/SpatialKAM/MixedDiagonal.lean) `3,9/4`:
the factor `1/K(x)` contributes `3/4` only to the first.

[MixedFrame](../kam/SpatialKAM/MixedFrame.lean) uses LeanPool's
`as_pi` at ratio `t²`: the squared second component of the lower
eigenvector is `O(t⁵)`. Its first component is nonpositive. Hence
`√t (v₀/√t,v₁) → (−1,0)` for column zero, and
`(v₀/√t,v₁) → (0,−1)` for column one. Apply the continuous half
Hessian to these moving directions. [Mixed.trace_eq](../kam/SpatialKAM/Newtonian.lean)
restores the factor `t³`, giving the limits `3,9/4` after division
by `t²,t³` respectively. No estimate on the off-diagonal is needed.

### Pure inclination

Take the direction with zero eccentricity components and unit pole
`(1,0)`. The eigenframe fixes this direction. It extracts exactly `d₆`
whenever the expansion holds. Write `s` for the slow ray parameter,
`φ` for the two longitudes, `P=cos φ₀ cos φ₁` and `d,D` for the
untilted and tilted distances. Now `U=t((1+t)/2−s²/8)P` and
`D²=d²+2s²U`. [VerticalKernel](../kam/SpatialKAM/VerticalKernel.lean)
proves the exact identity

```
2U/(Dd(D+d)) = U/d³ + s²t² K,
K = −2(U/t)²(D+2d)/(D d³(D+d)²).
```

Substituting the polynomial for `U/t` removes the singularity.
The mean of `K` is C² for `|t|<1/4, |s|<1` by uniform positivity on
the compact longitude cell. At `t=s=0`, it equals `−3/32` since
the mean of `P²` is `1/4`. The previously checked first harmonic gives
the coefficient of `s²` in the mean quotient:

```
V(t) = t² mean K(t,0) − (t/16) laplaceDef(3/2,1,t²).
```

LeanPool's `p11cAe_b1_lead` bounds the Laplace term by `O(t²)`.
[Vertical.limit](../kam/SpatialKAM/VerticalLimit.lean) therefore
proves `8V(t)/t² → −3/4` without any Gram expansion hypothesis.
`five_tori_of_mixed` combines this with the analytic expansion and
the two remaining mixed limits. The calculation at the pole supplies
only this coefficient; the resulting KAM implication is spatial.

## From the coefficients to a canonical change

[Gram](../kam/SpatialKAM/Gram.lean) recovers `c` by evaluating
LeanPool's rotated quadratic polynomial in `A,B,D` on the three
basis vectors and their pairwise sums. Write `u=p+iq`. The terms
left after subtracting `JᵀβJ/2` are the real parts of
`uᵢ conj(uⱼ) uₖ conj(uₗ)` with indices and amplitudes

```
0100   0111   0101   0122       0202   1212   0212
c₄     c₅     c₃/2   d₂+d₅/2    d₃/2   d₄/2   d₅/2.
```

[Modes](../kam/SpatialKAM/Modes.lean) constructs `G` by replacing
each real part by the imaginary part divided by `ωᵢ−ωⱼ+ωₖ−ωₗ`.
The indices pass `Window.divisors`. Differentiation along the
frequency rotation recovers exactly the oscillating part, and
simultaneous rotation differentiates to zero.

[Midpoint](../kam/SpatialKAM/Midpoint.lean) takes the full Hamiltonian
vector of `G(I,z)`, with slow component `X`. For an input `(I,λ,z)`
solve `z=m−X(I,m)/2` and return
`(I,λ+∂ᵢG(I,m),m+X(I,m)/2)` where `∂ᵢ` denotes the fast-action gradient.
The two endpoint differentials have the same symplectic product by
Hessian symmetry. The quadratic deficit difference vanishes by the
rotation identity. [Cubic](../kam/SpatialKAM/Cubic.lean) proves the
joint differential of either signed endpoint in `(I,m)` is the
identity at `(I*,0)`, so both have analytic local inverses.
[Generator.realization](../kam/SpatialKAM/Generator.lean) shrinks to
a closed action box and discs inside the inverse domains. The fast
angles are unrestricted. [MidpointJet](../kam/SpatialKAM/MidpointJet.lean)
gives the third derivative `6X(I,z)` on each slow ray. This exact
coordinate construction does not require a time-one flow.

**Intermediate `QuarticStep`.** Write
`Q(z)=ω·J(z)` and `H₄(z)=quartic I z` for the two terms just
computed, with `Jᵢ=(pᵢ²+qᵢ²)/2`. The construction supplies:

1. A second `Change` with outer radius `R` small enough that
   `(2R)² < l₀`. Its slow map on the ray `tz` is `g(t)`, at fixed `I`.
   It satisfies `g′(0)=z`.
2. A symmetric torsion `β(I)` with continuous nonzero determinant on
   the compact action box. For every interior `I` and every `z` we have

   ```
   H₄(z) + [Q(z + g‴(0)) − Q(z) − Q(g‴(0))]/6 = Jᵀβ(I)J/2.
   ```

The bracket divided by six is the cross term of `Q` with the cubic
displacement `g‴(0)/6`. The mean in `H₄` is evaluated **before** this
second change. The equation involves no fourth derivative of the new
map, no orbital solution and no unknown frequency vector.

**Why this suffices.** [Fourth](../kam/SpatialKAM/Fourth.lean)
specializes the ordered-partition chain rule to even `F` and odd `g`.
Odd derivatives of `F` and `g″(0)` vanish. Four partitions of type
`(3,1)` survive along with the all-singletons partition, giving

```
(F ∘ g)⁽⁴⁾(0) = D⁴F(0)[z,z,z,z] + 4 D²F(0)[z,g‴(0)].
```

[QuarticStep.normalization](../kam/SpatialKAM/QuarticStep.lean)
applies the new map first, then the canonical frame on the doubled
window. It proves the slow composition identity, derives oddness of
`g` from preservation of the deficit, polarizes the known Hessian,
and constructs `Normalization`. In particular the second change
preserves the quadratic coefficient. The input to
[Assembly](../kam/SpatialKAM/Assembly.lean) is now an intermediate result:

1. A `Change` on a window as above: an injective symplectic `ψ` on the
   inner cylinder, analytic on a neighborhood of its closure and mapping
   that closure into the original closed cylinder. It must preserve both
   fast actions and the sum of the three slow actions.
2. Frequencies `ω(I)` and a symmetric three-by-three torsion `β(I)`
   with continuous nonzero determinant on the compact action box.
   For each interior `I`, form

   ```
   E(z) = V(I,s(I,z)) − V(I,s(I,0)) − ω·J − (JᵀβJ)/2.
   ```

   The proof gives `D²E(0)[w,w]=0` and `D⁴E(0)[w,w,w,w]=0` for every
   slow direction `w`, the two tests in `EvenJet`.

[Remainder](../kam/SpatialKAM/Remainder.lean) proves the error estimate.
At each action, the analytic integrand of the literal average is smooth
on an open neighborhood of the product of the closed three-disc domain
and compact longitude cell. Mathlib's `ContDiffOn.parametric_integral`
gives six continuous derivatives of the mean on a neighborhood of the
closed slow domain. Subtract `K(I)` and the jet. The result agrees with
`E` on the open discs; parity gives zero derivatives at orders 1, 3, 5.
Bound the sixth derivative on the closure and apply Taylor on `t ↦ tw`
for `0 ≤ t ≤ 1`. This gives `|E(w)| ≤ C(I) ‖w‖⁶` throughout the discs.
`Normalization.sixth` puts `K(I)` back into the constant coefficient.

## What Lean discharges

- [Secular](../kam/SpatialKAM/Secular.lean) uses the fixed Kepler
  `−Σ 1/(2Iᵢ²)`. LeanPool's `PlanarAssembly.fast_diffeo` and `collar`
  involve only the two fast actions. The open inverse box extends
  from `l/2` to `u+1`. Compact minimization gives a uniform positive
  determinant bound. Analyticity of the fixed perturbation gives joint
  analyticity through zero and integrability over `[0,2π]²`.
  `C‖(p,q)‖⁶` gives little-o of order four, including at zero.
  The [actual imported theorem](https://github.com/LeanPool/lean-pool/blob/44167a341e1a72c107bf50790045832b41a12247/LeanPool/FixedSunPlanetaryKAM/Frozen/Planetary/Theorems/ProperlyDegenerateKAM.lean)
  is applied at `(a,b)=(2,3)`. After choosing `r=rStar/2` the
  permissible interval ends at `min(1,r⁶/log(1/r)^c) > 0`.
- [Chart.lift and Chart.suspend](../kam/SpatialKAM.lean) keep the same
  ten-dimensional family across both passive coordinates. An integer
  torus shift induces a fast `2π` shift, killed by the chart. Frequencies
  are in cycles per physical time; the imported derivative already
  uses `θ+tω`. Increasing the real exponent works since nonzero
  integral indices have ℓ¹ norm at least one. The product with the open
  passive set has positive volume. Use a half-open longitude cell for
  injectivity and the [Jacobian inequality](../kam/SpatialKAM/Volume.lean)
  for positivity. Integer shifts return every point to that cell, so
  its image still contains entire tori.
- [Recoil](../kam/SpatialKAM/Recoil.lean) converts `yᵢ` to
  `vᵢ=yᵢ+μ(y₁+y₂)`, verifies injectivity and transports accelerations
  and angular momentum. In [Sun](../kam/SpatialKAM/Sun.lean) the
  centered Sun has position `−μ(x₁+x₂)/(1+2μ)` and the analogous
  velocity. Net force zero gives its acceleration without rescaling time.

## Reproduce

From the repository root with the ordinary Mathlib cache:

```sh
sh kam/fetch.sh
lake -f lakefile.kam.toml build
lake -f lakefile.kam.toml env lean kam/Check.lean
```

The optional build uses Lean 4.36.0 and the root Mathlib `fc4f59e5`.
The fetch verifies the pinned LeanPool archive and extracts just
`FixedSunPlanetaryKAM` under `.lake`. The alternate Lake file builds
the imported sources directly. [Check](../kam/Check.lean) prints the
hypotheses and conclusion and constructs a `Secular` witness with
identity torsion and zero remainder. This checks consistency of the
abstract application only. The audit also prints the actual spatial
differential, pullback, push, average, parity, remainder, eigenframe,
divisors, spatial jet, midpoint map, seven-mode equation, torsion
matrix, limit reduction and final implication. The checked
theorems report only `propext`, `Classical.choice`, `Quot.sound`.

The archive includes the [challenge statement](https://github.com/LeanPool/lean-pool/blob/44167a341e1a72c107bf50790045832b41a12247/LeanPool/FixedSunPlanetaryKAM/Challenge.lean#L26)
with a `sorry`. It is outside our imports. The cylinder theorem calls
the [provider](https://github.com/LeanPool/lean-pool/blob/44167a341e1a72c107bf50790045832b41a12247/LeanPool/FixedSunPlanetaryKAM/Provider/Planetary/ProperlyDegenerateKAM.lean),
which invokes `KAM.Planetary.main`. `kam/Check.lean` rejects the challenge
module and checks transitive axioms with `Lean.collectAxioms` for every
visible declaration in the imported LeanPool and SpatialKAM modules.
Any axiom outside the three above, including `sorryAx`, fails the check.
