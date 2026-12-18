# R16-kam · From the secular jet to physical five-tori

[Register](../RESEARCH.md) · [R16d v2](R16d.md) ·
[Prior work](../PRIOR_WORK.md#tb-71--from-the-cylinder-theorem-to-spatial-five-tori)

**[Version 3, 18 December 2026](https://github.com/stefan-ernst/three-body/blob/0e317fba6f1da22f4791ff1453ab20ddcc13387d/research/R16-kam.md) (TB-71).** Which part of the spatial
planetary existence theorem can we already check in Lean?

**Conditional result.** [Version 1](https://github.com/stefan-ernst/three-body/blob/5f9ceeb923a5ba24516a1eaa023a8fd0cda33093/research/R16-kam.md)
needed matching `d : Secular` and `A : Chart d`.
[Version 2](https://github.com/stefan-ernst/three-body/blob/dcd3b37803a9caf4a58dcd8b479a785d7603c641/research/R16-kam.md)
constructed the unnormalized spatial chart, including its canonical
differential and Newtonian vector field. We now reduce the required
average to the mutual potential and derive the sixth-order bound
from just two derivative orders at zero. Given `N : RPS.Normalization`,
[Normalization.five_tori](../kam/SpatialKAM/Assembly.lean) proves that for every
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

## The missing spatial lemma

The sufficient Lean goal remains `Nonempty SpatialKAM.RPS.Normalization`.
[Assembly](../kam/SpatialKAM/Assembly.lean) now needs:

1. A `Change` on a window as above: an injective symplectic `ψ` on the
   inner cylinder, analytic on a neighborhood of its closure and mapping
   that closure into the original closed cylinder. It must preserve both
   fast actions and the sum of the three slow actions.
2. Frequencies `ω(I)` and a symmetric three-by-three torsion `β(I)`
   with continuous nonzero determinant on the compact action box.
   For each interior `I`, write `Jᵢ=(pᵢ²+qᵢ²)/2`. Form

   ```
   E(z) = V(I,s(I,z)) − V(I,s(I,0)) − ω·J − (JᵀβJ)/2.
   ```

   Prove `D²E(0)[w,w]=0` and `D⁴E(0)[w,w,w,w]=0` for every slow
   direction `w`. These are the only derivative tests in `EvenJet`.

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

The next calculation is to diagonalize the quadratic part and normalize
degree four. CP Prop. 7.3 uses only nonzero integral indices of length at
most four **with sum zero**; Herman's all-ones relation is outside this
set. Verify those divisors and the torsion in §8.1 (8.6)–(8.7) with the
fixed masses. The first line of (8.7) suggests using separated axes
where the relative error is less than one and the leading factor is
nonzero. This needs estimates or an independent evaluation; Prop. 8.1
for positive μ alone does not prove this at zero.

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
differential, pullback, push, average, parity, remainder and
normalization interface. The checked
theorems report only `propext`, `Classical.choice`, `Quot.sound`.
