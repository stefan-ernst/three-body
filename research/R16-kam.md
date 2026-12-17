# R16-kam · From the secular jet to physical five-tori

[Register](../RESEARCH.md) · [R16d v2](R16d.md) ·
[Prior work](../PRIOR_WORK.md#tb-71--from-the-cylinder-theorem-to-spatial-five-tori)

**[Version 1, 18 December 2026](https://github.com/stefan-ernst/three-body/blob/5f9ceeb923a5ba24516a1eaa023a8fd0cda33093/research/R16-kam.md) (TB-71).** Which part of the spatial
planetary existence theorem can we already check in Lean?

**Conditional result.** Given `d : Secular` and `A : Chart d`,
[spatial_five_tori](../kam/SpatialKAM.lean) proves that for every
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

## The missing spatial lemma

The remaining Lean goal for this route is
`Nonempty (Σ d : SpatialKAM.Secular, SpatialKAM.Chart d)`.
The two witnesses have to match. Here is the first construction needed,
and how the calculation should continue. These steps are **not** part
of the checked implication.

1. Construct the **unnormalized** inverse spatial RPS map of
   [Chierchia–Pinzari (CP), §§4–5 and Appendix A](https://www.mat.uniroma3.it/users/chierchia/REPRINTS/Invent11.pdf)
   with Kepler masses fixed at their zero-parameter values. Use a
   positive action rectangle with compact closure, well separated
   `aᵢ = Iᵢ²`, all longitude lifts, three small secular discs and an
   open passive disc. Prove analyticity through the circular, coplanar
   origin, canonical differential, injectivity modulo longitude shifts,
   collision exclusion, (4.12), (5.3) and independence of the last
   pair. In (4.6) the derivative in eccentric longitude is one at
   zero; the node angles in the singular Deprit chart cannot be used
   at zero. This regular inverse, including the inclination rotations
   (4.7), is the first missing spatial proof. A planar map cannot
   provide full rank here.
2. Use **one** Kepler splitting. In the notation of CP (2.1), put
   `xᵢ = Xᵢ − X₀` and `yᵢ = pᵢ/μ` for the two planetary momenta in
   the center frame. With all base masses one, the scaled Hamiltonian is

   ```
   Σ (|yᵢ|²/2 − 1/|xᵢ|) + μ (|y₁+y₂|²/2 − 1/|x₁−x₂|).
   ```

   This is the moving-Sun split of
   [KAM-dev's planar assembly](https://github.com/scottnarmstrong/KAM-dev/blob/b6af80d73f92877f6320683c2a85987b5d765b6b/KAM/Planetary/PlanarAssembly/Data.lean)
   applied in space. CP instead puts the two self kinetic corrections
   into the Kepler masses `Mᵢ=1/(1+μ)`, `m̄ᵢ=1+μ`. Using those charts
   separately for each μ would not establish a common KAM threshold.
   In the fixed chart the cross kinetic term averages to zero: each
   Kepler velocity is a constant multiple of a longitude derivative,
   and rotations in (4.3) are independent of both longitudes. For the
   self terms average `d(x·y)/dt = |y|² − 1/|x|` over a period and
   use energy `−1/(2I²)`. Thus `⟨|y|²⟩ = 1/I²`; the change affects
   only the constant secular coefficient. No division by μ at zero
   is needed.
3. Diagonalize the averaged quadratic part and normalize degree four
   on a smaller box. CP Prop. 7.3 uses only nonzero integral indices
   of length at most four **with sum zero**; Herman's all-ones
   relation is outside this set. Verify the finite divisors and the
   nonsingular symmetric three-by-three torsion from §8.1 (8.6)–(8.7)
   with the fixed masses. For the latter one can use the first line
   of (8.7): for sufficiently separated axes the relative error is
   less than one and the leading factor is nonzero. A formal proof
   needs the estimates or an independent evaluation; Prop. 8.1 for
   positive μ alone does not prove this at zero. The canonical
   normalization fixes `I`, adds a longitude-independent shift to
   the longitudes, and commutes with axial rotations.
   Check preservation of the axial moment, fixing its additive
   constant at zero secular displacement. The literal average of the
   transformed perturbation must have (7.30) with sixth-order error.
   Shrink `R` so `√3 R` lies inside the secular ball; also shrink the
   passive disc for the `Chart.small` inequality. Verify `Chart.push`
   by the canonical chain rule for the two displayed Hamiltonian terms.
   It compares vector fields at a point, for every `0 < μ < 1`.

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
abstract application only. The imported theorem, witness and physical
implication report `propext`, `Classical.choice`, `Quot.sound`.
