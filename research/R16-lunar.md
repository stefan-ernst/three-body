# R16-lunar · All positive rational mass triples

[Register](../RESEARCH.md) · [Prior work](../PRIOR_WORK.md#tb-149--arbitrary-masses-on-a-spatial-lunar-grid) ·
[Lean transfer](../ThreeBody/LunarGrid.lean) · [Independent contract](../scripts/contracts/LunarGrid.lean)

**[Version 1, 20 December 2026](https://github.com/stefan-ernst/three-body/blob/4d8657da356787a614769ff0ef6cd5d29e6b11e6/research/R16-lunar.md) (TB-149).** Can a sufficiently distant
third body replace the small planet masses in [R16c](R16c.md)?
The proposed extension to each fixed positive rational mass triple,
including three equal masses, depends on the paper construction in
§§1–5. Section 6 proves the transfer in Lean assuming `Family m`.
See the [mixed-term check and remaining premises](premise-audit.md#two-different-torsion-tests).

**Statement conditional on the physical family.** Set the gravitational
constant to one. Use the two
differences from body zero, first positions then velocities, three
components each. There is one binary program such that for **every**
`m ∈ ℚ³`, `m_i > 0`, there exist an integer translate of `[0,1)¹²`,
`η,M,δ>0`, a polynomial `Q` and `B₀` with the following property.
For every integer `B≥B₀`, at least fraction `η` of **all** its
`2^(12B)` points of mesh `2⁻ᴮ` have these simultaneous guarantees:

* The centered motion exists on `[-H,H]`, `H=2^⌊B/5⌋`, with every
  position and velocity component bounded by `M` and every gap at
  least `δ` throughout this real interval.
* For **all** rational `|T|≤H` and integers `p≥0`, the program returns
  a checked rational 18-vector within Euclidean error `2⁻ᵖ` of that
  motion at `T`. Bit cost, including failed trials and verification,
  is bounded by `Q(B+bits(T)+p+1)`; `bits` counts signed reduced
  numerator and denominator. Input is the masses, centered rational
  launch, date and precision. No `B`, torus, history or good-set
  membership test is supplied.

Hierarchy, box and all bounds can depend on the masses. No lower
bound uniform in mass ratio, decision procedure for the promise,
or guarantee at a later date for the same rational point is asserted.
The general prediction problem needs control on more than this
positive fraction. Here we remove a mass restriction on its input.

## 1. Retain the rotation action

[Zhao](https://arxiv.org/pdf/1308.5529) §3.1 explicitly fixes the
masses arbitrarily. Theorem 6.1 concerns four-tori at fixed magnitude
`C` of total angular momentum after rotation reduction. Restoring an
angle on one level still misses variation in `C`; a four-frequency
divisor estimate alone says nothing about divisors involving the
axial frequency. [Féjoz](http://www.scholarpedia.org/article/KAM_theory_for_the_three-body_problem)
already describes positive measure in the spatial hierarchical
problem and rank three of the vertical quadrupolar frequency map.
We give a local calculation and quantitative passage to the exact
flow to make the physical hypotheses of the prediction proof explicit.

Use the Jacobi ellipses of bodies `0,1` and of `2` relative to their
center, with Delaunay pairs `(L_i,l_i),(G_i,g_i),(H_i,h_i)`,
`L_i=μ_i√(M_i a_i)`, `G_i=L_i√(1−e_i²)`; `μ_i,M_i` are the reduced
and total masses of the two Kepler problems. Angles have period `2π`.
Work on the ten-dimensional section where the spin points up, **not**
at fixed magnitude. The nodes are opposite. Taking `φ=h₁`, the
restriction of the canonical form in action-angle notation is

```
L₁ dl₁ + L₂ dl₂ + G₁ dg₁ + G₂ dg₂ + C dφ,     C=H₁+H₂
```

up to a closed form (only its derivative is needed). The strict
triangle inequalities on `G₁,G₂,C` determine the inclinations. Thus
the section is symplectic and invariant; restricting the full vector
field gives the Hamiltonian flow there. The Hamiltonian is independent
of `φ`. Reduction at a value of `C` would discard this canonical pair.
We carry it through KAM instead, so no scalar reconstruction divisor
or assumption about the rotation number is needed.

Put `L=L₁`, `P=εL₂`, `U=G₂`, `y=εU`, `D=C−U`, `h=D/L`,
`δ₁=G₁/L=1−x`. Here `ε>0` is constant, tending to zero only to
choose a hierarchy. Keep `L,P` near fixed positive values and `y`
near 1 with `P>1` separated from 1. The last two scaled variables
`P,y` are for estimates, **not** canonical actions. Choose a compact
interior patch below with `0<h<δ₁<1`. The mutual inclination satisfies

```
c = cos I = [h + ε L (h²−δ₁²)/(2y)] / δ₁.
```

The inner semimajor axis is of order one, the outer of order
`ε⁻²`. All real anomalies are allowed. There is a fixed complex
neighborhood in these scaled coordinates and angles on which the
perturbation has norm `O(ε⁶)`. Indeed the eccentric anomalies extend
on uniform strips by `1−e cos E>0` and compactness. The interaction
depends on the relative orientation only through the mutual tilt
and periapses; the common node cancels. This avoids any use of a
uniform inverse node chart as the outer inclination tends to zero.
Scaled outer distances stay away from zero and both displaced inverse
distances have convergent binomial series in the inner/outer ratio.
The monopole is in Kepler and the dipole cancels by centering.

## 2. The circulating quadrupole, including the mixed term

Write `κ=m₀m₁m₂/(m₀+m₁)>0`. The doubly averaged degree-two term is

```
−3κ a₁² / (8 a₂³) · (L₂/U)³ · (W+5/3),
W = −2δ₁² + δ₁² c² + 5(1−δ₁²) sin²(g₁) (c²−1).
```

For example average `(3(q·n)²−q²)/R³` first over outer mean
anomaly, with `q` the inner radius vector and `Rn` the outer.
The angular tensor average is half the outer plane projection
times `⟨R⁻³⟩=a₂⁻³(L₂/U)³` (true-anomaly weight proportional to
`1+e₂ cos f`). Inner mean-anomaly second moments along and across
periapse are `a₁²(1+4e₁²)/2` and `a₁²δ₁²/2`, mixed moment zero.
Multiplication by `−κ/2` gives the formula above, agreeing with
Zhao §4 and Appendix C. Higher multipoles are `O(ε⁸)` even without
equal-mass cancellation. Write the prefactor as `ε⁶ A(L,P)y⁻³`
with `A` analytic and nonzero.

At `ε=0`, with `s=sin² g₁`,

```
W = Φ(h) + a(g₁,h)x + b(g₁,h)x² + O(x³),
Φ = −2+h²,    a = 4+10(h²−1)s,    b = −2+(15h²+5)s.
```

The boundary `x=0,h=1` is used only for analytic continuation of
this formula. Near it `W_x` is bounded away from zero for all angles,
also at small `ε`, and `W(0)` is independent of the angle. Solve
`W=W(0)+E` for `x`, then invert `j=⟨x⟩` for `E`, using uniform
angular average. At `ε=0` the energy as a function of `j` is

```
F = Φ + j/⟨1/a⟩ + j² ⟨b/a³⟩/⟨1/a⟩³ + O(j³).
```

Indeed the inverse at each angle starts `E/a−bE²/a³`.
At `j=0,h=1`, `F_j=4`, `F_h=2`, `F_jh=⟨a_h⟩=10`,
`F_jj=2⟨b⟩=16`, `F_hh=2`. Thus

```
det F''_(j,h) = 16·2−10² = −68,
                          ⎡ 16  10 −12 ⎤
∂²_(j,h,y) [(F+5/3)/y³] = ⎢ 10   2  −6 ⎥    at y=1,   det = 32.
                          ⎣−12  −6   8 ⎦
```

In particular, at fixed `C`, differentiation in `U` also varies
`h` with derivative `−1/L`, while `y_U=ε`. The first determinant
therefore tests the leading reduced twist; the second retains the
weak third direction. For `Φ+aJ+bJ²+…` the two-action determinant
at zero is `2bΦ″−(a′)²`. Comparing the separate Hessian determinants
of the linear truncation and remainder as in Zhao Appendix C does
not control this cross contribution. We need neither a global
genericity conclusion nor a claim that the published theorem fails.

Choose `h<1` sufficiently close to one and `j>0` sufficiently small
compared with `1−h`. Since `x/j` is uniformly positive and bounded,
the whole circulating curve lies strictly in `0<h<1−x<1`.
Both determinants persist on a fixed interior neighborhood. Shrink
it once, keeping away from all circular, parallel and rectilinear
boundaries. The implicit functions above are analytic in all parameters
there, including `ε`.

The canonical actions are `(L,L₂,J,D,U)` with `J=Lj`. First use
`L−G₁` conjugate to `−g₁`, shifting `l₁` to `l₁+g₁`; `D,U` have
angles `φ,g₂+φ`. These are integral unimodular changes. In the
circulating pair use the type-two generating function `Jθ` plus a
periodic primitive of `Lx(θ)−J`, `θ=−g₁`, adding identity terms for
the other actions. Its angle derivative gives the old momentum;
the new angle derivative with respect to `θ` is `∂x/∂j>0`. Include
the parameter derivatives in *all* other angles. This gives analytic
charts on smaller fixed strips and scaled action domains, by compactness
and degree one. The quadrupole becomes `ε⁶ qε(L,P,J,D,y)`, with
`q₀=A(L,P)(F(J/L,D/L)+5/3)/y³` and `qε−q₀=O(ε)` analytically.
Axial translations shift the last two angles together.

## 3. Finite normalization at two scales

Here are details ensuring the small outer twist survives averaging.
Use sup norms on successively smaller complex domains. All iteration
counts below are fixed before taking `ε` small. Let
`K=⌈A₀ log(1/ε)⌉`; take `A₀` so large that on each reserved positive
angle strip loss the Fourier tail past `K` gains `ε^1100`. This follows
by the exponential Fourier bound and summing shells. Constants and
fixed powers of `K` need not be uniform in iteration count.

**Fast angles first**, in the original node coordinates (use `D,U`
for uniform widths). The Kepler part is
`Kep=−Σ μ_i³ M_i²/(2L_i²)`. Its frequencies are of orders `1,ε³`.
For `0<|k|₁≤K` in the two fast indices, `|k·ν|≥c₀ ε³` on a fixed
small complex action domain: if the first index is nonzero its term
dominates. For a remainder `R=O(ε^r)`, `r≥6`, add its fast mean to
the secular part and divide the retained nonconstant modes by
`i k·ν` with sign cancelling them. The generating Hamiltonian is
`O(ε^(r−3))` on a smaller strip (sum with exponential weight).
Derivatives on smaller fixed widths obey the same bound; a derivative
in `L₂` or `U` at fixed `D` even gains `ε`. The time-one map exists
inside the previous domain. In the Lie integral remainder the bracket
with the secular part or `R` costs `O(ε^(r+3))`; for the second
bracket with Kepler use the homological equation for the first.
Thus the new remainder is `O(ε^(r+3))` or smaller up to the desired
order. After finitely many steps it is `O(ε^1050)`. The first change
to the double mean beyond averaging is `O(ε⁹)`.

Apply the circulating chart of §2. Apart from that tiny fast remainder
the result is

```
Kep + ε⁶ (qε + R),     R=O(ε²).
```

**Joint secular averaging.** By axial invariance the only secular
Fourier indices in the three new angles are `(u,−v,v)`. The two
divisors use the frequency pair
`(qε_J, ε qε_y − qε_D)`. Omitting the circulation frequency when
averaging the outer periapse would be unjustified. At `ε=0` the
pair is a local diffeomorphism of `(J,D)` at fixed `L,P,y=1` by
`−68` and continuity. Fix a point of the interior patch where this
limiting pair is Diophantine with exponent 2 and constant `γ>0`
(the excluded strips have total area `O(γ)` on a bounded box).
Take complex widths proportional to `w=K⁻⁴` in **all five scaled
actions** there. Pair variation from the limiting center is
`O(w+ε)`. For `0<|u|+|v|≤K`, this costs `O(K(w+ε))`, less than
`γ/(2K²)` for small `ε`.

Keep `qε` as the divisor throughout. Work inside the parentheses;
the transformations commute with Kepler. After collecting a secular
mean `Z=O(ε²)` and with remainder of norm `b`, the generator is
bounded by `C K² b` on a smaller strip. Cauchy on a fixed fraction
of `w` costs `O(K⁴)` per action derivative, and canonical brackets
in scaled variables have multipliers only `1` or `ε`. Thus a step
leaves at most

```
C K^a b (‖Z‖+b) + C ε^1100 b
```

for a fixed `a` (for example 12). This follows by integrating the
brackets as in the fast step, using `{qε,generator}` equal up to sign
to the retained modes. Displacements `O(K⁶ b)` fit the reserved
widths. Each step gains at least one power of `ε`, the successive
means sum to `O(ε²)`, and the already tiny fast remainder is only
composed with maps into its domain. Reserve, for example, 1050 equal
losses of half the available widths in each averaging stage and stop
as soon as the respective targets are reached. We obtain

```
h* = Kep + ε⁶ (qε + Z),        ‖H*−h*‖ ≤ ε^1000
```

on fixed positive angle widths and a fixed fraction of the scaled
width `w`. In scaled variables `‖Z‖_{C²}=O(ε² K⁸)=o(1)` on a
further smaller domain. All transformations preserve axial symmetry.

## 4. Five frequencies and twelve-dimensional measure

In the **canonical** Hessian factor the diagonal matrix
`diag(1, ε², ε³, ε³, ε⁴)` from both sides, in order `(L,L₂,J,D,U)`.
The residual fast block tends to the nonsingular diagonal Kepler
block (second entries computed at `P`); fast/slow entries tend to
zero. In fact a slow derivative of the perturbing part carries
`1,1,ε`, and an outer fast derivative carries `ε`, before the
factorization. The residual slow block tends to the Hessian of `q₀`
in `(J,D,y)`, nonsingular by §2, with the two factors `1/L` in
the change from `(J,D)` to `(j,h)`. Consequently

```
|det h*''| ≍ ε²⁴,       ‖h*''‖ ≍ 1.
```

Use a real **unscaled** five-action cube of side `c w` about the
chosen center, `r₀=c w` with `c` small, and a fixed angle strip
`0<s≤1`. These fit the analytic neighborhood, with room for the
KAM output. In [Biasco–Chierchia, §§3–5, Theorem 1](https://arxiv.org/pdf/1612.01903)
take dimension five and `τ=6`. Their `M≍1`, `μ=d/M⁵≍ε²⁴`,
`λ=LM=O(ε⁻²⁴)` by their inverse lemma (`L` here denotes their
inverse bound). Their normalized perturbation is `O(ε^1000 w⁻²)`,
smaller than `c' μ⁶ s^(4(τ+1))/λ² ≳ ε^192`. Even their complement
estimate (18) is `o(w⁵)`: the factor `λ⁷/μ³` is `O(ε⁻²⁴⁰)`,
while the normalized square root is `O(ε^500/w)`. Fix one sufficiently
small `ε`. The theorem gives positive ten-volume of analytic
Lagrangian graphs carrying analytically conjugate Diophantine
**five**-translations in physical time. The zero-perturbation case
also follows directly by the local frequency diffeomorphism.

On each torus `C` is constant by density and conservation. The
Hamiltonian vector of `C` is tangent since the torus is Lagrangian.
It generates free axial rotation, so these are physical lifts with
the axial circle included. In translation coordinates the commuting
circle acts by translations (commute with a dense subgroup); the
generator is primitive integral by freeness. Quotienting it recovers
four-frequency motions on the reduced levels. This route selects
its own liftable family rather than asserting that every torus of
Zhao §6 has nonresonant reconstruction.

The canonical maps to the vertical section are analytic local
diffeomorphisms. At fixed `ε` the outer inclination is nonzero.
Rotate by an analytic local choice of rotation taking the vertical
to a direction in an open spherical disk. The inverse reads off the
normalized total spin and undoes that rotation. Hence the product
of the ten-volume with this disk gives positive twelve-volume.
Jacobi coordinates to relative positions and velocities is invertible
linear for fixed positive masses. This proves the required ambient
measure; it uses neither a pointwise choice on uncountably many
unrelated levels nor a count of grid points on tori.

## 5. Physical family to `StableGraph` (paper)

We spell out the off-graph estimate because a bound on exact
Newtonian trajectories alone would not give the learner's complex
patches. Fix one of the tori, and temporarily rotate back to the
vertical section. Translate its action graph to zero (the graph
one-form is closed), and take the cotangent lift of the inverse
angle conjugacy so the motion at zero is constant. These analytic
symplectic coordinates give

```
H = E + ω·I + O(I²),     θ' = ω + O(I),     I' = O(I²).
```

There is no small-divisor equation here. The estimates hold on a
fixed smaller complex strip and action ball by analytic continuation.
Restore the spin direction by the chart of §4 and restore center
position and velocity. These coordinates are nonsingular near the
compact torus. The spin direction is constant and the center moves
affinely. For physical variations at the torus, `δI` is constant,
`δθ` grows at most linearly, and the same bound holds in Cartesian
coordinates, including spin changes and translations.

In the 21-dimensional [lift](../ThreeBody/BlockArc.lean) the three
extra variables `z_e` stand for inverse gaps. For complex initial
data near the graph use the independent coordinates

```
b_e = z_e⁻² − (q_j−q_i)·(q_j−q_i)
```

with bilinear dot product. These are first integrals by the lift
equations. Use the branch continuing the positive reciprocal. Forces
are still central with equal opposite mass-weighted pairs, so the
same direction and center equations hold. On the smaller strip the
relative vector field differs from the physical one by `O(|b|)`.
Thus `|I'|≤C(|I|²+|b|)` and `|θ'−ω|≤C(|I|+|b|)`. Start within
`c/H³` of a complex torus point on a still smaller strip. For both
signs through `H≥1`, `|b|,|I(0)|=O(c/H³)`. Bootstrap
`|I|≤A c/H²`: integration gives at most
`C₁ c/H²+C₂ A² c²/H³`. Choose `A>2C₁`, then `c` small. Phase
departure from translation is `O(c/H)`, center drift `O(c/H²)`,
spin displacement `O(c/H³)`. The trajectory remains strictly in
the chart, so continuation gives the full bound.

In the notation of [Patches](../ThreeBody/PredictionPatch.lean)
choose `2ᵏ` large enough to contain the unscaled complex trajectories
with slack and the real torus within half that bound. Take `G` to
be its scaled real graph image. Near each point take an analytic
phase readout by inverting a nonsingular projection of the immersion,
then compose with the scaled complex graph to get `P`. Embeddedness
and compactness exclude remote branches and give a common closed
ball radius `4·2⁻ᵃ` on which `P` fixes all local real image points
and maps into the inner strip image. Increase `a` so `2^(k−a)≤c`.
The previous estimate covers every scaled ball of radius
`2⁻ᵃ/H³` around these projected points. For any sufficiently fine
signed dyadic step the exact convergent series of
[PredictionStep](../ThreeBody/PredictionStep.lean) equals this flow
by local analytic uniqueness on the bounded domain. Take
`H=2ⁿ/2ᵈ` for depth `d` and `n≥d`. The real samples stay in `G`
after scaling. The derivative in [Tangent](../ThreeBody/PredictionChord.lean)
first reimposes the reciprocal graph, so `δb=0` and the linear
physical variation bound applies. This proves `StableGraph` at
every selected point and hence `Lunar.Family m`.

All strip and derivative estimates are uniform on each compact
torus. No continuity of a choice across the Cantor set is necessary.
If common margins are desired, sort by integer upper bounds on the
constants and reciprocal radii, using finite charts per torus.
A countable union of outer-null classes is null. The Lean transfer
selects common bounds **after** deriving pointwise thresholds.

## 6. Exact launches and the paid machine (Lean)

[`Lunar.machine`](../ThreeBody/LunarGrid.lean) chooses the engine
before the masses. Its only extra hypothesis for each triple is
`Family m` from §5. Here is the chain checked by Lean.

1. For either block of differences `r₁,r₂`, put
   `s=−(m₁r₁+m₂r₂)/(m₀+m₁+m₂)` and use `s,r₁+s,r₂+s`.
   This is centered and injective. A relative error `r` costs at
   most `2r` per component. At reference clearance `δ` and
   `16r≤δ`, [input_graph_transfer](../ThreeBody/PredictionLaunch.lean)
   gives strict launch separation and graph error `≤(2+16/δ²)r`.
2. [StableGraph.tubes](../ThreeBody/PredictionStable.lean) uses the
   physical tangent bound and a holomorphic Taylor remainder to track
   the **actual** launch within `2ᵐ H/2ᴮ` of the patches. `H⁵≤2ᴮ`
   places this inside the `2ᵐ/H⁴` clearance. It also constructs
   real restart solutions. [Chart.promise](../ThreeBody/ChartPromise.lean)
   gives one polynomial per duration with quadratic degree and
   log-height budget. [training_input](../ThreeBody/CellScaleLearner.lean)
   now handles arbitrary masses and every tracking radius within
   clearance. It supplies the jets, variations, horizon and bounded
   cells for both signs, with common exponents `9,2` as in
   [R16-integration](R16-integration.md#from-two-signed-flows-to-one-polynomial).
3. [grid_input](../ThreeBody/PredictionFamily.lean) selects one unit
   box, confinement budget and onset by a countable cover. The
   selected class has positive outer volume `η`. Cover it by mesh
   cells: each occupied cell's lower corner is within `2⁻ᴮ` in max
   norm of a reference. Distinct corners number at least `η·2^(12B)`.
   The criterion covers all dates and precisions before counting.
4. Fixed masses and box give centered rational heights `≤3B+O_m(1)`.
   Centering from differences uses a fixed number of rational operations
   on linear-height inputs, hence polynomial bit work if needed.
   [Trial.implementation](../ThreeBody/BlockComplete.lean) constructs
   the compressed arrays from the input and perturbations, rounds the
   readout and executes the checker. [paid_query](../ThreeBody/PredictionCost.lean)
   matches the first successful index in the machine-time and wire
   bounds, including every rejection, the input and all trial lengths.
   [interval_input](../ThreeBody/PredictionInterval.lean) glues the
   signed arcs, uses bounded cells at precision zero for real-time
   confinement, and identifies the answers with the same motion.

The [contract](../scripts/contracts/LunarGrid.lean) restates the
observable conclusion in Cartesian equations and binary TM2 runs,
including all 18 error terms. The physical premise contains no
machine, good-grid, or approximation data. Proving §§1–5 in Lean
remains open. The existing [planetary bridge](../kam/Prediction.lean)
has a closed Lean proof at a selected mass scale and a longer horizon.
[R14c](R14c.md) instead uses distance frequencies with rank conditions;
[R16d v2](R16d.md) can use the full Diophantine vector for a longer
local paper argument. Neither is needed for this transfer.
