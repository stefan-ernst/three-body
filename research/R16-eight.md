# R16-eight · Equal masses near the figure eight

[Register](../RESEARCH.md) · [Comparison and sources](../PRIOR_WORK.md#tb-150--from-the-figure-eight-to-physical-launch-volume)
· [Lean](../ThreeBody/EightSuspension.lean) · [Independent contract](../scripts/contracts/EightSuspension.lean)

**Version 1, 20 December 2026 (TB-150).** Can one predict nonperiodic
motion without the mass and distance hierarchies in [R16c](R16c.md)?
The difficulty in using a return map is that it omits both the physical
clock and the inertial angle. Even a positive-measure answer on one
section at one energy and angular momentum would have zero launch volume.

## 1. Two conclusions on paper

Both planar claims depend on Kapela–Simó's CAPD return at the archive
energy `−1.292970857122000`, Ding–Shang's map theorem and the paper
volume and cost transfers. See the [normalization check](premise-audit.md#other-inputs-and-decisions).

Set `G=1` and all three masses to one. Use the two position differences
from body 3 and the two velocity differences, in that order, in a fixed
oriented plane. Lebesgue measure below is in these **eight** coordinates.
For each pair `u,v` put body 3 at `c=−(u+v)/3` and the others at
`c+u,c+v`. Use this also for velocities. Thus the output consists of
all twelve centered Cartesian entries (or eighteen with zeros inserted).

There are an integer translate `D` of `[0,1)⁸`, a compact set `S⊂D`
of positive volume, constants `M,d,η>0`, one algorithm and one
polynomial `Q` with the following properties.

* Every `x∈S` has a global ordinary **nonperiodic** motion with
  changing triangle shape. At every signed rational physical date `T`
  and every integer `p≥0`, the algorithm returns a rational vector
  within **joint Euclidean error** `2⁻ᵖ` in at most `Q(1+bits(T)+p)`
  bit work. This includes **all** requests and replies to any dyadic
  oracle for `x` as in [R16e §7](R16e.md#7-fixed-real-launches-with-dyadic-oracles).
* For each sufficiently large `B`, at least `η·(2ᴮ)⁸` distinct members
  of `D ∩ (2⁻ᴮℤ)⁸` work simultaneously for all `|T|≤2^⌊B/5⌋` and
  all `p`. The bound on the **exact** launch is `Q(1+B+bits(T)+p)`.
  The input need not include `B`. No infinite-time or nonperiodicity
  assertion about the rational corners is needed.
* In both cases the state norm is at most `M` and every pair distance
  is at least `d` throughout the respective real interval. More
  precisely, one can first prescribe any open neighborhood of the
  compact figure-eight cycle with all its rotations, at the scale
  of §2. The counted motions stay there. In particular the bounds
  on separations can be taken arbitrarily close to the minimum and
  maximum on the eight itself. The box, fraction and cost constants
  may depend on the neighborhood.

This is a promise theorem. The proof uses an external computer-assisted
return calculation and the analytic map KAM theorem. The predictor
sees neither certificate, periods, levels, tori, phases, samples nor
a membership decision. Section 6 specifies which implications have
Lean proofs. See [R16-tilt](R16-tilt.md) for the subsequent spatial
argument using the angular momentum response.

## 2. A positive four-volume on each of an open set of levels

Use [Kapela–Simó (KS) §§3, 5.2–3](https://arxiv.org/pdf/1105.3235).
In the centered frame, the momenta conjugate to the two differences
are the absolute velocities of bodies 1 and 2: substituting into
`Σ pᵢ dqᵢ` cancels the common displacement. Their conversion from
relative velocities is invertible. In KS (2), `q₁>0` is the distance
31, `(q₂,q₃)` are the components of 32 in the frame of 31, `q₄` is
its angle and `p₄=J` is the angular momentum. This chart is regular
at collinearity. The angle is cyclic. On `q₃=0, J=0`,

```
∂H/∂p₃ = 2p₃ (1 − q₂/q₁ + (q₂/q₁)²) > 0
```

at the selected crossing. Thus near it solve for `p₃` analytically
in `l=(h,J)` and `q=(q₁,q₂,p₁,p₂)`. Use the return near one **full**
cycle, not the next collinearity. Analytic ordinary dependence on the
compact reference arc and the implicit function theorem give a joint
analytic return `P_l`, positive flight time and real angle increment
(integrate `∂H/∂J`, dividing by `2π` in turns). On each level the
section form is canonical in `q`: the `dq₃` and `dJ` terms drop out,
and the extra terms from varying the flight time pair with `dh=0`.
The local symplectic map is exact on a small ball.

**External finite input.** At the KS §5.2 level `l₀=(h₀,0)` use the
certified fixed point, two simple elliptic pairs, absence of nontrivial
resonances through cubic map order and nonsingular first twist. This
uses only the finite normal form, not stability inferred from a plot.
See [the archive comparison](../PRIOR_WORK.md#tb-150--from-the-figure-eight-to-physical-launch-volume)
for the normalization issue. In canonical eigenplanes the action
is proportional to the product of conjugate coordinates. With simple
multipliers changing eigenvector normalizations rescales these products
by nonzero constants; changing representatives of a conjugate pair
can reverse an angle. Quadratic elimination is unique since there are
no quadratic resonances. At degree three a coordinate change adds a
homological difference with zero resonant projection. Thus rank of
the resonant ratios is independent of these conventions. In real
canonical coordinates the twist matrix is symmetric by symplecticity.

**Using a map theorem with fixed smallness constants.** Here are details
to avoid requiring Diophantine multipliers of the periodic orbit or a
parameter-dependent version of KAM. At `l₀` make the finite canonical
Birkhoff change through degree three. Equivalently, after the linear
rotation, remove the nonresonant monomials by Hamiltonian flows of
homogeneous degrees three and four: the first remaining homogeneous
displacement is symplectic to first order, hence Hamiltonian by the
polynomial Poincaré lemma. Divide its Hamiltonian monomials by the
nonzero rotation differences. The surviving quartic is quadratic in
actions. These are actual local analytic changes, with no assertion
about convergence of a formal infinite normal form.

In radians write the two actions as `ρ I`, where `I` ranges in a
fixed small box strictly inside the positive quadrant. Scaling the
form by a constant has no effect on symplecticity. The map in these
variables is

```
I' = I + O(ρ^(3/2)),    θ' = θ + α + ρ A I + O(ρ^(3/2)),    det A ≠ 0.
```

Indeed the Cartesian remainder is `O(ρ²)` at radius `O(√ρ)`, and the
scaled polar conversion costs `O(1/√ρ)`. The bounds hold on a fixed
complex neighborhood by using positive action branches and lifting the
small angle correction there. The polar primitive differs from the
Cartesian one by an exact differential (use the symmetric Cartesian
primitive), so this is also an exact map on the annulus.

Fix a small `t>0`. Take unbounded integers `N` with `Nα → 0 mod 2π`
by recurrence on the compact torus, and set `ρ=t/N`. Then the lifted
`N`-th iterate, subtracting whole turns, approaches

```
(I,θ) ↦ (I, θ+t A I)
```

on a smaller **fixed** complex neighborhood. In fact for `j≤N` the
action error is `O(jρ^(3/2))` and the angle error relative to
`θ+jα+jρ A I` is `O(jρ^(3/2)(1+jρ))` by summation. The imaginary
drift of the integrable part is at most `t‖A‖ |Im I|`. Choose margins
first; these estimates then prevent first exit. All intermediate real
cycles stay close to the eight modulo rotation.

Apply [Ding–Shang, Theorem 4.1, (4.1)–(4.5)](https://arxiv.org/pdf/1805.03425#page=6)
to the **map**, not the numerical integrator of their Theorem 3.1.
Indeed on a smaller domain solve for `I` in terms of `I',θ` by
closeness to identity in the action block and Cauchy estimates. The
one-form `(I−I')dθ + (θ'−θ)dI'` is exact by exact symplecticity
(subtract the endpoint primitive difference from `d[I'·(θ'−θ)]`).
After division by `t` its primitive is `I'·A I'/2 + h₁(I',θ)`,
with `h₁` arbitrarily small after normalizing the constant: integrate
the small differential along bounded paths in one period box. This
gives exactly (4.1); the generating function also defines the auxiliary
family from step zero. The affine frequency `AI` is Lipschitz with
invertible derivative, so the nondegeneracy index is one with a
positive bound on any fixed interior compact action box. Fix exponent
`>3`, `κ>1` and sufficiently small positive `γ` so (4.5) is positive.
All bounds in (4.4) now concern fixed data. Choose **one finite** `N`
to have strict slack.

Keep this coordinate change, scale and iterate. By joint analyticity
on finitely many compact subdomains the same generating-function test
works for every `l` in an open rectangle about `l₀`, shrinking the
rectangle if necessary. Exactness persists on the original ball. This
proves persistence without differentiating any Cantor family. It is
stronger than collecting the discrete levels in KS §5.3.

For each such `l` we get positive **four-dimensional section measure**
of points on embedded analytic two-tori for `P_l^N`, conjugated to
`θ ↦ θ+ω` (now in turns), with
`|exp(2πi k·ω)−1| ≥ c |k|^(−ν)` for `0≠k∈ℤ²`. Here we use the
symplectic Whitney family of the theorem on a positive area set of
actions times both angles; a nonsingular Whitney extension is locally
bi-Lipschitz there. Undoing the fixed scaling and charts preserves
positive measure. No assertion that `P_l` preserves each individual
torus is necessary.

## 3. One physical torus, including rotation

Fix one return torus. Let `S(θ,s,b)` be the physical state at elapsed
time `s` from its representative at angle zero, rotated by `b` turns.
It exists at every signed time: successive forward and backward full
blocks concatenate by uniqueness and equivariance; their durations
are bounded above and away from zero on the torus. Compactness of
the cycle and the finite construction in §2 keep **every** intermediate
state in the prescribed neighborhood (first take a smaller invariant
neighborhood under rotations). In particular every orbit crosses
`q₃=0` transversely and has noncollinear states, so even similarity
shape changes.

Let `r(θ)>0` and `a(θ)` be total physical duration and accumulated
angle in turns over `N` cycles. They are real analytic periodic
functions; using the integrated angular rate avoids a winding
assumption about a circle-valued cocycle. Write `τ,β` for their means.
The return identity and the two difference equations are

```
S(θ,s+r(θ),b) = S(θ+ω,s,b+a(θ)),
r = τ + u(θ+ω) − u(θ),       a = β + v(θ+ω) − v(θ).
```

For each nonconstant Fourier coefficient divide by
`exp(2πi k·ω)−1`. The polynomial loss preserves exponential decay on
a narrower strip, giving real analytic `u,v`. There is **no divisor
involving β**. Define, in turns on `𝕋² × 𝕋 × 𝕋`,

```
θ = x − yω,
K(x,y,z) = S(θ, τy − u(θ), z − βy + v(θ)).
```

Increasing `y` by one returns from `θ−ω` to `θ` with exactly the
required time and angle. The other periods are immediate. Flow for
time `t` adds `(ω,1,β)t/τ`, and rotation by `b` adds `(0,0,b)`.
Conversely take `y=(s+u(θ))/τ`, `x=θ+yω`, `z=b+βy−v(θ)`. These
are locally invertible analytic changes. The two section tangents,
the transverse flow direction and free rotation are independent at
the section and stay so by transport. Thus `K` is an immersion.

The joint action of flow and rotation is dense in the parameter torus
by the map divisor bound on `ω`. If two phases coincide in state, their
difference is a translation symmetry of `K` by equivariance, uniqueness
and joint density. The symmetry group `D₀` is closed and discrete by
immersion, hence finite. Modulo this finite group the image is embedded.
No phase orbit can be periodic: infinitely many integer multiples of a
period would repeat a phase modulo this finite fibre, forcing both
`kT/τ` and `ω₁ kT/τ` integral for some nonzero `k`, impossible for
`T≠0`. This reasoning also works on the reduced suspension.

Finally `K*Ω` for the centered canonical symplectic form is invariant
under both translations, hence constant by **joint** density. It is
exact, so its integrals on coordinate two-tori vanish and the constant
is zero. Four independent tangents in dimension eight are Lagrangian.
Neither density of the inertial orbit in four phases nor the distance
rank assumption of [R14c](R14c.md) has been used.

## 4. Eight-volume with uniform constants

The launch map takes `(l,q,s,b)` to the physical state obtained from
the section at `l,q` after time `s` and rotation `b`. In a small box
it is an analytic local diffeomorphism: solve for `p₃` as above, vary
`J` and `h` independently, restore the angle, and use the transverse
time column. Use an open two-dimensional level rectangle, the positive
four-volume section slices of §2, and one open two-dimensional
time-angle patch. All fit this box by choosing the annulus sufficiently
small initially. Null sets pull back to null sets; for the total map
in the Lean contract one can use any linear isomorphism outside the
box. A null image would force almost every level to have null section
times patch, by taking a measurable null superset and applying Fubini
twice. This proves positive **outer** volume without selecting tori
measurably.

To obtain an actual compact family with uniform bounds, cover these
launches by countably many compact witness classes. Here are details
because closure of a general set of nonperiodic motions could include
periodic ones.

* Keep `K` in physical relative coordinates, parametrized as in §3.
  Fix the finite subgroup `D₀` (countably many, since its points are
  torsion). Impose `D₀`-invariance and
  `|K(p)−K(q)|≥c dist(p−q,D₀)` with `c>0`. Each embedding on the
  quotient has such a constant by local immersion and compactness.
  Impose a sup bound on a common open complex strip and uniform
  positive lower gap on real phases. Restrict the real image to a
  closed bounded tube inside the requested neighborhood.
* Bound `ω,β,τ,1/τ`, retain the closed divisor inequalities of §2
  with positive constant and integer exponent, and impose
  `DK·(ω,1,β)=τ f_phys(K)` and rotation equivariance. Include
  `K*Ω=0`. At the marked launch phase require two times in a bounded
  closed interval at which the normalized squared area
  `(twice area)²/(sum of squared sides)²` differs by at least a
  positive margin. This is possible by transversality. Put the launch
  in one half-open integer box by including its lower faces and
  retaining a positive margin at the upper ones.
* Use integer upper bounds and reciprocal integer lower bounds,
  taking a countable exhaustion of the open neighborhood. By normal
  families, a subsequence of bounded holomorphic maps converges on
  compact substrips, with derivatives, to a map satisfying the same
  bounds. All other witnesses range over compact sets and all tests
  above are closed. Projecting to the marked launch therefore gives
  compact sets. Every point in each such set has the asserted dynamics
  by the differential identity and uniqueness. Countable subadditivity
  gives one compact `S` of positive volume.

The rank and separation bounds give uniform local inverse charts on
this class. Indeed the real least singular value is bounded below by
the chord inequality, second derivatives are uniformly bounded by
Cauchy, and some four-coordinate minor is uniformly invertible at each
point. Invert those coordinates on a fixed smaller complex ball by
contraction. The chord inequality excludes other sheets outside that
chart modulo `D₀`. Thus we have fixed-size analytic retractions to the
reference torus with uniformly bounded derivatives. These conclusions
persist after appending the positive reciprocal lengths, using the
holomorphic squared gaps without conjugation and shrinking the strip.

## 5. A planar predictor and its cost

We use the [R16 §§2–5](R16.md#2-a-finite-certificate-independent-of-p)
paired-block algorithm with [R16c §§2–5](R16c.md#2-common-bounds-without-a-measurable-choice-of-tori).
The details below specify the field, why its required uniform estimates
hold, and the additional oracle test. In particular we do **not** run
the spatial learner with a planar launch: its probes include vertical
directions for which the preceding proof gives no bound.
For the additional normal-frequency test permitting spatial probes
on a positive-volume subset of the planar region near the eight,
see [R20d-torus](R20d-torus.md).

### Physical and ambient transport

On a narrower fixed strip write `L=DK`, `C=(LᵀL)⁻¹Lᵀ` in real
canonical coordinates continued analytically. Use ordinary transposes.
The inverse exists uniformly by §4. For a variation `w` along any
translated phase, `LᵀΩw` is constant by symplectic transport.
`ker(LᵀΩ)=im L` by the Lagrangian identity. Consequently

```
|w−LCw| ≤ C₀ |LᵀΩw|,      (Cw)' = (C' + C Df_phys)(w−LCw).
```

The stacked rows `C,LᵀΩ` have a uniformly bounded inverse first on
real phases and then on a smaller strip. The second identity follows
from differentiating `CL=1` and transporting `L`. Integration gives
`O(1+|t|)` for all physical variations, **including** changes of
energy and momentum, in both directions. This is the full-rank
argument of [R16b §4](R16b.md#4-why-the-reduced-transport-grows-at-most-linearly)
on the reconstructed Lagrangian torus.

Use the **15** variables `(xᵢ,vᵢ,wᵢⱼ)` in the plane with unsigned field

```
xᵢ' = vᵢ,    vᵢ' = Σ_{j≠i} wᵢⱼ³(xⱼ−xᵢ),
wᵢⱼ' = −wᵢⱼ³ (xᵢ−xⱼ)·(vᵢ−vⱼ).
```

Use one variable per unordered edge. Let `g` comprise the two sums
of positions and velocities (four scalar rows) and the three rows
`wᵢⱼ² (xᵢ−xⱼ)²−1` with bilinear squares. For each sign use
`F=σ f−κ Dgᵀg`. There is no constraint on `h,J`. Pair cancellation
and differentiation give `Dg f=U g` with the center shear and graph
cofactors `−2wᵢⱼ²(xᵢ−xⱼ)·(vᵢ−vⱼ)`. Hence every centered ordinary
solution follows this field on its positive graph, and conversely a
finite lifted solution from there remains on that graph.

Along the reference lift `Z`, `G=Dg` has full rank by the reciprocal
pivots `2/wᵢⱼ`; its kernel is exactly the lifted centered tangent
space. For an ambient variation `e`, `b=Ge` satisfies
`b'=(σU−κGGᵀ)b`. A single large integer `κ` gives strict exponential
decay by positive definiteness on real phases and then by continuity
of the Hermitian part on a smaller strip. Subtract `Gᵀ(GGᵀ)⁻¹b`
from `e`. The resulting kernel variation solves the tangent equation
with an `O(|b|)` forcing in the kernel (differentiate the bounded
right inverse). Convolution with the preceding linear bound gives
`O(1+|t|)` on the **entire** lifted space. Reversal changes the
physical sign before damping, never the sign of damping.

### Uniform local transfer

Let `H=2ᵐ≥1` be the least such horizon covering the requested date.
The following bounds hold whenever `H⁴‖y−x‖∞<ε₀` for `x∈S`, with
one sufficiently small fixed `ε₀`, for a centered relative input `y`.
At `y=x` use the reference itself. For exact dyadics use the actual
distance, independently of requested accuracy.

1. Write `J₀=C₁H` for the transport bound. On a unit enlargement
   of the complex range take a quadratic remainder bound `L₀`.
   Initial errors `ρ≤R=cH⁻³` stay below `4J₀ρ`: the integral equation
   bounds the displacement by `J₀ρ + H J₀ L₀ (4J₀ρ)²` before first
   exit, strictly smaller for small fixed `c` and `ρ>0`. Continuation
   and holomorphic dependence give bounded complex flow maps on this
   tube for all durations through `H`. The real lift is uniformly
   Lipschitz initially, so its drift is `O(H‖y−x‖∞)`, an arbitrarily
   small fraction of `R`. This pays for restarting anywhere on the
   actual arc and leaves the clearance and neighborhood margins.
   Cauchy on smaller balls bounds two derivatives by `O(H⁶)`.
2. Take fixed dyadic cell depth `d₁`, `n=m+d₁`, `s=C₂(n+p+1)³`.
   For each duration one polynomial approximates the flow on **all**
   required `2⁻ˢ` start balls to `2^(−4s)`, with polynomial degree
   and log coefficient norm. Specifically, for a retraction `P`
   expand `φ(P(z)+λ(z−P(z)))` through order `4s+O(1)` in `λ`.
   On the fixed complex chart, `|λ|≤c'R` suffices for a bound
   `2^O(s(m+1))` on the polynomial at one; on the required balls
   `|λ|≤2` is allowed by step 1. Taylor truncate in the fixed chart
   argument at degree `O(s(m+1))` on a smaller chart. Glue with
   the tensor binomial weights of [R16c §4](R16c.md#4-variable-normal-order-on-fixed-phase-charts):
   degree `O(s(m+1))` makes the exponentially small weight outside
   the chart margin pay even the displayed growth. This proof uses
   variable normal order when `p` greatly exceeds the launch bits.
   These common polynomials are never computed.
3. The field is fixed rational of bounded degree on the successful
   branch. Boundedness gives one cell depth with complex local time
   radius four in cell units for states, tangents and inverse local
   tangents. The paired labels factor through two local series and
   a mesh transport. On `2^(−5s/4)` start balls difference the common
   duration fits with increment `2^(−2s)` inside the larger balls.
   The error is `2^O(n+1) 2^(−2s)` by the true second derivative
   bound. Substitution into the fixed number of local Taylor and
   transport factors gives common monomial fits of error `≤2^(−3s/2)`
   and polynomial degree and log height as in [R16 §3](R16.md#3-what-one-block-must-learn).
   In this argument local inverse transport is used only within a
   cell; damping need not have a polynomially bounded long inverse.

### Discovery, verification and real input

Here are the bit and acceptance details, including a way to avoid
computing a whole cell of launch functions for one oracle query.

* Use [R16 §§4–5](R16.md#4-launch-only-recursion) with the fixed seven
  rows, `4s` fractional bits and local order `4s`. For a monomial
  basis of size `b` and scaled coefficient bound `2ᴬ`, initialize
  each height with `2^(−A−2s) I`. Reuse only if all exact weights
  have magnitude at most two. Store only splits. Determinant growth
  bounds splits by `b(A+2s)+log₂(b!)` per height; one plus twice
  the total bounds the calls. In fixed dimension `b,A` are polynomial
  on the successful branch. The error per height costs at most
  `poly(b) 2^O(n+1)` times the preceding error plus the fit and
  rounding errors. The resulting `2^O((n+1)(n+1+log(b+1)))` loss
  leaves entry error `≤2^(−7s/5)` for sufficiently large `C₂`.
  Passed starts remain in the smaller balls by the same descent
  estimate. This analysis is relative to the **actual** launch,
  provided the rounded lifted start differs by `O(2^(−4s))`.
* Equivalently for an uncertain launch **train on the reply**, treated
  as an exact rational input. The preceding analysis then uses the
  actual arc of the reply; the cost of uncertainty enters only at
  verification. In either mode obtain the centered rationals exactly
  and enclose initial positive reciprocals by integer comparisons of
  squared endpoints. Use rational interval bounds on all input
  coordinates including uncertainty, rejecting if a squared gap
  cannot be bounded away from zero. On the fixed class the extra lift
  width is at most `C₃` times the input uncertainty plus `O(2^(−4s))`
  by elementary interval arithmetic on a compact positive gap range.
* Repair state and source joins and test [R16 §2](R16.md#2-a-finite-certificate-independent-of-p).
  For the computed state `Y` and kernel `K₀`, bound initial error
  **over the entire input interval** by `δ`, `Y'−F(Y)` by `η₀`,
  `K₀` by `M₀`, `∂₂K₀+K₀ DF(Y)` by `ε`, and diagonal error by `1/2`.
  Let `L₁` bound the quadratic remainder on a unit enlargement.
  Require `0<r≤2^(−p−1)` and

  ```
  2 [ M₀ δ + H ( ε r + M₀ (η₀ + L₁ r²) ) ] < r.
  ```

  Integration of `K₀(t,u)(Z_actual(u)−Y(u))` to a first exit
  excludes that exit, including at zero by the diagonal bound.
  This proves ordinary continuation and correctness even for an
  earlier passing branch. Use the signed field and read at `|T|`,
  retaining physical velocities. Evaluate at the single addressed
  cell by rational division (last endpoint allowed); reserve the
  remaining half tolerance for joint rounding.
* The repaired coefficient tests lose at most `2^O(n+1) poly(s)`
  by convolution at fixed degree and contraction over pairs. Thus
  `η₀,ε` and the reply-only initial defect are `≤2⁻ˢ` and the
  diagonal passes. For some integer `a`, `E=2^(a(n+p+1))` bounds
  `H,M₀,L₁` and the interval width constant, since `s` is polynomial.
  Choose `r=2⁻ᵖ/(16 E⁴)`. The displayed test holds if `δ,η₀,ε≤r²`
  by [margin](../ThreeBody/EightSuspension.lean). In oracle mode ask
  for denominator `2ᵏ` and sup error `≤2⁻ᵏ` with
  `k=2p+12+10a(n+p+1)`. This leaves `E 2⁻ᵏ≤r²/4` and
  `H⁴ 2⁻ᵏ<ε₀` by taking `a` large enough. Increase the internal
  precision multiplier so `2⁻ˢ≤r²/4`. There is no circular choice:
  one may take `C₂` arbitrarily large with fixed polynomial feature
  exponents, and `a=O(1+log C₂)` since the remaining growth in `s`
  is polynomial. This uses linear reply length on the successful
  branch, not the internal cubic precision.
* The exact dyadic mode charges `O(B+1)` launch bits and has zero
  input uncertainty. Both modes charge feature solves by the minor
  bound, local jets by common factorial and input denominator powers,
  and the paired products by a single switch from a kernel state to
  two boundary states. Width is quadratic in the call count up to
  fixed component factors, with `O((4s+1)²)` coefficient columns.
  The residual uses only fixed-depth products, order and predecessor
  masks and doubled-core square sums. Clearing denominators per layer
  costs polynomial bits; the logarithm of path count is linear in
  layer count times log width. Thus construction, checking and
  addressed readout cost polynomial bit work, including `bits(T)`.
* Enumerate integer damping, depths, box and polynomial budgets,
  `C₂` and `a` by finite self-delimiting codes. Dovetail from scratch
  by bit work, giving index `j≥1` share `2⁻ʲ` (for example by the
  two-adic valuation of the step number). Write requests in unary
  precision and charge reply length before using a reply. On bounded
  launches even an atomic reply costs `O(k+1)` bits after at least
  `k` writing steps. Thus failed trials, oracle traffic, setup and
  simulation overhead together cost at most a polynomial in the
  successful work times a fixed scheduling factor. A single successful
  index works for the class; any first acceptance is sound. The
  search never has to reproduce the return computation.

Finally partition `D` into half-open depth-`B` cells. Take the lower
corners of those meeting `S`. Distinct cells give distinct launches;
the fraction is at least `vol(S)` since `vol(D)=1`. With
`H=2^⌊B/5⌋`, `H⁴ 2⁻ᴮ≤2^(-⌊B/5⌋)` tends to zero, so the local estimate
applies for the whole interval and every smaller query horizon. The
choice precedes both date and precision. This completes the two
paper implications.

## 6. Scope and checks

* [EightSuspension](../ThreeBody/EightSuspension.lean) and its
  [contract](../scripts/contracts/EightSuspension.lean) check the
  simultaneous phase change from the two difference equations and
  return identity, absence of a period given a finite phase fibre
  and one irrational ratio, the scalar verification margin, and
  selection of one compact positive-volume class and grid fraction
  given the section measures, null pullback, compact cover and local
  implications. `RealDates` and `GridDates` in `common` are explicit
  **external predicates**. In the application `RealDates j x` includes
  the all-date oracle conclusion for class `j`. `GridDates j B y`
  requires the interval and exact-input cost conclusions if `y` is a
  depth-`B` grid launch in the box. The same algorithm is used in
  every class; only the bounds depend on `j`. Lean does not derive
  these predicates.
* The KS and Ding–Shang inputs, normal form and level passage,
  Fourier solution, differential geometry, compact cover and planar
  adaptation of the R16 bit proof are outside Lean. Reproduce the
  checked part with `lake build`, `lake env lean Play.lean` and
  `lake env lean -DwarningAsError=true scripts/contracts/EightSuspension.lean`.
  No new orbit integration or benchmark is used.
* For TB-1 this gives a comparable-scale recurrent family with a
  compressed history certificate. It supplies neither a numerical
  success threshold nor a general efficient method. Zero padding
  gives a spatial solution on a null set. Even varying the plane
  adds only two parameters to eight in the twelve-dimensional
  spatial launch space. The four centered vertical variations are
  absent from the planar estimate; at nonzero spin two infinitesimal
  rotations account for only two. A spatial conclusion would need
  additional dynamics and a positive-volume construction.
