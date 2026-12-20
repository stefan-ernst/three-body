# R16-close · Spatial prediction with no positive minimum separation

Version 1 · 20 December 2026 · TB-148 · [Register](../RESEARCH.md) ·
[Comparison](../PRIOR_WORK.md#tb-148--predicting-through-arbitrarily-small-binary-gaps) ·
[Lean reductions](../scripts/contracts/BinaryClearance.lean)

**Question.** Can prediction cost polynomially many bit operations in
date length and precision on a fixed positive volume of spatial launches
whose inner separation has infimum zero? What does it cost to certify
that the calculation has not continued through an earlier collision?

**Conditional paper theorem (promise).** Fix `G=1` and positive rational
masses with unequal inner masses, for example `(1,2,1)`. Assuming the
lunar family described in §1, with the [paper repair](R16-close-T.md)
to the argument in [Zhao §§3, 4.2, 6–7](https://arxiv.org/pdf/1308.2484),
there is a compact set of positive Lebesgue measure in the twelve
relative launch coordinates of [R16e](R16e.md) with the following
properties. One can also take the product with a bounded closed box
of center positions and velocities with interior, giving positive
18-volume after a fixed linear change of coordinates.

* Each launch has ordinary motion for all real times. The outer two
  gaps stay bounded away from zero. The inner gap `r` comes arbitrarily
  close to zero in both directions, yet for one `c>0` and every `H≥1`
  it is at least `c/H²` **throughout** `[-H,H]`.
* One algorithm takes a dyadic oracle for the launch, a signed rational
  physical date `T` and `p≥0`. It returns all Cartesian positions and
  physical velocities with joint Euclidean error at most `2⁻ᵖ` in
  `poly(1+bits(T)+p)` bit work. Center at rest at the origin for the
  relative version. A request `k` returns integers over `2ᵏ` with
  sup error at most `2⁻ᵏ`; charge writing `k` in unary and reading the
  entire reply. Every valid choice of replies works. No phase, energy,
  regularized date, gap bound or samples are given.

The family and polynomial are existential and mass dependent. The
algorithm need not recognize the family. It certifies a regularized
calculation; the ordinary-motion promise identifies its answer. A
separate sound check of the **whole ordinary segment** below costs
`O((1+|T|) poly(1+bits(T)+p))` on the same family. Getting rid of
this extra factor for that check is open. This is neither an answer to
[R8](R8.md) for each rational launch nor a grid-density assertion.
The exact-grid question is TB-170.

**Physical input (TB-185, TB-198).** The linear truncation
in Zhao Appendix B, Lemma B.1 does not control the quadratic action
term in the Hessian determinant. The [one-sided calculation](premise-audit.md#two-different-torsion-tests)
still gives nonzero torsion for large `β` in the limit from regular
coordinates. [R16-close-T](R16-close-T.md) gives a paper repair in
a regular section and a separate zero-energy family argument.
Lean checks the limiting algebra. Unequal masses avoid the octupole
cancellation; they do not justify the truncation.

## 1. What is transported

Use canonical Jacobi pairs `(Q,P)` (inner), `(Y,V)` (outer), with
reduced masses `μ,ν`. Write the physical Hamiltonian as

```
F = |P|²/(2μ) − m₀m₁/r + |V|²/(2ν) − U(Q,Y),     r=|Q|,
```

where `U` is the sum of the two positive outer pair potentials.
For fixed `f=−F(launch)>0`, Zhao §3 uses quaternions `z,w` with

```
Re(z̄ i w)=0,       (z,w) ≠ (0,0),        (z,w) ~ (e^{iθ} z,e^{iθ} w),
Q=z̄ i z,           r=|z|²,              rP=z̄ i w/2,
K_f=|w|²/(8μ) − m₀m₁ + r (f + |V|²/(2ν) − U(Q,Y)).
```

The zero moment quotient times the outer pair is symplectic of
dimension twelve. On `r>0` this is the canonical physical chart
(Proposition 3.1); `K_f=r(F+f)`. On `K_f=0` its time `τ` satisfies
`dt=r dτ`. The Hamiltonian and the quotient extend through `z=0`:
there `|w|²=8μm₀m₁`. The KS fibre circle is removed **before**
studying spatial rotations. A horizontal lift need not itself be a
linear torus motion.

Here is the dynamical input required from [R16-close-T](R16-close-T.md),
which replaces the torsion and family selection in Zhao §§6–7.
At fixed nonzero angular momentum vector `J`, quotient by its
axial rotations. The resulting eight-dimensional symplectic space
has analytic invariant Lagrangian four-tori with linear Diophantine
flow `θ'=ω` from the isoenergetic theorem. Take the ones meeting the
collision locus after reconstruction. The measure statement uses
variation of `|J|`, direction and energy, not the volume of one reduced
level. The predictor assumes this KAM and intersection result. We
avoid the vanishing odd mass factor in Appendix A at equal inner
masses when using the octupole term of Lemma 7.2.

**Axial angle.** In the lunar region of §4.2 the outer angular
momentum `Y×V` dominates the inner one: the former has magnitude
comparable to `√a₂` at bounded outer eccentricity away from one,
the latter is `O(√a₁)` including the degenerate inner ellipse. These
strict margins persist for the small perturbations in the construction.
Thus `(Y×V)·J>0`; `Y` projects nontrivially into `J⊥`. Use its
normalized projection to trivialize the axial circle over the reduced
torus, fixing axes for this `J`. This gives a global analytic section
and an analytic angular speed `b(θ)` by equivariance. Solve
`ω·∂v=b−β`, `β=mean b`, by division by `2πi k·ω` for `k≠0` in
turns. The polynomial divisor loss preserves a narrower analytic
strip. The actual axial angle is `φ+v(θ)` where `φ'=β`. We obtain
an embedded five-torus with translation `(ω,β)` even if the fifth
frequency is resonant. Its tangent is isotropic: on the fixed
momentum level the restricted symplectic form is pulled back from
the reduced one. The lifted torus is invariant under axial rotations.

The scalar `r` depends only on `θ`. Its minimum there is zero and
its mean `a` is positive: at a zero the Hamiltonian equation gives
`z'=w/(4μ)≠0`. The same Fourier division gives a bounded primitive
`u` of `r−a` along `ω`. Consequently

```
t(τ) = aτ + u(θ+ωτ) − u(θ),         |t(τ)| ≤ (sup r)|τ|.
```

This gives a linear horizon **in both directions** without a
pointwise positive lower bound for the clock speed on the torus.
Reduced density in either direction gives the arbitrarily close
approaches. None of the cohomological solutions are machine inputs.

## 2. Clearance in the two measures

**On a transverse torus.** The smooth normal coordinates to collision
can be taken to be the three free components of `z`: locally fix the
circle using `w≠0`, and solve the moment equation, linear in `z`.
Their norm is comparable to `√r`. Transversality on the torus makes
the Haar volume of `√r≤s` at most `C s³` by a finite chart cover of
the zero set. The axial direction is tangent to collision, so the
same argument works on the reduced torus. `√r` is Lipschitz in
regularized time by bounded `z'` in the local sections. Translations
preserve Haar measure. A grid of spacing `s` covers `[-A,A]` in
`O(1+A/s)` probes; enlarge the threshold by a fixed factor. The
measure of paths reaching `r≤s²` is `O(s³+A s²)`. Take `A=2ⁿ`,
`s=2⁻ⁿ` and sum. Almost every launch phase eventually clears this
floor at every dyadic horizon. The clock formula transfers the
inverse-square bound to physical time with torus-dependent constants.
Changing the time-invariant probability on this torus to physical
time weights Haar by `r/a`, which preserves null sets off collision.

**Across tori.** A statement for each torus separately need not
settle the ambient volume. Use the positive shell measure in
[R16-close-T §4](R16-close-T.md#4-fixed-energy-selection). Remove
all exact hits: flowing the codimension-three collision locus for
one additional real parameter gives a null set by a countable
cover of the smooth flow domain by compact patches. On the remaining
tori's ordinary phases the bounded clock correction gives both
infinite physical time directions. Off collision the KS quotient is a symplectic
change of coordinates. In the energy-shell convention
`δ(K_f) dvol = r⁻¹ δ(F+f) dvol` there, so passing back to the
physical shell multiplies by `r`; equivalently restrict to launch
charts with `r` bounded below. Varying energy gives ordinary phase
volume by coarea (`dF≠0` in the lunar region, e.g. `V≠0`). One
could also scale one negative energy shell by Newtonian similarity:
the energy scales by the inverse length factor, giving a transverse
parameter. We do **not** disintegrate this volume into phase measures.

Restrict first to uniform bounds for `|F|,r,|Y|,|V|` and positive
lower bounds for the outer gaps along the entire motion; §3 justifies
the uniform selection. At any fixed physical time, the image under
the ordinary flow of these launches has the same volume by Hamiltonian
volume preservation on its open domain. At fixed `Q,Y,V` the allowed
`|P|²` ranges in `2μm₀m₁/r + [-C,C]`. Its three-dimensional momentum
shell has volume `O(r⁻¹ᐟ²)` for small `r`, by differencing the
`3/2` powers of the endpoints. Hence

```
vol{r(t)≤ρ} ≤ C ∫₀^ρ r² r⁻¹ᐟ² dr = O(ρ^(5/2)),
|(r^(3/2))'| ≤ (3/2) √r |P|/μ ≤ L.
```

Cover the signed physical interval by spacing `ρ^(3/2)`. A hit at
any real time forces a sample below `(1+L)^(2/3)ρ`, giving total
volume `O(ρ^(5/2)+Hρ)`. No independence or avoidance between
discrete probes is assumed. With `ρ=H⁻²` the dyadic tail is summable.
In fact `H^(−1−ε)` works for each fixed `ε>0`. We use the simpler
square throughout. With `u=√r` in regularized time or `u=r^(3/2)`
in physical time, [hit and clearance](../ThreeBody/BinaryClearance.lean)
check the sampling and Borel–Cantelli argument at exponents `1,3`
respectively. `both` uses only the **upper** clock bound to get one
constant for all horizons in both variables on a positive subset.

## 3. A fixed polynomial field and a uniform family

Write the pair `z,w` as a column `ξ∈ℂ⁴` using the complex structure
of left multiplication by `i`. Keep the 16 real coordinates of the
Hermitian matrix `B=ξξ*`, the outer pair, `f` with `f'=0`, and two
positive reciprocal outer lengths `d_j`. This is a 25-variable
real field. In particular `r,Q,rP`, the moment and `|w|²` are real
linear forms in `B`: they are invariant quadratic forms. The graph
is defined locally at every reference point by

```
all 2×2 minors of B (real and imaginary parts),   moment = 0,
d_j² |Y+c_j Q|² − 1 = 0
```

with the fixed signed Jacobi coefficients `c_j`. Call these rows `g`.
Use the nonzero positive rank-one component. Indeed a positive
diagonal pivot determines the remaining block by the Schur complement;
choosing the pivot component of `ξ` real positive gives a local
analytic inverse modulo phase. The minors have rank nine there,
the moment is regular since its differential upstairs vanishes only
at the excluded origin, and the last pivots are `2/d_j`. Thus `Dg`
has rank twelve and kernel precisely the graph tangent, including
the free `f` variation. Do **not** constrain `K_f` in this test.

For clarity, form the Hamiltonian derivatives upstairs first, replacing
outer inverse lengths **after** differentiation (the derivative of
`1/|D|` is `−D/|D|³`). The resulting inner equation is
`ξ'=A(B,Y,V,f,d) ξ`: gradients of the invariant quadratics are
linear, the canonical matrix commutes with the phase, and all
coefficients are polynomials in the stored variables. Set
`B'=AB+BA*`, keep the outer Hamilton equations and set
`d_j'=−d_j³ (Y+c_j Q)·(Y'+c_j Q')`. Here `*` denotes the real
coordinate formula, continued polynomially when complexifying.
All coefficients are rational. This defines a polynomial `D` on
the entire ambient space, tangent to the graph by equivariance,
moment conservation and differentiation. Use for elapsed time

```
D_σ = σ D − κ Dgᵀ g,                    σ=sign T ∈ {±1}.
```

At zero date either sign works. The clock readout below is increasing
elapsed physical time for both signs. There is no change of sign in
the stored physical velocities. Initialization uses ordinary Jacobi
data, the computed energy, a Hopf section and `w=−2 i z P`; forming
`B` removes the choice of section. For example, write `z=u+v j`
with `u,v` complex. Then `Q_i=|u|²−|v|²` and `Q_j+iQ_k=2i ūv`.
Select a component with certified positive squared modulus
`(r±Q_i)/2`, make it real positive and solve for the other. At
launch the larger component is uniformly safe; interval selection
can take the larger certified lower bound. Only arithmetic and
positive square roots on bounded, safe intervals are needed.

**Uniform selection.** First cover the assumed family by countably
many compact witness classes as in [R16-eight §4](R16-eight.md).
Use embedded five-torus parametrizations `Z` in the graph coordinates.
Bound on a common open complex strip, impose a positive lower
chord bound `|Z(x)−Z(y)|≥c dist(x,y)` on real phases and bound
frequencies. Keep the closed Diophantine inequalities on the first
four frequencies. Require the graph identities, positive trace and
reciprocal margins, `K_f=0`, constant `f>0`, fixed nonzero momentum
on each torus, isotropy, the translation differential identity and
axial equivariance. Require a zero of `r` somewhere and a positive
mean margin; the marked launch has `r` bounded below. Keep a bounded
physical launch box and the initialization identity. All upper
bounds may be integers and all positive margins reciprocal integers.
These are closed conditions under locally uniform convergence with
derivatives, using local pivot charts for the symplectic form.
Normal families and compact phase parameters give compact projections.
Bounds on the primitive in §1 follow uniformly from the common strip
and divisor inequalities. The chord and derivative bounds give
uniform analytic inverse charts on coordinate projections by the
inverse function argument of R16-eight §4.

Intersect with the Borel condition of ordinary existence on every
bounded interval (countably many open domains). Some class retains
positive measure by the shell argument above. Apply the physical argument
of §2 on this class. On a positive subset one dyadic onset works;
all smaller dates are covered by that onset's interval. The floor
conditions are Borel by continuity and rational time tests. Take a
compact positive subset by inner regularity. On it the clock bounds,
outer margins, and both inverse-square floors are now uniform, while
reduced density still forces infimum zero on every orbit.

## 4. Why the ambient probes work through close encounters

The long-map argument needs variation estimates on a complex **phase**
strip, including starts displaced in arbitrary coordinate directions.
Being analytic in regularized time for a short step would not suffice.

First fix `f`. Write `Ω` for the quotient symplectic form, `L` for
the five tangent columns, and `R` for the two infinitesimal rotations
about orthonormal axes perpendicular to `J`. These are bounded
analytic columns in the graph tangent of dimension twelve. They
transport by the fixed-`f` variational equation: use the translation
identity and rotation equivariance of `K_f`. The graph embedding
does not have to be canonical. By the momentum identity,

```
Lᵀ Ω L = 0,      Rᵀ Ω L = 0,       Rᵀ Ω R invertible
```

(the off-diagonal entry is `±|J|`). This also holds at collision:
right quaternion rotations induce spatial rotations on the quotient,
and the inner momentum extends quadratically, as the moment of this
linear action, agreeing with `Q×P` on the dense ordinary chart.
The symplectic form and identities extend using the analytic pivot
charts in §3. The rotation plane splits off, leaving the five
tangents Lagrangian in its ten-dimensional complement.

For a fixed-`f` variation `e`, `LᵀΩe,RᵀΩe` are constant by
symplectic transport. Their common kernel on the tangent is `im L`.
Let `C=(LᵀL)⁻¹Lᵀ` in ambient coordinates. Thus

```
|e−LCe| ≤ C₀ (|LᵀΩe| + |RᵀΩe|),
(Ce)' = (C' + C A₀)(e−LCe)
```

where `A₀` is the signed ambient linearization along the graph.
The second identity follows by differentiating `CL=I`. For the first,
stack `C` with the conserved rows on the tangent; injectivity and
compactness give a uniform inverse bound. All these identities extend
to a common smaller strip by analytic continuation in the phases,
using bilinear transposes. Rank persists by the pivot charts and
uniform minor bounds. Real translations preserve the strip. Integrating
gives `O(1+|τ|)` for every fixed-`f` tangent transport, either sign.
For the free `f` coordinate its variation is constant, and the extra
forcing is bounded times that variation. Subtract its constant coordinate
column (the graph equations are independent of `f`) and convolve to
get `O((1+|τ|)²)` on the full graph tangent.

Finally let `Q₀` be the orthogonal row projection of `G=Dg` on real
phases, analytically continued by independent row charts. For the
linearization `A_κ=σ Jac(D)−κGᵀG`, a normal component `w=Q₀e` satisfies
`w'=(Q₀'+Q₀ A_κ)w` by invariance of the graph tangent. This requires
only tangent invariance, not polynomial ideal membership. On its
range the real quadratic form of `GᵀG` has a uniform positive
lower bound. A fixed integer `κ` makes the Hermitian part of the
normal evolution `≤−1` there, first with slack at real phases and
then on a smaller strip by continuity. The complementary component
is forced in the tangent by `O(|w|)`; integrate as in
[R16a §3](R16a.md#3-the-field-actually-learned). This proves the
full ambient forward bound `J=O((1+A)²)` through elapsed `A` for
each sign. It uses no lower bound for `r` on the torus and no long
inverse of a damped transport.

## 5. Learning the regularized solution from the launch

Take `H` the smallest power of two at least `max(1,|T|)`. By §1 a
fixed dyadic multiple `A` of `H` brackets `|T|` with at least unit
clock slack, for either sign. Try such multiples, without knowing
which suffices. Use a fixed small step `h=2⁻ᵈ`, `2ⁿ=A/h`, internal
scale `s=C₁(n+p+1)³`. We spell out the transfer of the
[R16](R16.md) algorithm because its physical reciprocal field would
be unbounded on this family.

1. At every phase, derivatives of the flow of `D_σ` through order
   four in the **ambient initial state** have analytic phase extensions
   of size `2^O(n+1)`. Order one is §4; each higher one solves the
   same linear equation with forcing a fixed sum of products of lower
   jets and bounded field derivatives. For real starts within
   `ρ=c/(1+A)⁵`, variation of constants bounds displacement by
   `2Jρ`: absorb the quadratic term using `4AJ²L₀ρ<1` with a local
   remainder bound `L₀`. Decrease `c` to absorb `O(AJ²ρ)` also
   for the change of propagator on each subinterval. The same finite
   induction through order five now bounds real Taylor remainders
   on these displaced paths. All constants are uniform.
2. For a given duration, on each fixed chart retract to `Z(θ(y))`
   and take the order-four ambient Taylor polynomial of the flow
   there in `y−Z(θ(y))`. On all `2⁻ˢ` restart balls in its smaller
   chart this costs `2^O(n+1) 2^(−5s)` error. The expression is
   analytic and `2^O(n+1)` on a fixed complex chart. Taylor truncate
   **that expression in `y`** to degree `O(s+n+1)`, then combine
   by the binomial weights of [R16a §5](R16a.md#5-one-polynomial-on-the-union-including-shrinking-strips).
   In the fixed normalized box the local coefficient sums are at most
   `2^O(s+n+1)`; a fixed chart margin and degree a sufficiently large
   multiple of `s+n+1` make the weight of all invalid charts pay
   even this bound. Thus one polynomial per duration works on the
   entire union with error `≤2^(−4s)` and polynomial degree and log
   height. No orbit or torus is supplied to construct it.
3. Use [R16 §§3–5](R16.md#3-what-one-block-must-learn) in dimension
   25. A kernel label factors through a local tangent, a forward mesh
   transport and a local inverse. Fixed small `h` gives complex time
   radius four in cell units for the three local series (state and
   both linear equations). On `2^(−5s/4)` balls, difference the
   common duration polynomials at increment `2^(−2s)`, paying
   `2^O(n+1) 2^(−2s)` by the **true** second derivative and value
   errors. Substitution into the fixed number of local factors
   gives label fits to `2^(−3s/2)` with polynomial degree and log
   height: Lie differentiation increases degree by a constant and
   coefficient norm by `O(j+1)` before division at order `j`.
4. Enclose the launch lift by interval arithmetic with square roots
   by integer comparisons, rejecting unsafe denominators. Ask for
   `k=4s+c₀` bits, with fixed padding and comparable internal
   rounding, so the rounded start is within `O(2^(−4s))` of the
   true one. Learn relative to the **true** reference with this
   initial rounding error. There is no claim that the rational
   reply lies on a torus. For `b` scaled monomials and log height
   cap `B`, start each length with `2^(−B−2s) I`. If all exact row
   weights have magnitude at most two, reuse and do not train.
   Otherwise split, passing the rounded left endpoint to the right,
   and replace a row of weight exceeding two in absolute value.
   Store only splits. The determinant count is at most
   `b(B+2s)+log₂(b!)` splits per height, aborting outside the box.
   With local degree and fractional bits `4s`, the error amplification
   per height is `poly(b) 2^O(n+1)`. The resulting loss
   `2^O((n+1)(n+1+log(b+1)))` leaves label error `≤2^(−7s/5)`.
   The descent bound `2^O((n+1)²) 2^(−7s/5)` prevents a first start
   outside the smaller balls. Use large fixed `C₁`, including for
   small inputs.
5. Compile dyadic matrix products on cell bits. A paired kernel
   switches once to two boundary products, so width is at most
   quadratic in the call count up to fixed factors. Repair state
   and source joins. Apply the [R16 §2](R16.md#2-a-finite-certificate-independent-of-p)
   residual and diagonal tests to this field with initial discrepancy
   `δ₀` over the **entire reply interval**. For state residual `η`,
   adjoint defect `ε`, kernel bound `M`, diagonal error `≤1/2`
   and quadratic bound `L₀` on a unit enlargement, require

   ```
   2[M δ₀ + A (ε R + M (η + L₀ R²))] < R,     R=2^(−⌊s/2⌋).
   ```

   The first-exit argument gives uniform Euclidean error `<R` for
   the regularized polynomial state. Contraction of squared coefficients
   over at most `2^(2n)` addresses loses at most `2ⁿ` in root norm;
   repairs, local derivatives and fixed products cost `poly(s) 2^O(n+1)`.
   Thus `δ₀,η,ε≤2⁻ˢ` and the diagonal passes, with `M,L₀` and the
   state bound at most `poly(s) 2^O(n+1)`. Increase `C₁` for the
   displayed strict inequality. This test proves bounded existence
   for `D_σ`, not positivity of `r`.

The feature dimension is polynomial because the field dimension is
fixed. Exact solves with `l`-bit cleared entries have minors of
`O(b(l+log(2b)))` bits. The fixed rational leaf equations use factorial
denominators times input and field denominators to powers `O(s+1)`.
Round weights and endpoint scalars, leaving the matrix products
implicit. Products, predecessor and order masks, and doubled products
for the tests have polynomial width; a contraction pays the sum of
layer bit heights plus the logarithm of its path count. Hence the
above computation, including reading the reply, costs polynomial bit
work in `n+p+1`. The successful depth, padding, damping, box, horizon
factor and integer polynomial budgets can all be tried by dovetailing
as in [R16-eight §5](R16-eight.md#5-a-planar-predictor-and-its-cost).
Give trial `j≥1` fraction `2⁻ʲ` of elementary work, charging requests
and replies. Even atomic replies on bounded inputs have length `O(k+1)`
after `k` request steps. Any fixed successful trial therefore pays
for the preceding failures with polynomial total overhead.

## 6. A clock prefix and one velocity division

Let `W` be the certified piecewise polynomial state in elapsed
regularized time. The clock approximation is the integral of the
**linear** observable `r(W)`. At any rational address, integrate
the current local polynomial up to its addressed fraction, and all
preceding ones from zero to one, including the factor `h`. For the
latter multiply the cores by a two-way less-than mask against the
given binary index, summing each bit as it is read. The right endpoint
of the last cell covers `A`. This costs polynomial work: division by
`j+1` on column `j` uses at most a factorial common denominator;
evaluation at a fraction costs at most its bit length times the degree
in additional denominator bits. No growing clock coordinate enters a
dictionary. With `C_r` a rational upper bound for the linear norm, the
uniform clock error is `e=C_r A R`.

Require the lower clock enclosure at `A` to exceed `|T|`. Begin
with `[0,A]` and compare the two interior quarter points `s₁,s₂`
(one and three quarters) with `|T|`. If the upper clock enclosure
at `s₁` is strictly below the target, discard the first quarter;
otherwise require the lower at `s₂` strictly above it and discard
the last quarter. Reject if neither comparison succeeds. Only the
**true** clock must be increasing. On the successful trial it has
derivative at least `δ=c'/A²` by §2. Thus one comparison succeeds
whenever `4e<δ(s₂−s₁)` by [probe](../ThreeBody/BinaryClearance.lean).
No equality oracle is used. Stop at bracket length `≤λ=2^(−⌊s/4⌋)`.
All comparisons have the required slack since `8e<δλ` for large
fixed `C₁`. There are `O(n+s+1)` steps and dyadic address bits.

Evaluate `W` at the bracket midpoint. Bound the true state there
and over the bracket by adding `R+L₁λ` to the point enclosure,
where `L₁` majorizes `|D_σ|` on the certified enlarged state ball
by absolute coefficients. This computable bound may be loose:
on the successful branch `L₁≤poly(s) 2^O(n+1)` suffices. Compute
intervals for `Q,Y,V,r,rP`, require positive denominator interval
and divide to recover `P`. For a true numerator `v` of magnitude
at most `M₁`, gap at least `δ`, and respective errors at most
`b≤δ/2`, the quotient error is at most

```
2b/δ + 2M₁ b/δ².
```

This follows by splitting the numerator and denominator errors
([velocity](../ThreeBody/BinaryClearance.lean)). Apply also to interval
extremes with `b=O(R+L₁λ)` large enough for the full widths.
The numerator is bounded on the compact tori. The `O(A⁴)` loss
therefore adds only `O(1+log A)` accuracy bits. Undo the fixed Jacobi
linear change, adding the center `X₀+TV₀` and velocity `V₀` with
input uncertainty `O((1+|T|)2⁻ᵏ)`. Require a dyadic answer whose
maximum coordinate distance to every interval endpoint is at most
`2⁻ᵖ/5`; `√18<5`. Outward intervals and rounding to `p+5` places
suffice on the successful trial. This closes the joint error bound.

**Soundness of the search.** None of `δ`, the torus or its constants
are used to accept. On the promised launches the actual regularized
trajectory solves every tried signed damped field on the graph by
§3; uniqueness and the residual test enclose it. The true clock has
the unique target time between the retained endpoints. Thus even
an earlier passing trial returns the right ordinary state. This is
where all-time ordinary motion is used. In particular a regularized
solution with positive gap at the output need not be an ordinary
solution from the input.

## 7. What an independent ordinary check costs

For a sound verifier without that promise, also require, in **each**
cell including both endpoints,

```
P_i(u) = r(W_i(u)) − C_r R > 0,        0 ≤ u ≤ 1.
```

Start from the exact ordinary graph lift of any launch in the reply
box (require the initial interval tests of §3). Until a first failure,
the true lift agrees with the bounded polynomial solution by
uniqueness. The extra test keeps `r` positive on the whole compact
interval. The reciprocal identities `d_j² |Y+c_j Q|²=1` and bounded
state keep the outer gaps positive. The rank-one component cannot
reach the vertex with `r>0`, and the readout stays bounded for that
interval. Hence ordinary continuation, or continuation in a positive
pivot chart, excludes a first failure. The increasing clock covers
the target, proving ordinary existence and the same endpoint accuracy
for the entire reply box. On the successful trial `δ>2 C_r R` so all
these strict tests pass.

Here is an explicit polynomial per-cell cost. Check `P_i(0),P_i(1)>0`
and exclude real roots of
`(1+x²)^D P_i(x²/(1+x²))`, `D=deg P_i`. This covers `[0,1)`;
positive constants pass directly. For degree `d>0` use the signature
of the `d×d` Hermite matrix of root power sums of orders `j+k`,
`0≤j,k<d`. To recall the argument (compare
[Nathanson, Lemma 1 and Theorem 1](https://arxiv.org/pdf/1911.01745)),
its quadratic form sums the squares of the values of a real polynomial
of degree `<d` at the roots, with multiplicity. Interpolation permits
arbitrary values at distinct roots subject to conjugation. Each real
root contributes one positive square, each conjugate pair one of each
sign, and unused dimensions are null. Thus signature zero excludes
even a repeated real root. Power sums follow from traces of companion
matrix powers through `2d−2` with polynomial bits by clearing a common
denominator. Symmetric elimination uses nonzero diagonal pivots or a
two-by-two off-diagonal pivot when the diagonal vanishes; Schur entries
are ratios of minors, so exact reduced arithmetic still costs polynomial
bits. The transform itself has only binomial coefficient growth.

There are `A/h=O(1+|T|)` cells on the successful trial. The test
can stream them with polynomial space. To keep this time dependence
in the search, in round `l` run trials `1≤j≤l` from scratch, each
for at most `2^(l−j)` steps of the same fixed program on its decoded
parameters. A binary countdown costs at most `O(l)` per step, including
reset costs amortized over the slice. By the successful round
`l=O(1+bits(T)+log(p+1))`; the geometric sum costs at most a fixed
multiple of the successful work times this polynomial overhead.
This is a price for
one method, not a lower bound. Contracting small residuals by sums
of squares does not test a pointwise lower bound on a different
array. **R16-close-V:** can an independently sound ordinary-segment
verifier succeed on this family in `poly(bits(T)+p+1)` bit work,
without a clearance witness or a scan? A polynomial-cost construction
and verification of all-cell positivity with sufficient slack would
resolve this direction. [R20i](R20i.md) supplies ordinary soundness
in a different rational-input model; its general termination result
does not give this cost.

## 8. Proof boundary

[BinaryClearance](../ThreeBody/BinaryClearance.lean) and the
[independent contract](../scripts/contracts/BinaryClearance.lean)
check the signed sampling estimate and almost-everywhere implication,
the common physical and regularized floor given speed, one-time
volume and an upper clock bound, the two-probe comparison and the
division inequality. They also check the polynomial cancellation and
limiting determinant in R16-close-T. The KAM input, physical volume and differential
estimates, quotient construction and transport, learner specialization,
oracle and bit analysis, and ordinary scan are paper arguments. In
particular the contract does not turn a real launch into a verified
Cartesian machine run. No numerical sampling is used for these claims.
