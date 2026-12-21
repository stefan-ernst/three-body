# R20d-window · A cancellation test for the whole spin interval

Version 1 · 21 December 2026 · TB-179 · [Register](../RESEARCH.md) ·
[Sources](../PRIOR_WORK.md#tb-179--a-curvature-test-on-a-bounded-variation)

**Question.** Can we detect the opening of *any* genuine vertical
instability interval without first finding a real spin inside one?
The labels surviving [R20d-gap §2](R20d-gap.md#2-exact-selection-rule)
are dense in the sweep. Even if a particular first-order coupling
vanishes, combinations of other modes could produce an opening.

**Paper result.** On the nonperiodic planar family of R20d-gap, take
two fixed good target angles as in §1. For sufficiently large recurrent
`N`, use a coordinate `−1≤z≤1` on the resulting scaled spin window.
Let `G` be the subset on which the odd return is uniformly hyperbolic.
There is a converging calculation of complex numbers `J(k,n)`,
`k∈ℤ²`, `n≥0`, with these properties:

* `π |J(k,n)| ≤ length_z(G)` for every `k,n`.
* `G` is empty **if and only if** all the numbers vanish. In that
  case one analytic metric on the section controls the odd products
  uniformly over the entire window, including every resonance.
* If `G` is nonempty, some **finite** mode cutoff and iteration
  separate a moment from zero by more than the error bound in §5.
  The finite expressions use the odd map on the torus. Their poles
  come only from resonances of the third return. The first expression
  is a single Fourier value divided by an explicit angle derivative.

This is a criterion, not a nonvanishing result. We have no enclosure
of a Newtonian moment excluding zero. The test takes analytic section
data, including the planar embedding and two endpoint frames. It is
not a procedure for obtaining these data from a rational launch.

## 1. A small interval with exact endpoints

Use the external and paper premises of [R16-tilt](R16-tilt.md),
[R20d-torus §§1–3](R20d-torus.md) and [R20d-gap §§1–4](R20d-gap.md).
In particular fix the matched energy, equal masses, `t>0` small,
`ρ=t/N`, angular momentum `j=ρu`, fixed Diophantine long base `α`
in turns, and interior actions. Set `M=3N`. The map `Q` follows a
third circuit and undoes a permutation. It acts on the same torus by
the translation `ζ`, with `Mζ=α+p`, `p∈ℤ²` constant on the spin
interval. The odd block is in `SL(2,ℝ)`. Its `M`-product is the
long block. Short and long exponential growth are equivalent, since
there are only finitely many intermediate factors and their inverses
for fixed `N`. The same holds for uniform boundedness.

**Normalize the short map.** Apply the weighted elimination of
R20d-gap §4 to `Q` itself. A fast index resonant for the rotation
of `Q` is resonant for its cube, so the same finite exclusions
through length 67 suffice. There is no order-`λ` invariant term
(`λ=√ρ`). The retained order-`λ²` Hamiltonian is `K/3`: cubing
adds three identical invariant terms. Indeed the order-one
elimination for the cube is unique since no weight-three monomial
is invariant, and an order-two change alters its next coefficient
only by a rotation difference. Thus the cube has the same retained
`K` as in R16-tilt §4. The changes preserve reflection and the
short map has angle-independent retained factors as before.

The single short odd matrix at fixed actions is therefore
`D(I,u)=Rot(ρνu/3)+O(ρ²)` up to error `O(ρ^33)`; `Rot` uses radians.
Orient angles so the slope is positive. The long construction
in R20d-gap §4 uses `M` short steps in place of `N` full ones.
It gives `I=I_*(u)+O(ρ^32)` on the exact torus, where `I_*` solves
the retained frequency equation. Since `∂_I D=O(ρ)`, the short
block there is `D(I_*,u)+O(ρ^33)`. All estimates are on fixed
smaller complex domains, also with one spin derivative.

Conjugate the constant by a spin-dependent matrix close to identity
to make it `Rot(β(u)/M)`. To avoid shrinking spectral separation,
diagonalize `D(I_*,u)^M` first, as in R20d-gap §4: its angle
`β(u)` tends to `tνu` with its derivative. The short constant
commutes with this noncentral rotation and is itself a rotation
in that frame. Take the indicated branch by the short expansion
and the smallness of `t`. Write `ε=ρ^32`. We now have

```
short: B(x,u) = Rot(β(u)/M) + O(ε/M),
long:  B_M(x,u) = Rot(β(u)) + O(ε).
```

**Choose endpoints.** Pick distinct fixed long angles `b₋<b₊`
strictly inside the limiting sweep, satisfying the doubled normal
divisors of [R20d-torus (2)](R20d-torus.md). Such choices exist
in any two prescribed open subintervals by the summable exclusion
estimate, decreasing the fixed divisor constant if necessary.
Choose them close enough that the closed complex disk on their
diameter has slack in the inverse-angle chart; the uniformly
near-affine `β` allows this. For each endpoint the long solve in
R20d-torus §3, started at `β⁻¹(b±)`, gives

```
β(u±) = b± + O(ε),     P± = Id + O(ε),
P±(x+α)⁻¹ B_M(x,u±) P±(x) = Rot b± .
```

In that same frame the short matrix `C` satisfies
`C(x+α) Rot b± = Rot b± C(x)` by commutation of iterates.
In the rotation eigenbasis the base and doubled normal divisors
kill all nonconstant entries and both off-diagonals. The remaining
real constant is a rotation, and `C^M=Rot b±`. Its angle is
`b±/M`: the possible roots are spaced by `2π/M` and the error
is `O(ε)=o(1/M)`. In particular

```
P±(x+ζ) − P±(x) = O(ε/M).
```

Indeed move the endpoint rotation to the right in the short
conjugacy and commute it past `P±−Id`; this commutator costs
`O(ε/M)`. Merely bounding the two frames separately would lose `M`.

Let `b(z)` interpolate `b₋,b₊` affinely at `−1,1`. Define `u(z)`
by applying `β⁻¹` to the affine interpolation of `β(u₋),β(u₊)`.
Then `u'` is bounded above and below by positive constants on the
real window. Interpolate `log P±` affinely and exponentiate to get
`P(x,z)`. This preserves determinant one, reality and the short
difference estimate by bounded analytic derivatives near identity.
Consequently

```
A(x,z) = P(x+ζ,z)⁻¹ B(x,u(z)) P(x,z)
       = Rot θ(z) + (1−z²) O(ε/M),     θ(z)=b(z)/M=θ₀+s z,
s = (b₊−b₋)/(2M) > 0 .
```

Here `2s≤1`. Before division the error is `O(ε/M)` on a disk
slightly larger than the unit disk and vanishes at both endpoints.
Remove the two zeros and apply maximum modulus on that larger
circle. This also gives the required bounds after a fixed phase
strip loss. The real projective angular speed in `z` is strictly
positive, `s+O(ε/M)`, in every direction.

## 2. A contraction on the circle, without real small divisors

Use complex coordinates `(v₁+i v₂,v₁−i v₂)` on the complexified
real plane. Rotations become `diag(l,l⁻¹)`, `l=exp(iθ)`, and
real determinant-one matrices act by disk automorphisms on the
ratio of the coordinates. Write the transformed matrix as

```
[ l + W a      W b₁       ]      W=1−z²,   E=l²,
[ W c          l⁻¹ + W d  ]      f₊(x,z)=f(x+ζ,z).
```

An invariant ratio `m` must solve

```
m₊ − E m = W F(m),    F(m) = l (b₁ + a m − d m₊ − c m m₊).      (1)
```

This is exact by cross multiplication. Denominators stay nonzero
for `|m|≤1` by the small perturbation. For functions continuous on
the spin circle take the complete Fourier algebra with norm

```
‖f‖_h = Σ_k exp(h|k|₁) sup_{|z|=1} |f_k(z)|,
f(x,z) = Σ_k f_k(z) exp(2πi k·x).
```

Translation is isometric and multiplication submultiplicative.
Choose fixed `h>0` below the available strip exponent. Put
`η=‖l a‖_h+‖l b₁‖_h+‖l c‖_h+‖l d‖_h=O(ε/M)`. On the closed unit
ball `F` has norm at most `η` and Lipschitz constant `2η`.

Set `d_k=exp(2πi k·ζ)`. On the circle define

```
(T m)_k(z) = W(z) F(m)_k(z) / (d_k−E(z)).                      (2)
```

Only `z=±1` on the circle could give a zero divisor by modulus,
and those would contradict the long endpoint divisors after taking
the `M`th power. There is a **uniform** bound, even as the divisors
approach zero arbitrarily closely there:

```
|W| = 2 |Im z|,     |d_k−E| ≥ |1−exp(−2s Im z)| ≥ s |Im z|,
|W/(d_k−E)| ≤ 2/s .
```

The real inequality uses `|y|≤2|1−exp(−y)|` for `|y|≤1`. At the
endpoints the quotient is zero. Hence `T` maps the ball into radius
`R=2η/s` and contracts by `q=4η/s=O(ε)`; take `2q<1`. The same
bounds work with `h=0`. Denote the unique fixed point by `m`.
Only the boundary values have been solved for so far.

## 3. The opening test

Form the negative Laurent coefficients, with positive orientation:

```
J(k,n) = (1/(2πi)) ∮_{|z|=1} z^n m_k(z) dz,       n=0,1,2,…
```

**If every moment vanishes**, each continuous `m_k` on the circle
extends holomorphically inside and continuously to the boundary.
For example take its Poisson integral: only nonnegative powers
remain and the boundary convergence is uniform. Maximum modulus
retains the Fourier algebra bound `R<1`. The residual of (1) then
vanishes on the disk by its zero boundary values. At real `z` this
is an invariant section strictly inside the projective disk. Sending
it to zero puts the real cocycle in rotations. Explicitly use the
disk matrix

```
(1−|m|²)^(−1/2) [ 1   −m ;  −conj(m)   1 ] .
```

This gives a uniformly bounded positive invariant form, analytic
in phase and real spin in the interior. At the endpoints the
section is zero. For a complex phase strip use reflected conjugate
Fourier coefficients and the small norm. If a constant rotation
is desired, take the small angle lift of the rotation-valued map
and remove its zero-mean part by Fourier division over `ζ`:
`dist(k·ζ,ℤ)≥dist(k·α,ℤ)/M`. Thus short products are bounded
even on a narrower phase strip for fixed `N`. The suspension and
momentum lift of [R20d-torus §4](R20d-torus.md#4-physical-time-and-all-four-vertical-directions)
give bounded vertical transport for real dates. The physical
condition numbers need not be uniform as `j→0`.

**Conversely we prove the length bound.** Use the disk sections
of [Avila–Krikorian §§2.2–2.6](https://arxiv.org/pdf/1310.0703)
(AK). In the upper half disk the forward map sends the closed
ratio disk strictly inside itself. In the lower half the inverse
does so. For the forward assertion on `|v|=1`, the derivative
in `y=Im z` of `log |A(x,z)·v|` is `−2s+O(ε/M)` by the analytic
estimate with slack. At `y=0` that logarithm is zero. Apply maximum
modulus in `v`; the inverse argument changes the sign. Thus there
are unique invariant disk sections `m⁺,m⁻` on the two halves,
holomorphic in `z` and continuous in `x`, by locally uniform
contraction in the disk metric. On each open semicircle they
agree with (2) by uniqueness, since `m` lies strictly in the disk.

We need the boundary agreement on **almost every stable parameter**,
even if no open stable neighbourhood exists. Here are the hypotheses
for using AK:

* Their disk convention (2.7) reverses orientation. Apply it after
  reflecting the second real coordinate, making the real family
  decreasing in their convention and giving the ratio used here.
  The base is fixed translation with invariant Haar measure.
* To use the circular version of Prop 2.12, use `θ` as parameter
  near our arc. Multiply the constant rotation family on a whole
  turn by the exponential of a smooth cutoff times the logarithm
  of the relative perturbation. Keep the cutoff one on the window
  with slack and supported in the slightly larger analytic chart.
  Its derivative is `O(1/s)`; the correction and its first angle
  derivative are `O(ε/M)` and `O(ε)` respectively. This is a smooth
  monotone loop. For the complex extension keep the analytic log
  on that chart and extend the cutoff by its Taylor polynomial
  in the imaginary direction through degree three. It is constant
  where the cutoff is constant and has `∂̄=O(|Im θ|³)`. Exponentiating
  preserves determinant one and real symmetry. On a sufficiently
  narrow strip the strict disk property follows from monotonicity
  and the Cauchy–Riemann equations on the real axis. This supplies
  AK's `Δδ` and (2.112), agreeing locally with our actual sections.
* The rotation number has finite derivative almost everywhere
  by monotonicity. At such parameters with `L=0`, Prop 2.12
  gives `limsup_{y↓0} L(θ+iy)/y < ∞`. Lemma 2.6(2), (2.47)
  gives zero lower limit for the squared `L²(dx)` difference of
  the two sections at opposite heights. Bounded holomorphic
  functions have nontangential limits almost everywhere; apply
  Fatou's boundary theorem and Fubini, then dominated convergence
  in `x`. The two boundary traces agree almost everywhere there.
  The affine change from `θ` to `z` preserves these null sets.

By [R20d-resonance §§2–3](R20d-resonance.md) the long products
outside uniform hyperbolicity grow at most linearly, so `L=0`
there for the short map as well. The argument only needs this
zero-exponent conclusion. Apply Cauchy's theorem on each half
disk and take the boundary limits, for instance by cutting at
heights `±δ` and letting `δ↓0`. Boundedness justifies the limits,
including removal of the two small end arcs. With the Fourier
coefficient taken in the real phase variables,

```
J(k,n) = (1/(2πi)) ∫_{−1}^1 r^n (m⁻_k(r) − m⁺_k(r)) dr .
```

The jump has modulus at most two and is zero almost everywhere
outside `G`. Hence `π|J(k,n)|≤length_z(G)`. Together with the
disk filling argument this proves the claimed equivalence. Uniform
hyperbolicity is open and the endpoints are rotations. To convert
the lower bound to physical spin length multiply by `ρ inf u'`.

## 4. Which coefficients are being tested?

For each `k`, a zero of the divisor in (2) inside the disk must
be simple and at a real `r_k∈(−1,1)` with

```
θ(r_k)/π = k·ζ mod 1.
```

There is at most one by the short sweep. These are precisely the
short arithmetic labels between the two corrected endpoint angles.
Indeed the endpoint rotations are exact and the lift is continuous
with no whole turns. Multiplying by `M` gives the congruence in
R20d-gap (1). The **model location** `r_k` is not asserted to be
the actual spin with that rotation number.

From `m₀=0`, the first iterate has moment zero if there is no
such pole, and otherwise

```
J₁(k,n) = − r_k^n W(r_k) (l b₁)_k(r_k) / (2 i s d_k).
```

This follows by the residue formula. The correction to this first
answer is at most `exp(−h|k|₁) q R` by (2) and `‖m‖_h≤R`.
Higher iterates mix labels. A detected moment proves opening
*somewhere in the window*, not necessarily at its own Fourier label.

There is also an exact form with one nonlinear obstruction per
surviving label. In the algebra continuous on the **closed disk**
and holomorphic inside, modify (2) by replacing `F(m)_k(z)` by
`F(m)_k(z)−F(m)_k(r_k)` whenever the pole exists. This removes
the pole. The boundary bound and maximum modulus cost at most
twice the previous norm and Lipschitz bounds. Since `2q<1`, there
is a unique fixed point `v` in the ball. All `F(v)_k(r_k)` vanish
if and only if all `J(k,n)` vanish: in one direction `v` solves
(1) and agrees on the circle with `m`; in the other the filled
`m` solves (1), so its numerator must vanish at each pole since
`W(r_k)≠0`, and uniqueness gives `v=m`. This test includes all
orders in the perturbation. No independence of labels is assumed.

## 5. Finite detection and its limits

For the boundary iteration keep only Fourier indices `|k|₁≤K`
after each step. Write `x₀=0`, `x_{j+1}=Π_K T x_j`. All stay
in the unit ball in the stronger norm. In norm `h=0` one discarded
tail costs at most `R exp(−hK)` using the stronger bound with the
original positive `h`. Thus

```
‖x_j−m‖₀ ≤ R (q^j + exp(−hK)/(1−q)).
```

Each moment has operator norm at most one. A measured modulus
above this error plus any data and readout errors proves a positive
length. Conversely if there is a gap then some moment is nonzero,
and sufficiently large finite `j,K` separate it. For fixed `j,K`
the exact expression uses finitely many input modes (at most `3K`
in index length per step), analytic in `z`. The integrand is
meromorphic with finitely many possible poles of finite order
at the indicated real resonances. It can be evaluated by finite
residues given the corresponding jets; near collisions of poles
may make this expensive. This is not a uniform complexity bound.

For an approximate boundary section `x` in the ball one can instead
bound its full residual `‖x−Tx‖₀≤δ`. If the moment readout `a`
on `x` has error at most `e`, then

```
length_z(G) ≥ π (|a| − e − δ/(1−q)).
```

[Lean](../ThreeBody/TidalWindow.lean) and the [independent contract](../scripts/contracts/TidalTilt.lean)
check the projective equation, uniform boundary division, its
maximum-modulus extension for analytic quotients, finite detection
for a Lipschitz observable of a contraction and the last error
implication given the jump bound. The Newtonian construction,
operator on Fourier series, use of AK, jump integral and application
to physical motion are paper arguments. No orbit has been sampled.

**Remaining question.** Can the true third-return off-diagonal
response and its nonlinear corrections be enclosed tightly enough
to separate one moment, or does a Newtonian identity annihilate
all the projected obstructions? The finite fast eigenvalue data
alone supply neither conclusion.

**Follow-up.** [R20d-mirror](R20d-mirror.md) uses the reversing
phases to turn the jump into a signed indicator, giving an exact
sum for the unstable length and a two-sided error estimate.
