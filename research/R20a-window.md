# R20a-window · Arbitrary precision through the isosceles phase shift

[Version 1](https://github.com/stefan-ernst/three-body/blob/f2528028a2283b3642df86a72c52d60d098a7db3/research/R20a-window.md) · 18 December 2026 · TB-132 · [Comparison](../PRIOR_WORK.md#tb-132--arbitrary-precision-on-the-inverse-square-kick-window) ·
[Lean](../ThreeBody/KickWindow.lean) · [Contract](../scripts/contracts/KickWindow.lean)

**Question.** At the dates of [TB-131](R20a-kick.md), can the original equations
give precision *below* the error of any fixed clock correction, with
no list of revolutions, fitted frequencies or supplied normal form?

**Yes (paper theorem).** Start with [TB-122](R20a-circle.md), `G=1`,
and give the middle body relative vertical speed `ε`, compensating
the center. In body order `0,1,2`, with `k` the third unit vector,

```
m = (20/7, 2/7, 20/7),          X = (−e₁, 0, e₁),
V = (e₂−εk/21, 20εk/21, −e₂−εk/21).
```

For rational `ε,T`, `0<e=|ε|≤1/4`, `|T|e²≤14`, and **every**
integer `p≥0`, a single algorithm produces a rational answer with
joint Euclidean error at most `2⁻ᵖ` in all 18 Cartesian positions
and velocities, and an [EndpointLeaf](../ThreeBody/EndpointLeaf.lean)
certificate. Production and verification cost polynomial bit work in

```
N = 1 + bits(ε) + bits(T) + p.
```

Six polynomial residuals per level suffice besides the exact domain.
Their coefficients and degrees change. This is not one fixed linear
space of six observables for all times. For small kicks one matrix
of dimension `O(N⁴)` gives the six rows at **every** level by
rounded squaring. The approximation order grows with `p`, not
with the number of turns. These answers give a Cauchy name for
the exact signed endpoint.

The mechanism has two parts. Opposite oscillations control a complex
neighborhood of **all** admitted starts through the secular time.
That neighborhood makes the original flow's Taylor series useful.
Only the proof changes to normal coordinates. The rational algorithm
raises a matrix built from the unmodified reduced equations.

## 1. The entire real domain

Write `J(x,y)=(y,−x)` in the horizontal plane. Use a unit horizontal
vector `n`, radius `r>0`, relative vertical coordinate `z`, speeds
`u,w` and leg `d=√(r²+z²)`. The decoder is

```
X₂ = r n − zk/21,          X₀ = −r n − zk/21,        X₁ = 20zk/21,
V₂ = u n + Jn/r − wk/21,  V₀ = −u n − Jn/r − wk/21, V₁ = 20wk/21.
```

The base attraction of the other outer mass contributes `−5/(7r²)`;
the middle contributes `−2r/(7d³)`. Subtracting the common vertical
acceleration of the base from that of the middle gives `−6z/d³`.
Thus substitution in the three vector equations gives

```
r' = u,    u' = 1/r³ − 5/(7r²) − 2r/(7d³),    n' = Jn/r²,
z' = w,    w' = −6z/d³,                        d' = (ru+zw)/d.
```

Compare [Santos (3)–(6)](https://arxiv.org/pdf/2501.03517).
The initial values are `(r,u,z,w,n)=(1,0,0,ε,e₁)`. At arbitrarily
small nonzero times `z≠0`, so `d/(2r)` changes. The distances to the
middle body affect both the radial and vertical equations.

Put `a=1/r, b=1/d`. Total energy divided by `20/7`, plus one, is

```
E = u² + w²/21 + (1−a)² + (4/7)(a−b) = e²/21.
```

We use this exact shell and **every** orientation, not a radial
estimate specific to the initial kick. Since `a≥b`, `|1−a|≤e` and
`a−b≤e²/12`. Thus `r≤2, d≤4`, `r≥4/5`, and
`z²=(a−b)rd(r+d)≤4e²`. In particular

```
Y = (r−1,u,z,w)/(2e),        ‖Y‖∞ ≤ 1.
```

See `conserved`, `shell`. These bounds and compact continuation
give global real existence in both directions. The decoder gives
ordinary Newtonian motion and ordinary uniqueness identifies it.
The normalized state `(Y,n)` has a fixed Lipschitz decoder into
the positive reciprocal lift: entries are rational functions with
uniform margins on the shell, or use `d=‖(r,z)‖` there. The inverse
on the shell costs `O(1/e)` and is **polynomial** on lifted inputs.
Indeed with `Uᵢⱼ` the positive reciprocal distances and `X,V` the
horizontal parts of body 2, use

```
a=2U₀₂,   r=a(X·X),   n=aX,   u=n·V.
```

Subtract the vertical components of bodies 1 and 2 for `z,w`.
All real Lipschitz statements below use the sup norm.

## 2. A complex disk lasting through the phase shift

**Claim.** For some fixed `e₀>0`, all `0<e≤e₀`, all signed
`|t|e²≤14`, the map `(Y,n)↦(Y(t),n(t))` is holomorphic with a
common constant bound on a neighborhood of the complex polydisk
`‖Y‖∞,‖n‖∞≤2`. Here `n` is free, evolving by the linear equation;
the reduced field for `Y` is independent of it. The complex starts
need not satisfy any energy equation.

Work first with unscaled deviations `v=(r−1,u,z,w)`. At zero the
field has two linear oscillators, frequencies `ω=(1,√6)`. The
positive branches defining the coefficients extend analytically
near zero (use the bilinear square `r²+z²`). In the complex variables
`v_j^±=position_j ∓ i speed_j/ω_j` the eigenvalues are `±iω_j`.
Velocity reversal interchanges the signs by a **linear** involution
`S`; the field satisfies `F(Sv)=−SF(v)`.

Here is the finite normalization needed, to specify exactly which
part of [the quartic calculation in §5](https://arxiv.org/pdf/2503.03226)
matters. At orders `h=2,3` in turn make the substitution
`v=ξ+H_h(ξ)` in the current diagonal coordinates. For a degree `h`
monomial `ξ^α` in component `j,σ`, divide its current coefficient by

```
i ((α⁺−α⁻)·ω − σ ω_j)
```

if nonzero, and set that coefficient of `H_h` to zero otherwise.
Indeed the new degree term is the old one minus `DH_h Λξ−ΛH_h`,
where `Λ` is the diagonal linear field. Swapping all signs negates
both numerator and divisor, so the substitution commutes with `S`.
It respects the real slice as well, by conjugation. Both changes
are locally analytically invertible. Independence of `1,√6` forces
`α⁺−α⁻=σ e_j` in a resonance. None occur in degree two; in degree
three the surviving terms are `ξ_j^σ ξ_l^+ ξ_l^-`. Reversibility
forces their coefficients in opposite components to be negatives.
This argument uses only finitely many nonzero divisors.

Remove the linear exponentials, divide by `e`, and use the increasing
slow time `s=e²|t|` on either ray. In other words
`ξ_j^+=e exp(iω_j t)x_j(s)`, `ξ_j^-=e exp(−iω_j t)y_j(s)`. Then

```
dx_j/ds =  A_j(P) x_j + b_j,   dy_j/ds = −A_j(P) y_j + c_j,
P_l = x_l y_l,                 |b_j|, |c_j| ≤ C e B⁴
```

while `|x_j|,|y_j|≤B` and `eB` is sufficiently small. The `A_j`
are fixed linear forms, including the ray sign. The remainder is
order four divided by `e³`; the exponentials have modulus one for
real time, **even for complex starts**.

Choose `A≥1` bounding the initial scaled modes for `‖Y‖∞≤3` by
local inversion, then `L≥1` bounding the forms for `|P_l|≤A²+1`.
Choose `B>2(A+14) exp(14L)`. Finally shrink `e₀` so chart margins
hold and `δ=C e B⁴≤1`, `14·2Bδ≤1`. Up to a first exit,

```
P'_j = b_j y_j + x_j c_j,   |P_j| ≤ A² + 14·2Bδ.
```

Grönwall now bounds each mode by `(A+14δ) exp(14L)<B`, ruling out
exit. This is the use of [Lean `modes`](../ThreeBody/KickWindow.lean).
A real energy bound cannot replace the product calculation: the
two complex amplitudes are independent. We get `v(t)=O(e)` and
ordinary analytic ODE dependence on the whole start polydisk by
continuation in the fixed regular chart.

For the angle write `θ'=a², θ(0)=0`. Since
`u'=−(r−1)+O(‖v‖²)`, `θ'−1−2u'=O(‖v‖²)`. Hence
`θ(t)−t=2(u(t)−u(0))+O(e²|t|)=O(1)` in the complex domain.
The matrix `cos θ + J sin θ` (identity coefficient understood)
is uniformly bounded because the large argument `t` is real.
This proves the claim, including the orientation sector. Cauchy on
the larger box gives a fixed Lipschitz bound `L₀` on real unit-box
starts by integration on segments; these segments may leave the shell.

### Which physical angle has changed?

For the specific launch, the two radial normal modes start at
`O(e²)` **before scaling**, since their linear parts vanish. The
same Grönwall estimate with initial scaled size `O(e)` and forcing
`O(e)` keeps them `O(e²)` unscaled. Transforming back preserves
`r−1,u=O(e²)`. With `h=a−b`, [Lean `clock`](../ThreeBody/KickWindow.lean)
gives the exact identity

```
θ' − (1−e²/14) − 2u' − (zw)'/14 =
 (a−1)²(1/2−2a) + 3u²/2
 + [−12(a−1)h+(12−9r)h²+(3r²−4r)h³]/7 .
```

All terms on the right are `O(e⁴)`. Both boundary increments are
`O(e²)`, so the clockwise angle is `(1−e²/14)T+O(e²)`.
At `T=±14/e²` the shift is `∓1+O(e²)` radians. This last asymptotic
is a check on the mechanism. It is **not** used to obtain `p` bits.
In particular, the method must resolve the vertical phase too.

## 3. Compute the original jets, not a truncated normal form

Let `q≥2`. Form the column `W` of all monomials

```
Y^α,   n₁ Y^α,   n₂ Y^α,       |α|<q.
```

Its length is `D=3 binom(q+3,4)`. Apply the original normalized
vector field as a derivation to every row and drop terms of `Y`-degree
`≥q`. Call the resulting rational matrix `G_q`, so that
`W'=G_q W + overflow`. The orientation equation is linear in `n`
with coefficients depending on `Y`; it never feeds back into `Y`. Thus
the terms with exactly one orientation factor stay in that sector.
The `Y` field vanishes at zero. Consequently differentiation cannot
lower the filtration by `Y`-degree. No division by a frequency
difference is needed to form `G_q`.

**Exact meaning of the exponential.** For each signed `t` in the
window, `exp(tG_q) W(Y,n)` is precisely the Taylor polynomial in
`Y` through degree `q−1` of `W(Y(t),n(t))`. To see this, start at
`(λY,n)` and run time `st`, `0≤s≤1`. The `Y` part stays zero for
`λ=0`, hence is `O(|λ|)` uniformly in `s` on the unit disk for
unit starts by §2. The discarded part, including the time factor,
has norm `≤C(q,t,e)|λ|^q` there, by analytic vanishing and
compactness. Multiplying the column by `exp((1−s)tG_q)` and
integrating shows that the difference at `s=1` from the proposed
polynomial is `O(|λ|^q)`. Cauchy on arbitrarily small circles
identifies all lower coefficients. See `section_jet`: **no usable
size bound on that big-O constant is required**. By linearity in
orientation and homogeneous comparison for every input direction
this identifies the matrix rows, not just one initial vector.

Two distinct bounds now follow from §2, enlarging a constant `M≥2`:

1. For each of the six coordinate rows the discarded series at
   `λ=1` has norm `≤2M/2^q` by the circle `|λ|=2`
   ([`fit`](../ThreeBody/KickWindow.lean)). Use the bound for the
   coordinates, not the bound for all monomials.
2. For **every** row, the corresponding monomial at time `t` is
   bounded by `M^q` on the polydisk of radius two. Multivariate
   Cauchy thus gives `‖exp(tG_q)‖∞≤D M^q=:K` in maximum absolute
   row sum. This covers every intermediate squaring, including
   negative dates. The logarithm of this bound is `O(q)`.

Applying a generic bound `exp(|t| ‖G_q‖)` instead would destroy
the bit estimate. Applying a real energy estimate to the discarded
terms would not justify the first bound.

## 4. Six residuals and a physical certificate

Use the lifted state, including all three positive reciprocal distances,
in [EndpointLeaf.Pass](../ThreeBody/EndpointLeaf.lean). Here is its
exact law. In physical units impose

* invariance under the swap `0↔2` combined with rotation by `π`
  about the third axis, including permutation of the reciprocal rows;
* zero mass-weighted position and velocity, axial angular momentum
  `−40/7`, and total energy `(20/7)(e²/21−1)` with potential
  `−Σ_{i<j}m_i m_j Uᵢⱼ`.

These equalities have rational polynomial residuals `g`. On valid
states, the symmetry and center equations first give the displayed
configuration and its horizontal velocity pair `±V`. The angular
momentum gives `X×V=−1` in the plane, hence `V=u n+Jn/r`.
The energy is exactly §1. Conversely the entire shell decodes to
these equalities. This accounts for **every** valid start or join,
including collinear configurations.

The preservation test is on the whole lifted box, not just on
physical states. The symmetry residuals form an invariant linear
ideal by equivariance (the polynomial field maps the fixed subspace
into itself; extend independent linear constraints to coordinates).
The center derivative is the momentum, whose derivative vanishes.
Torque vanishes by pair cancellation, and total energy differentiates
to zero even off graph since
`Uᵢⱼ' = −Uᵢⱼ³ (X_i−X_j)·(V_i−V_j)`. Thus `Dg f=Cg` polynomially.
Use `Σg_i²` as the single law and twice a box coefficient sum of
the absolute entries of `C` as bound, including the signed step
factor. As in [R20a-circle §3](R20a-circle.md#3-expansion-into-the-polynomial-verifier-paper)
this costs polynomial bits. Fix `R=8` for the lift: the §1 bounds
give room `‖x‖∞+1≤R`. Choose `l=O(1+bits(T))` with
`τ=T/2^l` sufficiently small for `Cell.Safe` at this fixed box
(and at twice the box for the bounded-date alternative below).
The zero date can use the same procedure.

Write `X̂` for the six normalized coordinates extracted from a valid
shell state `X`. Denote the exact map on this shell for `2^jτ` by
`F_j`, in normalized coordinates. Take `L≥1` an integer upper
bound for their Lipschitz constants. Choose

```
s_l = 2^(−p−c),    s_j = s_l / [40(L+1)]^(l−j).
```

Here `c` is a sufficiently large fixed integer for the decoder.
Construct rational polynomial predictions `P_j(X)` of all six
components within `s₀/4` of `F_j(X̂)`. For small `e` the rows in
§3 after rounding (§5) and extraction do this. At every level use
the same domain of valid states with zero law. For links require the
law on both ends and the six component tests

```
‖P_j(X) − Ŷ‖∞ ≤ s_j.
```

In this formula `Y` denotes the other lifted state. Each residual
is one polynomial on a pair; use both signs for rational inequalities.
Even allowing `37s_j` for **each** of two links, their joined
residual at `j+1` is `≤40(L+1)s_j`: the first error at the
intermediate state costs at most `38s_j`, transported by the exact
map with gain `L`, the second at most `38s_j`, and the larger-row
fit at most `s_j`. See `join`. The factor 37 is `6·6+1` as in the
[general hull test](../ThreeBody/EndpointHull.lean) with the
feature count set to six; the direct certificate uses only the
displayed inequalities. Neither a common six-row dictionary across
levels nor discovery by the masked learner is asserted.

For the base test the true lifted endpoint and **any** allowed
valid law-zero point within the Taylor tolerance of the short
Cartesian jet differ by at most `2R·2^−order` per slot. Their
extractions differ by at most `C/e` times this. Choose the order
so this costs `≤s₀/2`. Domain nesting and the middle test are
automatic. At the top evaluate `P_l` at launch and decode. For
this final approximate argument all decoder denominators remain
bounded away from zero by taking `c` large, and the decoder has
fixed gain there. Round the 18 rational slots to within
`2^(−p−6)` each. The distance to any admitted last state in the
six coordinates is at most `s_l` before decoding; even `37s_l`
works with extra fixed slack. Thus each physical error is at most
`2⁻ᵖ/10`, giving the joint bound. The rational launch has rational
initial reciprocals `1,1,1/2`.

This is a construction of the hypotheses of `EndpointLeaf.sound`,
not a checker given the long flow. The latter theorem proves signed
ordinary existence, uniqueness and joint accuracy from the tests.

## 5. Bit work including unsuccessful trials

For small kicks choose `q=O(N)` so `2M/2^q≤s₀/8`.
The normalized field uses `r=1+2eY₁`, `z=2eY₃` and powers of `r`
and `r²+z²` with fixed integer or half-integer exponents. For
`(1+P)^α` sum `binom(α,i) P^i` through `i=q`, truncating total
degree, since `P(0)=0`. The constant terms cancel in the accelerations
before division by `2e`. The common denominator uses at most `O(q)`
powers of the input numerator and denominator, fixed integer factors
to `O(q)` powers and `q!`. The log coefficient mass is polynomial
by the binomial formula and multiplication of masses. This builds
`G_q` and its row norm bound with polynomial bits and work.

Choose `m≥l` with `‖TG_q/2^m‖∞≤1/2`, so `m` is polynomial in `N`.
Take a dyadic local allowance `δ` with

```
(2K+2)^m δ ≤ s₀/8.
```

The required fractional bits are `O(m(q+1)+log(1/s₀)+1)` for
fixed `M`. Compute the exponential at this small argument with
the ordinary rational series through degree `O(1+log(1/δ))`
so its row-norm tail is `≤δ/2` by a geometric sum. A common
denominator raised to the series degree times its factorial
suffices. Round entries to a dyadic grid with mesh `≤δ/(2D)`;
square and round `m` times, saving the last `l+1` matrices.
By `squares`, for every prefix of length `i` the error in row
norm is at most `(2K+2)^i δ`: subtract the two products in the
correct order and use the exact cap and error `≤1`. Evaluating
on `W` costs no extra amplification in that norm, as every launch
monomial on the real shell is bounded by one. This proves the
promised `s₀/4`. Intermediate entries have polynomially many
integer and fractional bits; products before rounding cost twice
the word length plus `O(log D)` guard bits for sums. This is
ordinary dense rational or integer arithmetic.

Polynomial substitution of the fixed-degree extraction costs
polynomial work: degrees are `O(q)` in a fixed number of variables,
with the extraction denominators raised to at most `q+1` and log
mass bounded by the same product estimate. The order in §4 is
`O(log(1/s₀)+bits(e)+1)`. Short Cartesian Lie sums have polynomial
degree and log mass by [R20a §1](R20a.md#1-the-local-test). All tests
involve at most three lifted states at once, so after clearing
denominators [Basu Thm 2.27](https://arxiv.org/pdf/1409.1534)
gives polynomial bit work in this fixed dimension.

**Uniformity without a supplied threshold.** For `e≥e₀` the date
is bounded by a fixed (possibly very large) constant, so `l` is
bounded if chosen minimally with the fixed safety margin. A second
construction starts with a short lifted Lie polynomial and
symbolically self-composes it `l` times, applying the extraction
to the saved outputs. On a fixed neighborhood of the shell the
short polynomial approximates the lifted time map with geometric
accuracy uniformly by cell safety at `2R`. The exact short map
has fixed gain there. Up to `2^l` applications, errors obey
`d_{k+1}≤C d_k+2R·2^−order`, so an order `O(p+1)` with a fixed
additive margin keeps every argument in the neighborhood and
gives the required fits. The exact normalized gains are bounded
by a constant by the same finite composition and `e≥e₀`. For
the neighborhood assertion one can also apply the cell expansion
directly to the polynomial lifted ODE off graph. Degree, log mass
and common denominator length after a **bounded** number of
polynomial compositions remain polynomial. This alternative is
not used to justify any growing elapsed-time estimate.

Run both constructions under doubling work caps, enumerating a
fixed number of integer budgets up to the cap (including `log₂ L`
rounded up, `c`, order, `q`, depth of matrix scaling and working
precision). Use dyadic `L`. Stop only on the finite tests. The
universal constants and the threshold are not inputs or stopping
tests. One polynomial cap suffices, including verification, on
one branch or the other; the number of tuples through that cap
is polynomial. No branch needs a sequence of orbit samples.

## 6. What transfers?

Unlike [the three clocks](R20a-kick.md#6-what-transfers), these
maps allow different divisions of the energy between oscillators
even at a join. For example `r=d=1, z=0` permits the full ellipse
`21u²+w²=e²`, including radial speeds of order `e`. The Taylor
rows transport the two oscillators together rather than freezing
the kick action. The price is a growing degree and a polynomial
bit bound instead of the cubic cost of the leading clocks.

This is a growing-date, varying-launch result. It does not yield
unbounded dates at a fixed nonzero kick. The constant `14` can be
replaced by any **fixed** constant by changing `B` and the small
threshold. Neither the nonlinear frequency nor its power series
is assumed computable from a torus. The linear frequencies and the
order-three normalization witness the disk, not the requested state.

For TB-1 the reusable condition is a fixed-dimensional analytic
reduction with a stationary origin and linear passive reconstruction,
cheap rational field jets, and complex start width larger than the
real normalized domain through the requested times. The finite jet
argument then prices the powers without estimating individual
small divisors. Here the complex width follows from the nonresonant
reversible pairs. Exciting the unstable directions off this exact
symmetry leaf invalidates that argument. Can comparable disks be
found for fixed recurrent launches using a moving reference that
is itself available from the launch?

**Proof boundary.** Lean checks the reduced conservation identities,
real shell, clock defect, opposite-mode estimate, exponential jet
identification from the overflow order, Cauchy tail with rounding,
matrix stability and join inequality. The reduction, analytic
normalization, continuation on the complex disk, instantiation of
the jet and physical certificate, and the uniform bit algorithm
are paper proofs. There is no executable jet evaluator claimed here.
