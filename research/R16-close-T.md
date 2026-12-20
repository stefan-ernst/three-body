# R16-close-T · Torsion and a transverse family at zero energy

TB-198 · 21 December 2026 · [Audit](premise-audit.md#two-different-torsion-tests) ·
[Comparison](../PRIOR_WORK.md#tb-198--from-collision-torsion-to-a-zero-energy-family) ·
[Algebra contract](../scripts/contracts/BinaryClearance.lean)

**Paper repair.** For fixed positive masses with unequal inner masses,
in the hierarchical regime there is a positive-measure family of
reduced regularized Diophantine four-tori at zero regularized energy
meeting inner collision transversely. Here measure is on the reduced
energy surface. Vary spin and physical energy for ambient volume.
The argument below uses analytic KAM. Lean checks the cancellation
and determinant algebra, not this existence proof. In particular,
[R16-close](R16-close.md) remains a conditional promise reduction.

The issue with [Zhao, Appendix B](https://arxiv.org/pdf/1308.2484)
is not just a coefficient. Node angles disappear at zero inner
momentum. Also the change in outer momentum from the octupole can
be comparable to the width of the crossing strip. We use the same
regularization and multipoles but replace the secular averaging and
the fixed-energy selection. All angles below have period `2π`.

## 1. A regular section and its action

Write `P,L` for Zhao's `P₀,L₂`, `C` for total angular momentum
magnitude, `G` for the outer magnitude, `J` for **inner** angular
momentum. Set `f₁=f−κ/L²` as in Zhao §3, `κ>0`, `s=√(2f₁/μ₁)`,
`a=P/√(2μ₁f₁)`. The regularized Kepler Hamiltonian is `sP−m₀m₁`.
Put `j=J/P`, `e=√(1−|j|²)`, let `n` be the unit periapse direction
and `u` the eccentric anomaly. Near a rectilinear ellipse, `e` is
bounded away from zero. With `J·n=0`, use

```
Q = a [(cos u−e)n + sin u (j×n)],
r = a (1−e cos u),
p = (P/r) [−sin u n + cos u (j×n)].
```

These are coordinates **in the regularization**, not a definition
of `p` at collision. At `u=π` the physical chart is regular and the
formula gives an analytic section (recover `n` from `−Q`, `J` from
`Q×p`, `P` from the energy). Transport by the regular oscillator
through anomaly `u−π` in the KS quotient. Its period in anomaly is
`2π` since the oscillator half-turn is a fibre sign. This extends
analytically through `u=0`, including `J=0`; different ellipses or
phases cannot coincide by flowing back to their unique apoapse.
The return is simple also at `J=0` since the oscillator at a zero
has nonzero velocity. Equivalently, nondegeneracy follows from the
extended two-form below. Compact angle domains give common complex
neighborhoods locally in the remaining parameters.

Off collision, direct differentiation gives, modulo an exact form,

```
p·dQ = P du + J·(n×dn) + P e sin u dlog(a/P).
```

The omitted differential is `d(P e sin u)`. Thus the outer mean
anomaly `l` becomes `l'=l+(f₁'/2f₁)P e sin u`: modulo an exact
form the last term combines with `L dl` to give `L dl'`. This shear
does not change a double average in `u,l'`. Use an oriented outer
frame with normal `k`; its remaining angular one-form is `G` times
rotation about `k` (the Delaunay angular terms in frame coordinates).
The identity for the two-form extends by analyticity on the KS
quotient, without extending the physical momentum itself.

Fix the total vector `C k₀`, `k₀=(0,0,1)`, and remove axial rotation
by taking `n=(cos z,0,sin z)` near the equator. Set `b=n×n_z` and

```
J = y b + w n_z,        k = (C k₀−J)/G,
2w cos z = (C−G)(1+G/C) + (y²+w²)/C.
```

Take the small root by the implicit function theorem. Use as outer
angle `g` the periapse measured from the minimal rotation taking
`k₀` to `k` applied to the first coordinate vector. The reduced
primitive is `P du + L dl' + G dg + y dz + G A(k)`, where `A` is
the angular component of that rotation's frame differential. Its
coefficients vanish at `k₀` (the infinitesimal rotation there is
horizontal). Since `k−k₀=O(1/C)` with all derivatives on a fixed
small box in `z,y,G−C`, `G A=O(1/C)` analytically. The reduced
pair form at fixed `G` is thus `dy∧dz+O(1/C)`. This proves regularity
uniformly as `1/C→0`. Collision in this section is exactly

```
u = 0 mod 2π,             y = 0,             G−C = 0.             (1)
```

In particular the vanishing of `J` imposes two independent conditions.

In Appendix B put `α=C/P`, `β=G/P`, `δ=|j|`. The apparently singular
expression there is exactly

```
W = −2|j|² + (j·k)² − 5(1−|j|²)(n·k)².
```

Indeed `n·k` is the sine of the inclination times the sine of the
periapse argument, up to sign. The center is `y=z=0` for each nearby
`G`: `n·k=C sin z/G` and `|J|²` is even in both variables. At
`C=G`, `1/C=0` the quadratic part is `−2y²/P²−5z²`. Thus the
center is uniformly elliptic. For each small surrounding oval take
`I` to be its positive enclosed symplectic area divided by `2π`.
This is jointly analytic in energy loss and parameters up to the
center: in analytic Morse coordinates integrate the analytic area
density over a disk; odd terms vanish and the linear coefficient in
energy loss is strictly positive. Invert by the implicit function
theorem. For `C>G`, the punctured disk uses the ordinary node
coordinates, hence `I/P=⟨δ−(α−β)⟩` exactly. The subtracted boundary
is essential. There is no factor of two: one full turn in node
coordinates encircles the center once; at equality just one of the
two disks in Zhao §5.3 maps bijectively to this disk.

These are joint actions, not just parameters labeling curves. On a
small **positive** action annulus use the normalized travel time from
a transverse radius as angle. Area differentiation gives period
divided by `2π`, hence the pair is canonical on each slice. Subtract
`I dθ` from the pair primitive there: the difference is closed with
zero period, so subtract its periodic primitive's full differential.
The remaining parameter differentials are absorbed by shifts of the
conjugate angles, leaving `P,L,G` fixed. Choose the primitive by
integration from the radius, with zero constant. The shifts tend to
zero at the center: the centered oval and parameter derivatives are
`O(√I)`, and `A` vanishes at `k=k₀`. Below we use this construction
after solving for energy, so the pair Hamiltonian uses `P=P₀(L)`;
there is no need to keep an inner-angle shift at that stage.

## 2. The mixed term survives

The [regular-side calculation](premise-audit.md#two-different-torsion-tests)
now passes to the joint analytic area action. At fixed `α`, in
actions `I/P,β`, write the normalized Hamiltonian `(5/3+W)/β³`
as `Φ+a₁ I/P+q(I/P)²/β³+…`. At `β=α`:

```
q = 7/2+25/(16β²),   Φ″ = (20−2β²)/β⁵,   (a₁′)² = 1125/(2β⁸).
```

For example `AC` in the audit's coefficient notation is
`(4+2d/β)[10+10d/β−6d²−8d³/β]`, `d=α−β`.
Its derivative at fixed `α` is `−60/β` at zero. Differentiating
`−√(AC)/β³` gives the stated square. `removePole` in
[BinaryClearance](../ThreeBody/BinaryClearance.lean) cancels the
apparent pole in `q` after multiplying numerator and denominator
by `d²`.

**Independent check.** On the signed cylinder at equality, the
quadratic part is `−2δ²−5ω²`; no cubic occurs. The fourth-order
part is

```
δ⁴/(4β²) + 5ω⁴/3 + 5(1+1/(4β²))δ²ω².
```

At unit harmonic action take amplitudes `√2(5/2)^(1/4)` and
`√2(2/5)^(1/4)` in quadrature. The three monomial averages are
`15/4,3/5,1/2`. Since the cubic vanishes, the quartic average is
the quadratic action coefficient (remove the zero-mean part by a
periodic primitive along the oscillator). This gives the same `q`.
With `x=1/β`, the determinant multiplied by `β⁶` is

```
2q(20x²−2) − 1125x²/2 = −(56+1715x²−250x⁴)/4 < 0   (0≤x≤1).
```

In particular, after taking out the hierarchical factor, **both**
diagonal entries have nonzero limits and the mixed entry tends to
zero. These properties persist on a sufficiently small fixed positive
action annulus. This corrects the linear-truncation inference; it does
not yet select a torus intersecting (1).

## 3. The slow crossing region

Let `t>0` be small, `C=c/t`, `L=λ/t`, with `c,λ` in small compact
intervals, `0<c<λ`. Choose `√(1−c²/λ²)` small but strictly positive,
**fixed before** shrinking `t`. Keep `f` in a small positive interval.
Write `D=G−C`. All estimates are analytic on slightly smaller complex
boxes, with fixed angular strips. Constants can depend on these
intervals, masses and the positive annulus. Start with `D=O(1)`.

Solve the exact regularized zero-energy equation for `P` near
`P₀=m₀m₁/s`. Replace the Hamiltonian by `K=P−P_*`, where `P_*` is
that solution in the other variables including angles. The two vector
fields on zero energy differ by the positive factor `∂_P K_f=s+O(t⁶)`.
This is an exact suspension with inner angle speed one. The implicit
solution contributes the perturbation evaluated at `P₀` divided by
`s` to `K`, up to `O(t¹²)`. The remaining coordinates of §1 have
symplectic structure independent of `P`; straighten the pair first
if necessary by integrating its area density and shifting `g` as above.

The outer radius is of order `t⁻²` and bounded away from zero after
scaling. The Legendre expansion in Zhao Appendix A is analytic
uniformly here: use solid harmonics in `Q` times `r`, not a complex
unit vector `Q/r`. The term of degree `m≥2` is `O(t^(2m+2))`.
The Kepler part is `P−P₀(L)` with speeds `1, Θ(t³)` and outer
curvature `−P₀″(L)=−Θ(t⁴)`. Double averaging gives, after dropping
the Kepler part,

```
t⁶ F + t⁸ V + O(t⁹),        F = B(λ,f,t) (C/G)³ (5/3+W),
```

where `B` also depends on `c` and the masses, and has a finite
nonzero limit. This is Zhao §§4.3,5.3 with the factor `a/s` from
`r du=a dl₁` and the implicit equation. Here `P=P₀`. No `G` is
hidden in `B`: the outer quadrupole factor is
`a₂⁻³(1−e₂²)^(−3/2)=a₂⁻³(L/G)³`. For instance the inner mean
square tensor divided by `a²` is
`(|j|² Id−jjᵀ+5e²nnᵀ)/2` by eccentric-anomaly integration;
contracting with `Id−3kkᵀ` gives `3(5/3+W)/2`.

At `D=0,I=0`, `V` is a nonzero multiple of `cos g`. Indeed the
inner radial third moment along `−n` is strictly positive. In outer
true anomaly `v` the angular integral is proportional to the mean
of `(1+e₂ cos v)² P₃(cos(v+g))`. Since `P₃(cos x)` has first
harmonic `3 cos x/8` and third harmonic `5 cos(3x)/8`, this is
`3e₂ cos g/8`. The mass factor `σ₀²−σ₁²` is nonzero. The other
factors have finite nonzero limits as the chosen outer eccentricity
decreases to zero. More generally the entire averaged octupole is
`O(e₂)` for small `e₂`: odd harmonics integrate to zero against
the constant and quadratic parts of the angular weight. This estimate
is for the averaged coefficient; no uniform unaveraged Delaunay
chart at zero eccentricity is needed.

Here and below the averaging can be stopped at any **fixed** power,
say with remainder `O(t^1000)`. For clarity, at order `t^m`, `m≥6`,
remove the part of zero `u`-mean by a periodic primitive of size
`O(t^m)`. The outer derivative leaves `O(t^(m+3))`. Remove the
oscillatory part of the mean in `l'` by dividing its primitive by
`−P₀′`, costing `O(t^(m−3))`, independent of `u`. Brackets with
the perturbation then cost `O(t^(m+3))` or smaller. Use time-one
Hamiltonian maps and the integral Taylor remainder on nested boxes;
derivatives in `L` cost `O(t)`, others `O(1)`. Thus no correction
of order eight is lost. Repeat on the remaining fast dependence,
reserving a fixed fraction of the domains for the finite number of
steps. The maps preserve the affine dependence on `P` and displace
the remaining variables by `O(t³)` in `C¹`.

Put `F` in the area actions of §1 and call the resulting function
`F(I,D)`, suppressing parameters. At `t=0` it is even in `D`: the
pair form is `dy∧dz`, `w=−D/cos z`, and `W` depends only on `D²`.
So `F_D(I,0)=O(t)` also away from the center. Use `D=t v` and write

```
F(I,t v)=F(I,0)+t²[l(I)v+b(I)v²+O(t)].
```

At `I=0` the limiting values are `l=−5B/c`, `b=−B/P₀²` by the
center value `W=−D²/P₀²`. The limiting `F_II=7B/P₀²` there.
Use a small fixed `v` box so `l+2bv` stays away from zero.

Now eliminate the **oscillator** angle `θ`, not just `g`. At order
`t^m`, `m≥8`, divide its oscillatory primitive by `t⁶ F_I(I,0)`,
bounded below in magnitude by a constant times `t⁶`. The generator
is `O(t^(m−6))`. In `(v,g)` the bracket costs `1/t`, but the
remaining secular part is `O(t⁸)`, so all new errors are `O(t^(m+1))`
or smaller. The generator is independent of both fast angles. Iteration
as above leaves a secular integrable part

```
t⁶ F(I,0) + t⁸ U(I,v,g;t),
U = l v + b v² + V̄(I,g) + O(t),                              (2)
```

where the bar is oscillator averaging at `D=t=0` in the canonical
angle convention. All transformations in this step together are
`O(t)` in scaled `C¹`; in particular they change `G` by `O(t²)`,
not `O(t)`. Fast remainders stay of the stated size by composition.
At the center the mean is the cosine above because the angle shift
vanishes. On a sufficiently small positive annulus it remains close
in `C¹` to that cosine, relative to its amplitude.

Take small fixed outer eccentricity first so `V̄` is small compared
to the fixed monotonicity margins. Then take the annulus sufficiently
near the center, then `t` sufficiently small. For levels `U=h` near
the midpoint of the two extrema of `U(I,0,g;t)`, solve for the
periodic graph `v=v(g,h)`. It stays in the box, has two simple zeros,
and is separated from zero off their neighborhoods. These statements
hold on closed subintervals of positive length in `h` and `I`.
The mean `a₀=⟨v⟩` has derivative `⟨1/U_v⟩` in `h`, bounded away
from zero. Its second derivative `−⟨U_vv/U_v³⟩` is also bounded
away from zero since `U_vv` has one strict sign. Thus the inverse
`h=H(I,a₀)` has `H_a₀a₀` bounded away from zero. The rotor action
relative to `C` is `A=t a₀`. The periodic generating correction
`t∫(v−a₀) dg` gives this action, shifting the oscillator angle by
`O(t)` and the outer mean angle by `O(t²)`. The new rotor angle has
derivative `v_a₀` bounded above and below by positive constants.
All maps and inverses have uniform smaller analytic strips in the
scaled variables by compactness and strict monotonicity.

## 4. Fixed-energy selection

In actions `P,L,I,A` the integrable suspension is `K₀=P+H₀`, where

```
H₀ = −P₀(L) + t⁶ F(I,0) + t⁸ H(I,A/t).
```

Use the exact suspension `K` in these coordinates, still affine in
`P` with coefficient one. Bend it to `K+K²/2` in a box `|K₀|<1/4`.
The Hessian of the bent integrable part is a rank-one term
`∇K₀ ∇K₀ᵀ` plus `(1+K₀) diag(0,H₀″)`. Subtracting multiples of
the first row and column gives determinant `(1+K₀)³ det H₀″`.
The three diagonal orders of `H₀″` are `t⁴,t⁶,t⁶`, with nonzero
leading coefficients; the `LI,LA,IA` orders are at most
`O(t⁷),O(t⁸),O(t⁷)` respectively. Here `∂L=t∂λ` with `C` fixed.
Consequently the absolute determinant is comparable to `t¹⁶`.
This is the bordered test on the correct energy, without treating
the smallest frequency as order one.

Choose a closed action box of side proportional to `t` in all four
variables strictly inside the crossing margins. A complex action
radius `r₀` proportional to `t` and a fixed angular strip work.
For [Biasco–Chierchia, §§3–5](https://arxiv.org/pdf/1612.01903)
take dimension four and `τ=5`. Their `M` is comparable to one,
`μ` comparable to `t¹⁶`, `λ=ML=O(t⁻¹⁶)` by (10) (their `L` is
an inverse norm). The normalized perturbation is `O(t^998)`,
well below the right side of (16), bounded below by a constant
times `t^128`. The excluded volume in (18) is `O(t^(499−144))`
or smaller, versus box volume comparable to `t⁴`. By (27),(35),
(38), the action error on the smaller strip is `O(t^(500−16))`
and the angle displacement is `O(μ/λ)`; Cauchy gives the same
orders on real angles for first derivatives. Thus even after
division by `t` the action errors tend to zero in `C¹`. In the
identically integrable case use the frequency diffeomorphism directly.

Every surviving torus meets (1) transversely. In coordinates
`(u,y,(G−C)/t)` the limiting tests are inner angle zero, one of the
two crossings `y=0` of the elliptic oval at `D=0`, and a simple
zero of the rotor graph. The oval crosses because `W_z` is nonzero
at its two turning points on the fixed annulus. The limiting
Jacobian in inner, oscillator and rotor angles is triangular up to
the invertible angle changes above. Compactness gives persistence
of the crossings and excludes other zeros outside their neighborhoods.
The scaled `C¹` estimates are needed here: a positive-volume
conclusion somewhere in the original secular domain would not suffice.

On a dense-flow torus the bent energy, hence `K`, is constant.
Undo the angle changes and translate `P` by minus that constant
value of **`K`**. The vector field of `K` is independent of `P`;
the bend only multiplied it by a constant on the torus. Translation
therefore gives a Lagrangian torus on `K=0` with a Diophantine
direction and exactly the same crossing tests. This projection
preserves **positive surface measure**: the projection forgetting
`P` has positive seven-volume by Fubini on a bounded set of positive
eight-volume; the zero-energy graph restores the missing coordinate.
The regularized field differs by a positive analytic speed `a(θ)`.
For linear direction `ω`, solve `ω·∂u₀=b/a−1` with
`b=1/mean(1/a)` by Fourier division. The angle map `θ+ωu₀`
has positive Jacobian `b/a`, degree one, and gives constant speed
`bω`. No trajectory data enter the prediction algorithm.

Finally vary `C`, the direction of the total vector and `f` on
open parameter patches, restoring the axial circle. The count is
`7+1+2+1+1=12`. Away from `r=0` these are regular disintegrations:
the rotation section above is free, and solving `K_f=0` for `f`
has derivative `r>0` in `f`. The collision subset has zero surface
measure. For measurability one can use the countable compact witness
construction of [R16-close §3](R16-close.md): bound analytic strips,
inverse embedding margins, divisors and transverse minors, require
a marked zero and impose the minor margin wherever the collision
test is small. Compactness and normal convergence give measurable
unions without a choice of KAM map across parameters. Fubini yields
positive launch volume. The clearance, clock, oracle cost and
independent ordinary scan are separate obligations of R16-close;
this argument supplies neither exact grid incidence nor a verification
shortcut.
