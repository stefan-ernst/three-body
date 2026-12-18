# R20a-kick · Three clocks for a changing triangle

Version 1 · TB-131 · 18 December 2026 · [Register](../RESEARCH.md) ·
[Comparison](../PRIOR_WORK.md#tb-131--shape-change-on-the-inverse-square-kick-time)

**Question.** Can the [Euler circle](R20a-circle.md) be kicked out
of its plane and still admit direct prediction and short constrained
joins, even after the change of angular speed costs a radian?

**Result (paper).** Yes on the following family. Set `G=1` and
use a signed rational relative kick `0 < |e| ≤ 2⁻²⁰`. In body order:

```
m = (20/7, 2/7, 20/7),      q = (−e₁, 0, e₁),
u = (e₂−e e₃/21, 20e e₃/21, −e₂−e e₃/21).
```

Put `d=e²`, `n=⌊log₂(1/|e|)⌋`. At every rational `T` with
`|T|d ≤ 14`, [Kick.1](../cmd/kickclock/) returns the 18 Cartesian
entries within **joint Euclidean radius `2^(9−2n)`** of the unique
ordinary solution. This is `O(e²)`, smaller than the vertical signal
of order `|e|`. Use these three angles, without any period data:

```
α = (1−d/14) T,    β = (1−41d/644) T,    γ = √6 (1−753d/5152) T.
```

The unwrapped clockwise angle is within `71d` of `α`. At `T=14/d`
the lag is therefore `1 ± 71d` radians. The vertical phase correction
there is `−14√6·753/5152` radians; dropping it changes the scaled
height-speed pair by a chord of length greater than 1. The radial
clock resolves even the order-`d` oscillation of radius. The model
has bounded distances of comparable size throughout the window.

* Lean proves the [polynomial cancellations](../ThreeBody/KickNormal.lean),
  [two frequency and azimuth estimates, and rounded joins](../ThreeBody/KickClock.lean)
  from local hypotheses. [Independent contracts](../scripts/contracts/KickClock.lean).
* The reduction, local bounds, continuation, decoding, instantiation of
  the guards and arithmetic costs below are paper arguments. The command
  replays the direct formula. It does not check a Newtonian proof object.

## 1. Exact physical reduction

Use the outer midpoint as axial reference. With `N=(cos θ,−sin θ,0)`,
`M=(−sin θ,−cos θ,0)` put

```
P = r N,    U = r′ N + M/r,       ρ² = r² + d z²,   ρ>0,
q = (−P−e z e₃/21, 20e z e₃/21, P−e z e₃/21),
u = (−U−e v e₃/21, 20e v e₃/21, U−e v e₃/21).
```

The axial accelerations have relative coefficient `−(40+2)/7=−6`.
The opposite outer mass contributes `−5/(7r²)` radially, the middle
one `−2r/(7ρ³)`. Thus with `r=1`, `θ=r′=z=0`, `v=1` initially,

```
θ′=1/r²,    r″=1/r³−5/(7r²)−2r/(7ρ³),    z′=v,    v′=−6z/ρ³.    (1)
```

Indeed `P′=U`, the transverse term of `U′` cancels and the above
formulas give all three Newtonian accelerations. Local uniqueness
identifies the solution as long as `r>0`. This specializes the
[massive isosceles reduction](https://arxiv.org/html/2501.03517v2#S2).
Here `ρ/(2r)=√(1+d z²/r²)/2` varies even arbitrarily near launch.
No rotation and dilation of a fixed triangle can describe the motion.

Write `r=1+d x`, `r′=d y`. The useful energy identity is

```
1 = v² + 12 z²/[rρ(r+ρ)] + 21d [y²+x²/r²].                       (2)
```

Differentiate `r′²/2+1/(2r²)−5/(7r)−2/(7ρ)+d v²/42` using (1):
the derivative vanishes. Add `1/2`, rationalize `1/r−1/ρ` and
multiply by `42/d` to obtain (2). Thus the *scaled* vertical action
`J=v²+6z²` will be `1+O(d)` provided `x,y` stay bounded. Energy alone
would allow radial excursions of order `|e|` instead of `d`.

## 2. Remove the forced radial oscillation

For the linear vertical flow `z′=v, v′=−6z`, a particular solution
of `x″+x=3z²/7` is `f=(33z²+6v²)/161`, with derivative `g=−6zv/161`.
This is [forced_law](../ThreeBody/KickNormal.lean); the doubled
vertical frequency is off resonance (`1−4·6=−23`). Put

```
a=x−f,  b=y−g,   F=18xz+9z³,   G=3x²−(12/7)xz²−(15/28)z⁴.
```

At launch `(a,b,z,v)=(−6/161,0,0,1)`. First work on the closed box
`|a|,|b|≤1/4, |z|≤1/2, |v|≤11/10` at energy (2). Then `|x|≤.35`,
`|y|≤.28`, `|r−1|,|ρ−1|≤d/2` (use `ρ−r=dz²/(ρ+r)`). Each of
`r,ρ,(r+ρ)/2` is within `d/2` of 1, so the reciprocal of their
product differs from 1 by at most `2d`. Equation (2) gives
`|J−1|≤20d`.

In this box (1) gives the following absolute remainder bounds:

```
θ′ = 1−2d x + Eθ,                      |Eθ| ≤ d²,
v′ = −6z + d F + Ev,                   |Ev| ≤ 32 d²,
y′ = −x + 3z²/7 + d G + Ey,            |Ey| ≤ 20 d².             (3)
```

For details set `q=dz²/r²≤.26d`. For `(1+s)^−k`, `|s|≤d/2`,
`k=2,3,4,6`, the first and second Taylor remainders after the
constant and linear terms are bounded by `7|s|,22s²` respectively,
by differentiation (use `4s²` for `k=2`, `7s²` for `k=3`).
For `(1+q)^−3/2` use `1−3q/2+15q²/8`, error `≤3q³`.
In `v′` retain `−6z r⁻³ + 9d z³ r⁻⁵`, error `≤12|z|r⁻³ q²`;
`|r⁻⁵−1|≤6d|x|`. For `y′` start with
`−x/r³+2[1−(1+q)^−3/2]/(7d r²)`. The last term gives
`3z²/(7r⁴)−15d z⁴/(28r⁶)` with error at most `6q³/(7d r²)`.
Insertion of the radius bounds gives (3).

Consequently, writing `h=v′+6z`,

```
a′ = b − (12/161)v h,       b′ = −a + d G + Ey + (6/161)z h.
```

Here `|h|≤5d`, `|a′−b|, |b′+a|≤d` by `|F|≤4.275`, `|G|<.56`.
In particular for `H=−2b+zv/322`,

```
|H|≤1,     |(θ+d H)′−(1−d/14)| ≤ 5d².                           (4)
```

Indeed the linear derivative of `H` equals `2x−J/14`, so the
defect costs at most `(1+2+2.5/322+20/14)d²`. Starting with
`H=0` proves the angular bound, including the endpoint subtraction.
[azimuth](../ThreeBody/KickClock.lean) uses the signed rescaling
`t↦Tt` to `[0,1]`.

## 3. Two more cancellations close the box

Let `D` differentiate along `(b,−a,v,−6z)` and `w=√6`. Use
the following complex coordinates, perturbations and corrections:

| | `u` | `R` | `p` | `ω` | `k` |
|---|---|---|---|---|---|
| radial | `a−ib` | `−12vF/161−i(G+6zF/161)` | `A−iB` | `1` | `41/644` |
| axial | `v+iwz` | `F` | `V+iwZ` | `w` | `753/5152` |

Find `p,k` by matching coefficients in

```
R + Dp = iω(p − k J u).                                        (5)
```

Use weighted degrees 4 and 3 respectively, with weights `(2,2,1,1)`
on `(a,b,z,v)`. This is a finite rational linear system after
separating the factor `iw`. The explicit polynomials
[A,B,Z,V](../ThreeBody/KickNormal.lean) are the witness: `normalize`
checks the five real identities including `H`, and `modes` checks
(5). No uniqueness or convergence of an infinite normal form is needed.

**Cross-check with the Hamiltonian calculation.** In
[Grotta-Ragazzo–Liu–Salomão §5 (5.1),(5.6)](https://arxiv.org/pdf/2503.03226)
put `α_mass=10` and write `L` for their angular momentum `ϖ`.
Divide their `K` by 2 to make the linear radial frequency one.
In their linear variables the initial vertical squared amplitude is
`L d/(21w)`: the axial length coordinate is relative height divided
by `√21`, circular radius is `10L²/14`, circular speed is `14/(10L)`,
and the momentum scale squared in `S` is `w·14²/(10² L³)`.
The near-identity changes preserve this leading term; the radial
squared amplitude is of higher order. Write the mixed and pure
vertical quartic coefficients in (5.6) as `−c/L,−b/L` respectively.
Differentiating `K/2` in the actions (half squared amplitudes)
gives fractional slowdown coefficients
`c/(21w)=41/644`, `2b/(21w²)=753/5152`. Thus the two reduced
coefficients are already implicit there. We need in addition the
finite-time error on the prescribed velocity and the unreduced angle.

On the box `|u|≤2`, `|p|≤60`. Indeed the absolute coefficient
sums of `A,B,Z,V` are below `4,3,4,10`; monomials are bounded by
`1.1⁴`. The following are the *local* inputs of `clocks` before
signed time rescaling:

```
|u′−iωu−dR| ≤ 512 d²,            |p′−Dp| ≤ 3000 d.
```

The first follows from (3) and the two exact equations for `a,b`.
For the second, differentiating a monomial changes its derivative
from the linear one by at most `4·1.1³·5d` using the component
defects. Multiply by the combined coefficient sum `≤10+4√6`.
By (5), `|ωk|≤1` and `|J−1|≤20d`, this gives

```
|(u+d p)′ − iω(1−kd)(u+d p)| ≤ (512+3000+40+60)d² ≤ 4096d².
```

Multiply by the inverse unit rotation, integrate, then pay `60d`
at each end to recover `u`. For either sign and `|T|d≤14`:

```
|a−ib + (6/161) exp(iβ)| ≤ 57464d,
|v+iwz − exp(iγ)|        ≤ 57464d.                              (6)
```

This is the [Lean transfer](../ThreeBody/KickClock.lean) `freeze`
and its specialization `clocks`. These bounds strictly improve all
four box faces, since `57464d<10⁻⁶`. A first exit is impossible;
bounded positions and velocities with gaps bounded below give
ordinary continuation through both endpoints. This also proves
repeated plane crossings: at successive `γ=π/2+jπ` in the interval
the signs of `z` alternate. There are order `1/d` such oscillations.
No exact periodicity or infinite-time stability is asserted.

## 4. Fixed features and arbitrary joins

Use the reduced lift `(cos θ,sin θ,a,b,z,v,r,ρ)` with the unit
circle, positive radius and distance equations, the box, (2), and
the Cartesian assignments of §1. Clear positive denominators.
These constraints allow arbitrary states satisfying them, not just
points on the launch trajectory. Use three complex features per end:

```
Lθ = exp(iθ)(1+i d H),        Lr, Lz = u+d p from §3.
```

These are six real slots per state of fixed polynomial degree.
Store the axial imaginary coordinate divided by `√6`, using the
basis `(1,i√6)` and squared norm `c²+6s²`; all coefficients are
rational. For `Lθ` the defect relative to rotation at `1−d/14` is
at most `6d²`: use (4) and the extra product
`d |H| |θ′−(1−d/14)|≤d²`. Use rate constants `C=(6,4096,4096)`
and norm caps `R=(3/2,1/8,21/20)` in feature order.

Take `l=2n+10`, `τ=T/2^l`, `δ=2^(−10n)`. In each row and at
level `j=0,…,l` use the exact rotation `Uⱼ` through `2^j τ`
at the corresponding corrected frequency and a rational row `Pⱼ`
within `δ` (§5). Put

```
Wⱼ = 2^j (C d² |τ| + 8δ).
domain:    |L(X)| ≤ R−Wⱼ,
link:      |L(Y)−Pⱼ L(X)| ≤ Wⱼ−6δ.
```

Require the lift constraints at both ends and all rows. These are
fixed-degree rational tests by squaring. At the top
`8·2^l δ < d`, so `Wₗ ≤ (14C+1)d` and launch is in the domain.

* **Base.** From any domain point the exact arc stays in the box:
  until first exit the corrected feature norms grow by at most
  `C d² |τ|`, so `|a−ib|≤1/8+60d`, `|v+iwz|≤21/20+60d`,
  strictly inside all faces. Energy persists. The exact residual
  is at most `W₀−8δ`; replacing the row costs `≤2δ`.
* **Doubling.** Start with norm `≤R−2W`. A passing first link
  puts *any* shared midpoint at norm `≤R−W`, hence in the next
  half's domain. In exact rotations each residual is at most
  `W−4δ`. Add the two after one unit rotation, then spend `2δ`
  to replace the squared row: `2W−6δ`. No error magnification
  depending on the number of levels. See `base`, `spend`, `join`.
  Induction gives existence and inclusion for the exact trajectory.
* **Readout.** Every top link from launch has raw oscillator errors
  `≤(14·4096+1+120)d < 58000d` and orientation chord error `≤86d`
  after removing `i d H`. The same output below covers them all.

This uses direct quadratic residual tests with small additive slack.
It does not prove closure under a constant-factor widening of the
residual at every level as in the [ellipse hull](R20a-ellipse.md#3-four-slots-instead-of-a-tensor),
or discovery of the constraints by a general search.

## 5. Decoder, replay and bit costs

Use §1 with `θ=α`, `v=cos γ`, `z=sin γ/√6`,
`a=−6 cos β/161`, `b=6 sin β/161`, then `x=a+f`, `y=b+g`.
For these ideal inputs and any top endpoint, `f,g` each change by
at most the maximum component change in `z,v` (differentiate on
the box). Thus `r,r′` have errors `≤116000d²` each. The inverse
radius error costs at most twice the radius error. The errors
in each planar vector `P,U` are below `90d` by the chord bound,
`|r−1|≤d/2` and `|r′|≤.28d`. Each physical axial entry costs
at most `58000|e|d < d`. Four planar vectors and six axial entries
therefore cost less than `181d` jointly. Equations (4),(6) also
give this directly without constructing links.

For each corrected angle `φ=√k t`, `k=1,1,6` (here `k` labels
the basis), compute the pair in `(1,i√k)` by `m=24n+96` squares.
Start at `(1,t/2^m)` and floor to mesh `η=2^(−2m)` initially and
after each square. Negative inputs use the same rule. Against the
exact roots of the final rotation the errors satisfy

```
E₀ ≤ (φ²/2+3)η,     Eⱼ₊₁ ≤ 2 Eⱼ + Eⱼ² + 3η.
```

This uses the integral Taylor remainder and `√(1+k)<3`. With
`b=(φ²/2+6)η`, `Eⱼ≤2·2^j b`: divide by `2^j`, sum the linear
rounding costs with the initial error to get `≤b`, then bound the
quadratic contributions inductively by `2·2^m b²`. Indeed
`|φ|<2^(2n+8)` and `2·2^m b<δ`. The last `l+1` pairs, starting
after `m−l` squares, supply all rows for §4 if desired.

Use the final pairs in the rational decoder. All input components
move by at most `δ`; the ideal oscillator values are strictly inside
the box, so the same derivative bounds apply. The radial variables
move by at most `2dδ` each, hence each physical component by less
than `10δ`. Truncating each answer toward zero on mesh `2^(−4n−16)`
costs less than another `d` jointly. At time zero return the exact
launch. The total is below `512·2^(−2n)` as claimed.

Let `N` be the full binary input length. The direct record takes
`O(N)` bits; retaining every rounded row takes `O(N²)` bits. Both
construction and verification by exact regeneration take **`O(N³)`**
bit work: `3m=O(N)` squares of `O(N)`-bit integers with schoolbook
multiplication and shifts, and a fixed number of rational operations
including division and reduction (`O(N³)` even with a linear number
of full-width Euclidean divisions). The optional rows are integer
pairs on a common grid, with widths obtained by shifts. The proof
rules and fixed polynomials are shared, not solved afresh at each
level. This prices checking this specific scheme, not deciding a
general real quantifier formula. Direct working space is `O(N)`.

For `e=2⁻³⁰`, `T=±14·2⁶⁰` the [tests](../cmd/kickclock/main_test.go)
check the signed formula, including the radial terms before floating
conversion. The radius is `2⁻⁵¹` after 2448 squares, versus order
`2⁶⁰` turns. These are checks of arithmetic, not orbit samples.

## 6. What transfers?

In [R7-return](R7-return.md) the third body stays far out. Here
there is no large separation. The key is a constraint that freezes
the action entering *all* the frequencies to within `O(d)` on the
guarded set. The correction is local in state; the phase error then
adds across arbitrary joins. For a general launch independent actions
can vary at fixed energy, and resonances can prevent (5). The open
step is to retain and transport enough action information to control
the resulting accumulated phase shear, without a list of returns.
The precision here is tied to the kick and the launch changes with
the horizon. This does not give arbitrary precision at fixed launch.
