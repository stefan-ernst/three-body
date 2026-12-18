# R20a-drift · How long can one kick keep its clocks?

Version 1 · 18 December 2026 · TB-137 · [Comparison](../PRIOR_WORK.md#tb-137--a-fixed-kick-beyond-the-first-phase-correction) ·
[Lean](../ThreeBody/KickDrift.lean) · [Contract](../scripts/contracts/KickWindow.lean)

**Question.** Keep one nonzero rational kick, its energy and its
angular momentum fixed. At arbitrarily late dates can we still use
the first angular correction of [TB-131](R20a-kick.md), or the
polynomial maps on the full shell of [TB-132](R20a-window.md)?

**The first clock loses phase and the shell maps require growing
degree (paper theorem).** There is a positive
threshold such that for **each** rational kick below it the following
hold. Put `e=|ε|`, `h=e²/42`. Measure the unwrapped clockwise angle
of body 2 from its initial direction. For all signed times, even
after any restart on this motion,

```
θ(t+T)−θ(t) = (1−3h + (2259/736)h²) T + O(h + h³|T|).       (1)
```

* The term omitted by the first clock is `+(251/144256)e⁴` in
  angular speed. In **every** block of `⌈4/h²⌉+1` consecutive
  nonnegative integer dates that clock points at least 120 degrees
  away from the true direction at some date. Likewise in reverse.
  This concerns extrapolation beyond the [command's guard](../cmd/kickclock/).
* At constant accuracy, the degree of a single polynomial pair
  predicting the horizontal direction on the same exact energy
  shell is `Ω(h²|T|)` once `h²|T|` is large. Even the arc used
  for this lower bound has fixed positions, initial orientation,
  spin and energy. A table with a thin end relation on **all** these
  starts has a related obstruction (§5). For each fixed `l≥1`
  and sufficiently small kick, even a local arc of velocity width
  `O(e h^l)` forces degree `Ω_l(h^(2l+2)|T|)` at late dates.

**A replacement with a quantified limit.** For every **fixed** integer
`k≥3` there is `e_k>0` such that for each `0<e<e_k`, two reduced
actions in finite normal coordinates stay within `O_k(h^k)` of
their launch values forever. Three launch rotations with a bounded
coordinate correction recover all 18 entries with joint error

```
C_k h^k (1+|T|) + 2⁻ᵖ.                                    (2)
```

The second term is evaluation error. Bit work is polynomial in
`bits(ε)+bits(T)+p+1` for fixed `k`. For example `k=3` gives
`O(e²)` error through `|T|≤e⁻⁴` with sufficient arithmetic precision.
The constant and threshold are not calibrated here. This estimate
does **not** guarantee arbitrary accuracy at a fixed kick by
increasing `k`, nor a useful fixed error at all times. The all-time
bound on **actions** is stronger than the bound on the state.

## 1. Which point and which Hamiltonian?

Use `G=1`, masses `(20/7,2/7,20/7)`, positions `(−e₁,0,e₁)` and
velocities `(e₂−εe₃/21,20εe₃/21,−e₂−εe₃/21)`. Use the
[exact reduction and decoder](R20a-window.md#1-the-entire-real-domain).
Here `r` is half the base, `z` the relative vertical coordinate,
`u=r'`, `w=z'`, `d²=r²+z²`. In the four-dimensional reduced
phase space, with `q=(r−1,z/√21)`,
`p=(u,w/√21)`, the physical-time Hamiltonian is

```
H = |p|²/2 + 1/(2r²) − 5/(7r) − 2/(7d) + 1/2 = h,
θ' = 1/r².
```

Indeed `−∂H/∂q₂=−6z/(√21 d³)`. The whole real level is ordinary
and `|(q,p)|=O(√h)` by [KickWindow.shell](../ThreeBody/KickWindow.lean).
The ratio `d/(2r)` changes immediately after launch. All subsequent
changes of coordinates keep physical time except when forming the
return map in §2.

Let `ω=√6`. Apply the finite canonical Birkhoff normalization through
degree `N=4k+5` at zero. Write `Ψ` from normal to physical reduced
coordinates, with linear part obtained by making
`(√ω q₂,p₂/√ω)` the vertical oscillator. Write `I_j` for half
the squared radius of each normal pair, `x=I₁`, `y=ω I₂`. Then

```
H ∘ Ψ = K(x,y) + R,       R = O(|normal state|^(4k+6)),
K = x+y − P(x,y) + O((|x|+|y|)³),
P = 3x²/2 + (123/46)xy + (2259/736)y².                    (3)
```

Here and below estimates on analytic remainders hold on smaller
complex neighborhoods before restricting to the real slice. For
the construction see [Grotta-Ragazzo, Liu and Salomão §§2,5](https://arxiv.org/pdf/2503.03226).
In the eigenvariables, the homological operator multiplies a
monomial by `i(m₁+ωm₂)` up to sign, with `m` the exponent differences
in each conjugate pair. Only action monomials survive. Solve off
this kernel, taking zero kernel component in the generators. This
uses just finitely many algebraic divisors at fixed `k`.

For clarity on units: in normalized linear positions `X=q₁`,
`Z=√ω q₂`, the cubic is `−X³−(9/ω)XZ²` and the quartic is
`3X⁴/2+(18/ω)X²Z²−63Z⁴/8`. They agree with (5.1) there at
mass parameter 10 and angular parameter 1 after dividing by two.
Thus (5.6) gives (3): the squared radii there are `2x,2y/ω`.
The radial-only coefficient also follows from the exact planar
Hamiltonian `1/2−1/(2(1+x)²)`.

We need the location of the **given** point relative to the axis.
The pure vertical quadratic part of the radial component of `Ψ`
is uniquely forced. With `D=w∂z−6z∂w` it solves

```
(D²+1) f = 3z²/7,        f=(33z²+6w²)/161,   Df=−6zw/161.
```

This follows by substituting in `r''+(r−1)=3z²/7` to pure
vertical degree two. The normal field has no quadratic terms,
and the frequencies of a quadratic are `0,±2ω`, never one.
See [Kick.forced_law](../ThreeBody/KickNormal.lean). The radial
linear coordinates were not rescaled. At launch inversion subtracts
`(6ε²/161,0)` up to `O(e³)`, so

```
x₀ = (6/161)² e⁴/2 + O(e⁵) ≍ h²,     y₀ = h + O(h²).       (4)
```

This nonzero radial action lets us take **two** very thin annuli
away from the action-angle singularities. A periodic vertical
solution chosen instead of the rational kick would not justify (4).

## 2. Trap the launched actions at every time

Set `δ=h^k`, `s=(x−x₀)/δ`, and use angles `φ,ψ` increasing for
the radial and vertical linear oscillators, respectively. In
`|s|≤6` both radii are bounded away from zero relative to their
scales by (4). A fixed complex neighborhood in `s` and fixed
angle strips are available. On these boxes at `y` within a
small multiple of `h` of `h`, `R=O_k(h^(2k+3))`. The implicit
energy equation gives

```
y = Y(x) + O_k(h^(2k+3)),             K(x,Y(x))=h.
```

Indeed `K_y=1+O(h)` and the `y` derivative of the remainder costs
at most `O(1/h)` by Cauchy. One can solve by contraction around
`Y`, shrinking the complex boxes by fixed amounts. All estimates
on fixed smaller strips in `s,φ,ψ` hold also in any fixed finite
derivative order. In particular `ψ'` is positive and bounded
away from zero on the real annulus.

Take the section `ψ=ψ₀` at the **launch** vertical angle. With
`ψ` as time the Hamiltonian in `(φ,s)` is `−y/(ωδ)` using the
implicit solution: differentiate `H=h` in `x,φ` to get Hamilton's
equations divided by `ψ'`, and rescale `x`. This gives an exact
area-preserving return `F`, with

```
s' = s + O_k(h^(k+3)),
φ' = φ + W(x₀) + δ W'(x₀)s + O_k(δ² + h^(k+3)),
W(x) = −(2π/ω)Y'(x) = (2π/ω)(K_x/K_y)(x,Y(x)).             (5)
```

Primes on `s,φ` in (5) denote one return. The error follows by
integration over `2π`: the perturbed Hamiltonian has remainder
`O_k(h^(k+3))` after division by `δ`, and `W` has bounded second
derivative by regularity at `(x,h)=(0,0)`. By (3) the first correction
inside the ratio is `1275h/368−1395x/368`. Thus
`W'(x₀)→−(2π/ω)1395/368≠0` ([`twist`](../ThreeBody/KickDrift.lean)).

**Why a fixed twist theorem suffices.** Put `m=⌊1/δ⌋`. For
`0≤j≤m`, subtract `j W(x₀)` in the angle lift. With
`γ=δW'(x₀)` and `η=C_k(δ²+h^(k+3))`, (5) gives

```
|s_j−s| ≤ jη,
|φ_j−φ−jW(x₀)−jγs| ≤ jη + |γ| j²η = o(1).
```

See `iterate`. This holds on fixed smaller complex strips:
the constant translation is real, `j|γ|` is bounded, so choose
the initial imaginary `s` width small compared with the spare
angle strip. Start with `|Re s|≤4`. Up to a putative first overrun
the displayed errors are uniformly small and exclude it. During
individual returns the same estimate with bounded time follows
from the differential equations. Cauchy gives `C⁵` convergence of
the errors on real subannuli. Negative iterates up to `m` obey
the same displacement estimates by reversing the section time.

Apply the ordinary **Moser invariant curve theorem** in
[Dolgopyat, Lectures on Bouncing Balls, Prop 3.3](https://math.umd.edu/~dmitry/BBNotes.pdf)
to `F^m`, on each of `−3≤s≤−2` and `2≤s≤3`. For precision about
its hypotheses:

* Translate the action by a constant to make it positive. The
  time-periodic reduced Hamiltonian can be cut off smoothly outside
  `|s|≤5` within the available domain. This realizes a global exact
  annulus map without changing any orbit segments used here.
* If there were arbitrarily small failing kicks, take a subsequence
  along which `m W(x₀)` modulo `2π` converges. After changing lifts,
  the maps converge in `C⁵` to a fixed twist translation with the
  nonzero slope above; the angle increment can be made positive on
  the tested interval by adding whole turns and smoothly extended
  as a positive function outside it. The theorem gives a
  separating invariant curve in each interval, a contradiction.

The closed annulus between these two curves contains the launch
and is preserved in both directions by `F^m` (a homeomorphism
preserving both boundary curves). For every point in it, the
estimates through `m` returns keep `|s|≤4`, including the intervening
continuous arcs, for small enough `h`. Decompose any number of
returns into multiples of `m` and a remainder ([`trap`](../ThreeBody/KickDrift.lean)).
The vertical rate is uniformly comparable to `ω` there. Consequently
we have, in **physical time**,

```
sup_{t∈ℝ} (|x(t)−x₀|+|y(t)−y₀|) ≤ C_k h^k.               (6)
```

For `y` use the implicit energy equation and `Y'=O(1)`. The
potentially long iterate is only a proof of confinement. No return
map is sampled and no assumption is made about the orbit lying on
either invariant curve. Regular and irregular motion between them
are both covered.

## 3. A physical clock, including its boundary term

Write `D=ru+zw/21`, `λ=p·dq` and `λ₀=(P·dQ−Q·dP)/2` in normal
Cartesian pairs `(Q,P)` (here `P` in `λ₀` denotes momentum).
Homogeneity, or direct substitution using the energy, gives

```
θ' − 2D' = 1−2h−(u²+w²/21) = 1−2h−λ(flow).
```

This is [`virial`](../ThreeBody/KickDrift.lean). On a ball about
zero `Ψ*λ−λ₀=dS` because the change is canonical. Fix `S(0)=0`
by integrating on radial segments. In particular `S=O(h)` on
the orbit. With `B=2D−S` and `J=λ₀(normal flow)` we obtain

```
(θ−B)' = 1−2h−J,
J = x K_x + y K_y + O_k(h^(2k+3)).
```

The last equality is half the radial Euler derivative of the
Hamiltonian in normal Cartesian variables, so division by small
actions is unnecessary. Since `x=O(h²)` uniformly, the physical
radial variables `r−1,u` are `O(h)` by (4),(6) and the quadratic
coordinate change. Thus `B=O(h)` **at both ends of any interval**.
Now `J=x+y−2P(x,y)+O(h³)=h−(2259/736)h²+O(h³)` by energy
and `y=h+O(h²)`. Integration proves (1); see `near_axis`, `angle`.
Taking `k=3` suffices. We have an interval for accumulated angle,
not a proof of a limiting rotation number at this point.

### Evaluation for any fixed order

At launch recover the two complex normal coordinates `Q_j−iP_j`
by `Ψ⁻¹`. Rotate them through

```
T K_x(x₀,y₀),             T ω K_y(x₀,y₀).
```

For `θ−B` use rate `1−2h−(x₀K_x+y₀K_y)` at the same point.
Add `B(predicted end)−B(launch)` to the resulting angle. Apply
`Ψ` and the Cartesian decoder. Indeed (6) bounds the rate errors
by `O_k(h^k)`, and the complex oscillator fields have additive
errors `O_k(h^(2k+5/2))` from the remainder gradient. Variation
of constants against the **unit** rotations gives error
`O_k(|T|h^k)`; see `frozen` also for `exp(i(θ−B))`. Both normal
states remain small independently of the estimate, and the
coordinate maps, `B` and decoder have bounded derivatives there.
This proves the dynamical part of (2).

Only fixed jets of these analytic operations are needed. Generate
the canonical changes by the finite homological solves in §1,
compose and invert through degree `N` by substitution, and obtain
the primitive by integrating its Taylor form on the radius. All
coefficients lie in a fixed algebraic field for fixed `k`. Replacing
the charts and primitive by these polynomials on `O(√h)` balls
costs `O_k(h^k)` even in the initial frequency computation, which
must be multiplied by `|T|`. This justifies (2) for a finite
launch formula without numerical access to a normal chart.

For rational input evaluate the fixed algebraic expressions by
field arithmetic and dyadic enclosure. With `b=bits(T)+1` take
`p+b+O_k(1)` initial fractional bits to pay for the time multiplier.
For each angle reduce its magnitude below one by `O_k(b)` halvings,
use the exponential series and round after squaring with `O_k(b)`
extra bits: while the error is below one, each square amplifies
it by at most three. The bounded boundary rotation can be applied
separately. Polynomial evaluations and the well-separated decoder
cost fixed additional guards. This gives joint arithmetic error
`≤2⁻ᵖ` in polynomial bit work. No table of `m` returns, choice of
winding number, or initial phase inversion enters this algorithm.
There is no uniform bound here on the cost or validity threshold as
the normalization order increases.

## 4. Failure on a single fixed launch

With `f(t)=θ(t)−(1−3h)t`, (1) implies for sufficiently small `h`

```
f(t+T)−f(t) ≥ 2h² T − C h       (T≥0).
```

Moreover `|f'|≤C h` since `r−1=O(h)`. Take `L=⌈4/h²⌉`.
The values at integer dates `m,m+L` therefore span at least `2π`,
and successive differences are at most `1/2` in absolute value.
The first integer crossing of an intervening odd multiple of `π`
has cosine at most `−1/2` ([`miss`](../ThreeBody/KickDrift.lean)).
Apply the same argument to `−f(−t)`. At such a date, any nonnegative
predicted radius along the first clock direction gives horizontal
position error at least the true radius `≥4/5`, irrespective of
how the radial and vertical clocks are refined. A uniformly small
angle rounding cannot remove the sign reversal. This is a failure
of the continued formula at a fixed rational launch, not an error
inside the proved window.

## 5. Cost of keeping every join on the same shell

Keep the initial positions and clockwise tangential velocities.
In the decoder vary just the radial and relative vertical speeds on

```
u = 2e s/(1+21s²),     w = ε(1−21s²)/(1+21s²),
0 ≤ s ≤ 1/√21 .
```

Then `21u²+w²=e²`. Every point is valid on exactly the TB-132
shell of this kick, including all reciprocal slots, with fixed
momentum and spin. The first point is the actual kick. At the last
point `z=w=0`, so the radial equation is planar Kepler with unit
gravitational parameter and spin. Its semimajor axis is
`(1−2h)⁻¹`, eccentricity `√(2h)`, mean motion
`(1−2h)^(3/2)=1−3h+(3/2)h²+O(h³)`. True longitude differs
from mean longitude by `O(√h)` uniformly: eccentric anomaly
differs from mean anomaly by at most the eccentricity and the
unit true direction differs from the eccentric-anomaly direction
by `O(√h)` from the ellipse formula, with continuous near-zero lift.
Subtract the launch offset as well.

For fixed `T≠0` the relative lifted angle
`g(s)=sign(T)(θ_kick(T)−θ_s(T))` is continuous by ordinary
dependence and integration of `1/r²`. It starts at zero. The
coefficient difference at the far end is
`2259/736−3/2=1155/736>1` in units of `h²`. Thus for **all**
signed dates, after fixing a sufficiently small threshold,

```
g(1/√21) ≥ h²|T| − C √h.                                 (7)
```

See `gap`. No phase monotonicity between the two starts is needed.
For each complete turn guaranteed by (7), take the first crossings
of the even and next odd multiples of `π`. These give disjoint
ordered intervals of agreement and reversal relative to the kicked
direction. [Lean `degree`](../ThreeBody/KickDrift.lean) combines
the first crossings with [R20's switch count](R20.md#5-a-width-obstruction-even-with-linear-growth).

In particular take any pair of real polynomials of degree `d` in
lifted input slots predicting body 2's horizontal position with
Euclidean error `≤1/2` on that arc. The same proof works for the
unit direction outputs of TB-132. Project on the true kicked
direction at `T` (a constant in the proof). Clear the positive
denominator `(1+21s²)^d`. The sign is correct at the two types
of crossing since `r≥4/5`. The resulting polynomial has degree
at most `2d`. Consequently

```
2d ≥ max(0, floor((h²|T|−C√h)/(2π))).
```

Continuity also suffices if the accuracy premise holds only on
the dense rational parameters. This is exponential in date length
for the whole-shell polynomial row at integer dates `T=2^n` with
one fixed sufficiently small rational kick. Subtracting **one**
launch-dependent rotation from all outputs only changes the
projection direction and does not reduce the cost.

More generally let a Boolean combination of `b` polynomial signs
of degree `d` on a lifted pair contain the graph over the arc,
and let every admitted output there lie within `1/2` in horizontal
position of the truth. Ask if **some** output has nonnegative
projection. Clearing the same positive denominators and eliminating
the fixed number of output variables yields univariate tests of
total degree at most `(2+b+d)^C` for an absolute `C`
([Basu Thm 2.27](https://arxiv.org/pdf/1409.1534); graph validity
and fixed law cost constant extra signs). The same switches give
`(2+b+d)^C ≥` the right side above. This charges expanded signs
and degree, not circuits. It does not cover a relation that is
thin only at the queried launch, or a construction whose admissible
starts shrink with the level. In particular it is **not** a lower
bound on the cost of one physical answer.

### Restricting the starts to a small neighborhood of the kick

Fix an integer `l≥1`, take `a=h^l` and use only `−a≤s≤a` in
the speed formula above. For all sufficiently small `e` depending
on `l`, the same degree conclusion holds with right-hand side

```
max(0, floor((2 h² a² |T| − C_l h)/(2π))).                 (8)
```

Thus, for each chosen power, even restricting the join test to a
neighborhood of that scale leaves growth linear in time at fixed
kick. All these starts are spatial and have the same positions.

To prove this, take `k=2l+3` and the same finite chart for the
entire short arc. Write `X(s)` for its radial launch action. The
physical input changes by `O(e a)=O(e³)` from the kick. By (4)
we still have `X(s)≍h²`. The proof of (6) is uniform here: the
annuli have the same scaled margins and the subsequence argument
also allows varying centers and section phases. Furthermore

```
X'(s)=O_l(e³),       X''(s)=4e²+O_l(e³).
```

Indeed the radial normal pair has size `O(e²)`. Its linear part
is `(0,u(s))`, with derivative `(0,2e+O(e a²))`; the nonlinear
terms and their first two derivatives are `O_l(e²)` since the
input and its first two derivatives are `O(e)`. Differentiate
half the squared norm twice.

Use the finite rate on the integrable energy curve,

```
V(x)=1−2h−(x K_x+y K_y)|_{y=Y(x)},       v(s)=V(X(s)).
```

By (3), `V=1−3h+P(x,h−x)+O_l((|x|+h)³)`, an analytic expansion
in `(x,h)` by the implicit function theorem. Thus on the arc
`V'=−1275h/368+O_l(h²)`, `V''=O_l(1)`. Hence

```
v'' = V''(X)(X')² + V'(X)X''
    = −(1275/368)·168 h² + O_l(h^(5/2)) ≤ −8h².
```

In contrast with the [two-action comparison](R20a-split.md), this
is curvature of the **physical azimuth rate** of the finite model.
We do not differentiate an error estimate in time or assume that
a limiting frequency exists. By §§2–3 the sign-adjusted true angle
`Θ(s)=sign(T) θ_s(T)` differs from `|T|v(s)` by at most
`D + |T|h²a²`, with `D=C_l h`: the bounded primitive is `O_l(h)`
and the rate error `O_l(h^k)` is smaller than `h²a²`. Concavity of
`v(s)+4h²s²` gives an endpoint `b=±a` with
`Θ(0)−Θ(b)≥2|T|h²a²−2D` ([`local_gap`](../ThreeBody/KickDrift.lean)).
Run the same crossing proof from zero to that endpoint, replacing
`s` by `−s` if needed. This proves (8) after absorbing the factor
two into the boundary constant. The threshold depends on `l`, so
the conclusion cannot be intersected over all widths at fixed `ε`.

## 6. Dependencies and next question

Lean verifies the twist calculation, accumulation of complex
iterate errors, transfer from a trapped iterate, unitary transport,
physical virial algebra, quartic angle estimate from the action and
primitive hypotheses, drift separation including the local concavity
step, bad integer dates and the sign-degree count. The canonical
normalization, Moser application,
physical instantiation, bit algorithm and comparisons of certificate
classes remain paper arguments.

The missing implication for [R9](R9.md) and TB-92 is still through
**this specified point**. [R7-lock](R7-lock.md) determines a
relative-periodic branch by solving for some of the launch data;
here the velocities are fixed in advance. Can we replace the two enclosing curves
by a phase representation or checked shrinking domains through the
launch, with precision increasing at fixed `ε`? Confinement to
arbitrarily high *fixed* order as `ε→0` cannot by itself certify
that step. A successful construction must price the residual shear
inside the confined region and its integral in physical time.
