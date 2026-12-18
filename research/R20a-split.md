# R20a-split · Two independent actions on one energy shell

Version 1 · TB-135 · 18 December 2026 · [Register](../RESEARCH.md) ·
[Comparison](../PRIOR_WORK.md#tb-135--two-actions-at-fixed-energy)

**Question.** In [R20a-kick](R20a-kick.md) the radial amplitude was
second order. What if it is first order, with arbitrary initial phase?
Can each half of a doubled link use its **own** action-dependent
frequencies, even when the shared state is not reached by the flow?

**Result (paper).** Yes. Three rotations suffice for joint `O(e²)`
accuracy through signed time `14/e²`, where `e` is the largest initial
reduced displacement or speed. The two small modes need separate
actions. The physical longitude needs only energy, but to **one more
degree**, and a boundary term involving radial speed. Six real mode
and orientation coordinates suffice besides the exact constraints.
The row tests vary with the starting actions. The direct answer and
its replay cost `O(N³)` bit work for `N` input bits.

[Lean](../ThreeBody/SplitNormal.lean) checks the physical polynomial
identities. [SplitClock](../ThreeBody/SplitClock.lean) proves the
action and phase estimates from local rates, change back to raw
coordinates, longitude inequality, rounded join and an equal-energy
separation. [Contracts](../scripts/contracts/SplitClock.lean).
Instantiation with Newtonian remainder estimates, coverage, physical
error and bit bounds are paper proofs. [Run Split.1](../cmd/kickclock/).

## 1. Inputs and direct formula

Keep `G=1`, masses `(20/7,2/7,20/7)`, unit clockwise specific spin.
Use **unscaled** coordinates `(x,y,z,v)`: radius offset, radial speed,
relative axial height and relative axial speed. Write `r=1+x`,
`ρ=√(r²+z²)`, `k=e₃`, `n=(cos θ,−sin θ,0)`, `m=(−sin θ,−cos θ,0)`.
The decoder, also used for the exact launch at `θ=0`, is

```
P = r n,   U = y n + m/r,
positions  = (−P−zk/21, 20zk/21, P−zk/21),
velocities = (−U−vk/21, 20vk/21, U−vk/21).
```

Use arbitrary rational initial entries with
`0<e=max(|x|,|y|,|z|,|v|)≤2⁻⁸⁰`. Let `T` be rational, `|T|e²≤14`.
Subscripts `0` mean launch. Define

```
R = x²+y²,               J = v²+6z²,              w = √6,
K₁(R,J) = 3R/2 + 41J/644,      K₂(R,J) = 861R/644 + 753J/5152,
E* = R + J/21 − 2x³ − 6xz²/7.
```

Compute the endpoint without any intermediate state:

```
X−iY = (x₀−iy₀) exp(i T (1−K₁(R₀,J₀))),
V+iwZ = (v₀+iwz₀) exp(i w T (1−K₂(R₀,J₀))),
Θ = T (1−3E*₀/2) + 2(Y−y₀).
```

Apply the decoder to `(X,Y,Z,V,Θ)`. The [rational implementation](../cmd/kickclock/split.go)
returns a joint Euclidean radius `2^(62−2n)` for `n=⌊log₂(1/e)⌋`.
The small threshold pays for conservative constants, not a proposed
physical transition. The formula is regular when either mode vanishes.

### Why energy cannot supply both clocks

Take `x=z=0` and compare `(y,v)=s(1/5,2/5)` and `s(1/11,10/11)`
at `T=14/s²`, `0<s≤2⁻⁸⁰`. Both have the same exact energy excess
`s²/21` in the normalization below, the same spin, and both initial
vertical phases are zero. At fixed `R+J/21` the changes in `K₁,K₂`
are respectively `105/644` and `−8925/5152` times the change in `R`.
Here `ΔR=96s²/3025`. Thus half the difference of the two axial
angles lies between `.94` and `1`. The chord between the two unit
rotations is **greater than `3/2`**, checked in `separate`.

Even if given the correct initial amplitude, no *common* axial unit
multiplier determined just by energy, spin and date can give `o(s)`
error on both. One chord error is at least `3/4`, hence the error
in `v+iwz` is at least `3s/10−O(s²)` by the prediction bound. This
observable is a fixed linear combination of Cartesian entries.
This rules out that particular energy-only clock, not nonlinear
prediction in general.

## 2. Exact domain and polynomial cancellations

As in [R20a-window §1](R20a-window.md#1-the-entire-real-domain),
direct substitution gives

```
x′=y,   y′=r⁻³−5/(7r²)−2r/(7ρ³),   z′=v,   v′=−6z/ρ³,   θ′=r⁻².
E = y²+v²/21+(1−1/r)²+(4/7)(1/r−1/ρ).
```

Use all orientations and positive `r,ρ` with `E≤3e²` and the
displayed geometric assignments. Launch belongs by
`1/r−1/ρ=z²/[rρ(r+ρ)]`. Conservation and the [shell lemma](../ThreeBody/KickWindow.lean)
with parameter `8e` give `|x|,|z|≤16e`, `|y|,|v|≤8e`. Hence
`r,ρ∈[.99,1.01]`. In `E` the coefficient of `z²` is then at
least `1/4`, and that of `x²` at least `.98`. Thus
`|x|,|y|≤2e`, `|z|≤4e`, `|v|≤8e`. This compact region gives global
ordinary continuation in both directions; smooth local uniqueness
identifies the Newtonian solution. No long-time accuracy follows
from the shell alone.

Let `B=8e`. With each omitted remainder bounded by `512 B⁴`,

```
y′ = −x + f + F,     f = 3x²+3z²/7,    F = −6x³−12xz²/7,
v′ = −6z + g + G,    g = 18xz,         G = −36x²z+9z³,
θ′ = 1−2x+3x²−4x³,                     E = E*.
```

For explicit bounds put `q=z²/r²≤1.03B²`. Use
`y′=−x r⁻³ + (2/7)r⁻²[1−(1+q)^(-3/2)]`,
`v′=−6z r⁻³(1+q)^(-3/2)` and
`1/r−1/ρ=r⁻¹[1−(1+q)^(-1/2)]`. The two binomials in `q` have
linear Taylor errors at most `2q²`. Expand `r⁻³` through degree
two with error `≤12B³`, `r⁻⁴` through degree one with error
`≤12B²`, use `|r⁻⁵−1|≤6B`, and expand `r⁻²` through degree three
with error `≤6B⁴` (linear truncation `≤4B²`). These derivative
bounds give the stated common allowance, including the energy.

Write `D` for differentiation along `(y,−x,v,−6z)` and `N` along
`(0,f,0,g)`. Use the explicit homogeneous pairs in
[SplitNormal](../ThreeBody/SplitNormal.lean):

```
u = x−iy + (A−iB₂) + (A₃−iB₃),
p = v+iwz + (V₂+iwZ₂) + (V₃+iwZ₃),
h = −2y + H₂ + H₃.
```

Here degree-two entries have unsuffixed names in Lean, including
`B₂=B`. To derive them, solve `D` minus the linear output rotation
on degree-two polynomials with right side minus the quadratic force.
At degree three include `N` of the degree-two correction, the cubic
force and two unknown coefficients multiplying `R,J` in each
frequency. Match monomials over the rationals, identifying `iw`
as a basis vector with square `−6`. For longitude start with
`−2y` and match to `1−3E*/2`. `quadratic` and `cubic` verify the
result exactly. In particular

```
H₂ = −vz/14 − 3xy/2,
H₃ = 3v²y/161 + 3vxz/161 + x²y/2 + y³/3 + 33yz²/322.
```

The coefficients agree with [Grotta-Ragazzo–Liu–Salomão (5.6)](https://arxiv.org/pdf/2503.03226)
in the [TB-131 normalization](R20a-kick.md#3-two-more-cancellations-close-the-box):
the linear squared amplitudes divided by their angular momentum
are `R,J/(21w)`. Differentiate half the normalized Hamiltonian in
the two actions and divide by the respective linear frequencies.
The mixed term therefore has fractional coefficients in ratio
`21:1`. No novelty is claimed for those coefficients.

## 3. Uniform local errors and action transport

Set `M=16e`, `C=2³²`, `I₁=|u|²`, `I₂=|p|²`. On the entire domain,

```
|u|,|p| ≤ M,
|u′−i(1−K₁(I₁,I₂))u|, |p′−iw(1−K₂(I₁,I₂))p| ≤ C e⁴,
|(θ+h)′−(1−3E/2)| ≤ C e⁴.                                     (1)
```

Here are details of the allowance. For each corrected observable
the absolute coefficient sums of degrees two and three are at most
`16,48` (include `w` in the axial sum). Its correction beyond the
linear term is at most `17B²`. The raw axial norm is at most
`√(64+96)e` and raw radial norm at most `√8 e`, giving the cap.
After the cancellations the derivative of the quadratic correction
against the remaining cubic and higher forces costs at most
`2·16·46 B⁴`, and that of the cubic against all nonlinear forces at
most `3·48·19 B⁴`. Raw force errors cost at most `512B⁴` per mode;
for longitude charge `(1+2+3/2)512 B⁴` including energy. Each action
changes by at most `102B³` on passing from raw to corrected modes
(sum of norms below `6B`). The sum of the two frequency coefficients
including the factor `w` is below 4 per row. Replacing the raw cubic
frequency term by the corrected one thus costs at most
`(4·102·3+36·17)B⁴`, since each mode is below `3B`. Together these
are below `C e⁴`.

For a signed length `t` rescale the arc to `[0,1]`. In either small
row, putting the row's own mode first, the integrated angle at a
state `(u,p)` is `c−a|u|²−b|p|²` with `L=|a|+|b|≤4|t|`.
For example in the axial row `c=wt`, `a=wt·753/5152`,
`b=wt·861/644`, and the inputs are `(p,u)`. Put

```
D = C e⁴ |t|,                F(D,L) = D + 2 M² D L.
```

The derivative of the squared modulus loses the entire instantaneous
rotation: only twice the real inner product with the residual remains.
Thus each action changes by at most `2MD`, including on any prefix.
Freezing the angles at the starting actions in (1) now costs at most
`L·2MD·M` in addition to `D`. Multiplication by the inverse frozen
rotation proves the endpoint error `F(D,L)` for each mode. See
`drift`, `shear`, `predict`. No division by a mode amplitude occurs.

## 4. Joins using the midpoint's own actions

Here is a rational relation, optional for direct evaluation. Keep
the exact domain of §2 at both ends, with `E` equal across each
link. The six real coordinates are the pairs for `u,p` and the
corrected orientation. For the last use
`W=exp(iθ) Σ_{j=0}^{12}(ih)^j/j!`. The circle pair is in the lift.
With `δ=2^(−10n)`, `|h|≤20e` gives `|W−exp(i(θ+h))|<δ/10`.
In the axial pair store the imaginary component divided by `w`;
the squared norm is then `c²+6s²`. No unwrapped angle is a state
variable.

Use `l=2n+10`, `t=2^j T/2^l` and the **additive** allowance
`Dⱼ=2^j(C e⁴ |T|/2^l + 16δ)` for `0≤j≤l`. In each small row
require both

```
|I(Y)−I(X)| ≤ 2 M Dⱼ,
|mode(Y)−Pⱼ(X) mode(X)| ≤ F(Dⱼ,L)−6δ.
```

`Pⱼ(X)` approximates the rotation computed at **X** within `δ`.
Use the row's own `L`; a positive `√6` in a threshold can be
eliminated by sign and squaring, or kept as a fixed algebraic
constant. For orientation use `W` and the same residual test with
`L=0` and angle `t(1−3E/2)`. These rotations agree at both starts
of a join by energy. The base tests follow from §3, (1) and the
extra `16δ`: a rounded multiplier costs at most `2δ` and the
orientation truncations together at most `δ/5`.

For two passing links, the action bounds add. Write `U,V` for
the exact row rotations at the first and middle states. The first
link gives `|U−V|≤L·2MDⱼ`, so switching the second rotation costs
at most `2M²Dⱼ L`. This is paid by

```
F(2Dⱼ,2L) − 2 F(Dⱼ,L) = 4 M² Dⱼ L.
```

Each half costs `2δ` to restore its exact multiplier; the doubled
row costs `2δ` to round again. This leaves `6δ` slack. This is
[Split.join](../ThreeBody/SplitClock.lean); the same argument with
zero shear gives the orientation estimate. No reachability premise
is used. In particular the two links are **not** required to have
the same split, even approximately beyond their own action tests.

For explicit polynomial rows, factor off the free rotation. Use
the [integer ladder](R20a-kick.md#5-decoder-replay-and-bit-costs)
for its values at all levels to error `δ/10` (the stated `m=24n+96`
has this margin). The remaining angle has size at most
`4·14·16²=14336`, or `63` for orientation. Use its exponential
Taylor polynomial with first omitted degree `k=2¹⁷+12n`; the real
angle remainder is at most `(3·14336/k)^k<δ/10` by `k!≥(k/3)^k`.
Use the basis `(1,iw)` in the axial row. These rational polynomial
tests have fixed coordinate count but **growing degree**. With
shared Horner instructions using division by successive integers,
and integer pairs on a common grid, a table uses `O(N²)` bits and
can be generated or checked by regeneration in `O(N³)` bit work.
This prices the specified circuit schema and rows, not expanded
polynomial coefficients or a general real decision procedure.

## 5. From corrected modes to the reported error

At the top `Dₗ≤2³⁸e²`, `2M²L≤28672`, hence `F(Dₗ,L)≤2⁵³e²`.
Removing the rounded multiplier stays within this budget. For either
mode the raw changes at each endpoint cost at most `A=17B²`.
Replacing the starting actions in the exponential costs at most
`2M²AL` more. Thus both raw mode errors are at most
`F(Dₗ,L)+A+F(A,L) < 2⁵⁴e²` by `raw`. This covers the true endpoint
directly by §3 and every top link from the launch.

For the physical angle the energy truncation costs at most
`(3/2)|T|·512 B⁴`. Replace `h` by `−2y` at both ends and the last
`y` by `Y`; this costs at most `2A + 2·2⁵⁴e²`. Including the
integral of (1), the unwrapped angle error is below `2⁵⁷e²`
(`longitude`). For arbitrary top links the same bound holds as
a chord by the orientation test, with `δ/5` extra truncation
absorbed in this margin. This explains why keeping only `R+J/21`
in the orientation would be insufficient for general positions:
a cubic rate over `14/e²` can contribute order `e`.

For the executable use `m=24n+96` squares per rotation as above.
All three exact arguments have modulus below `2^(2n+8)`, including
the small correction to longitude even with rounded `Y`. Thus each
rotation costs less than `δ` in norm; multiplication by the raw
inputs costs less than `δ` per mode, changing longitude by at most
`2δ` more. Truncate each final entry toward zero to `4n+16`
fractional bits; at time zero return the launch. With
`r,1/r≤2`, `|y|≤1` for true and predicted points and reciprocal
gain `≤4`, each planar vector error is below `2⁶⁰e²` by the
decoder triangle inequality. Each of the six axial errors is below
`2⁵⁵e²`. The four planar vectors and six axial entries together cost
less than `2⁶²e² ≤ 2^(62−2n)`.

The record, working space and each intermediate integer use `O(N)`
bits. There are `O(N)` schoolbook squares with shifts, and a fixed
number of rational operations (including reduction, conservatively
`O(N³)` by ordinary Euclid). Exact line replay costs the same as
construction. [Tests](../cmd/kickclock/split_test.go) check §1's
equal-energy pair at `s=2⁻⁸⁰` and a negative date with all initial
coordinates nonzero, including the small longitude term before
floating conversion. These test the formula, not the physical theorem.

## 6. Scope for general motion

[R20a-window](R20a-window.md) already allows different splits at
joins and gives arbitrary precision on the kick window with growing
matrices. Here the fixed mode corrections give explicit leading
frequencies and a fast executable. Unlike [R7-spatial](R7-spatial.md)
there is no large separation. The result still depends on exact
isosceles symmetry. The transferable estimate is the two-budget
rule: measure squared-mode drift separately from phase drift and
charge the change in frequency **once** at a join. For general motion
the missing input is a controlled representation of the slow variables
when they exchange a leading fraction of their actions. The small
residual in (1) does not give that input at unbounded times.
