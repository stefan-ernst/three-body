# R20a-annulus · Three cycles that cannot share a clock

Version 1 · 22 December 2026 · TB-232 ·
[Comparison](../PRIOR_WORK.md#tb-92--physical-return-clocks-at-one-fixed-kick) ·
[Exact arithmetic](kick_curvature.py) · [Lean contract](../scripts/contracts/KickReturn.lean)

**Theorem (paper).** Take the [spatial kick](R20a-return.md) and
`h=e²/42`. For every fixed integer `k≥3` and every sufficiently
small positive `e` (threshold depending on `k`), there is a compact
annulus containing the launch in its interior on the reduced upward
section `z=0,w>0`. Masses, energy and spin are fixed. The annulus
is invariant under the **first** return `P`, and has width comparable
to `δ=hᵏ` in the normal radial action measured after sliding to the
normal section. Let `τ` be physical duration and `Δφ` the lifted
increment of the free radial angle in turns. On this annulus there
are **no** real `a,b` and single-valued real `F` with

```
τ = a + b Δφ + F∘P − F.                                      (1)
```

In fact the uniform one-step residual is at least `cₖδ²`, even
allowing arbitrary `F`, and at least `cₖδ` when `b=0`. No bound
on the size or derivatives of `F` is required. The witnesses are
three reduced cycles. The conclusion does not require rational
points on the cycles or periodicity of absolute orientation.

This rules out a shared timing certificate on these neighborhoods.
It does not rule out a different mean per launch, a nonlinear law
with further variables, or a bounded timing error on the rational
orbit itself. In particular the order of `k` and `e` cannot be
exchanged to obtain arbitrarily thin annuli at one fixed kick.

## 1. Curvature at constant energy

Use the analytic reduced Hamiltonian from [R20a-drift §1](R20a-drift.md),
`ω=√6`, `q=(r−1,z/√21)`, `p=(u,w/√21)`:

```
H = |p|²/2 + 1/(2r²) − 5/(7r) − 2/(7√(r²+21q₂²)) + 1/2.
```

Normalize to finite degree `6k+5` by canonical transformations
tangent to the identity in these variables. There are no resonances
except actions. In `x=I₁`, `y=ω I₂` the result is `K(x,y)+R`, with
`R=O(‖(Q,P)‖^(6k+6))`. The quartic part is as in
[Grotta-Ragazzo–Liu–Salomão (5.6)](https://arxiv.org/pdf/2503.03226).
We need one more order:

```
K = x+y − 3x²/2 − 123xy/46 − 2259y²/736
    + 2x³ + (59577/12167)x²y + (3699459/389344)xy²
    + (110357281/12459008)y³ + O((|x|+|y|)⁴).                 (2)
```

Here are finite reproduction details for the coefficients. Put
`q₁=A+B, p₁=i(A−B), q₂=C+D, p₂=iω(C−D)`. Then `x=2AB`,
`y=12CD` in the linear variables. For `n=3,…,6` the coefficient
of `q₁^(n−2j) q₂^(2j)` is `(-1)^n (n−1)/2` at `j=0`, otherwise

```
(-1)^n (−2/7)(−21/4)^j binom(2j,j) binom(n,2j).
```

At each degree `n`, divide the current nonresonant coefficients
by `l₁−l₂+ω(l₃−l₄)` for exponent tuple `l`, giving the polynomial
`g=iG`. Indeed `{H₂,G}` cancels those terms. Replace the series
by its exponential Lie transform through degree six, iterating
`f ↦ {f,G}` with factorial denominators. For monomials with
exponents `m,l` this bracket multiplies coefficients by
`(m₁l₂−m₂l₁)/2` or `(m₃l₄−m₄l₃)/(2ω)` and lowers the corresponding
two exponents of `m+l` by one. Keep the paired exponents, dividing
by `2^l₁ 12^l₃`. [The exact rational-pair calculation](kick_curvature.py)
checks the cancellations after each degree, the quartic and the
pure radial coefficient `2` from the Kepler restriction. The script
is a reproducible finite calculation, not a Lean derivation of (2).

Solve `K(x,Y(x,h))=h` near zero. On this curve put `X=K_x`,
`Z=K_y`. In turns and physical time the integrable rotation and
duration per vertical turn are

```
ρ(x,h)=X/(ω Z),               T(x,h)=2π/(ω Z).                (3)
```

At `h=0` this analytic extension has
`Y=−x+Lx²+O(x³)`, `L=3/2−123/46+2259/736`. Write
`X=1+ux+Ux²+…`, `Z=1+vx+Vx²+…`. Substitution in (2) gives

```
u=−15/46,     U=498735/778688,
v=1275/368,   V=10353285/12459008.
```

The linear coefficient of `X/Z` is `u−v=−1395/368`. The determinant
of the linear and quadratic coefficient vectors of `(X/Z,1/Z)` is

```
(u−v)(v²−V)+v(U−V−v(u−v)) = 62046675/24918016 > 0.
```

See [bend](../ThreeBody/KickReturn.lean). Thus `T=fₕ(ρ)` locally,
with `fₕ'` positive and bounded away from zero and `fₕ''≤−σ<0`
uniformly near the origin. Indeed the second derivative is twice
the determinant divided by the **cube** of the first horizontal
coefficient, with the positive scalings in (3). The negative
action at `h=0` is used only for derivatives of an analytic germ;
the motions below have both actions positive.

## 2. An invariant neighborhood for the first return

Take the vertical normal angle at launch as section and write
`φ` for the normal radial angle in turns, `s=(x−x₀)/δ` with `x₀`
the actual launch action. By [R20a-drift (4)](R20a-drift.md),
`x₀≍h²` and `y≍h` throughout `|s|≤6`. Denote the first normal
return by `Q` and its physical time by `τ*`. On a fixed smaller
complex neighborhood in `s` and both angles,

```
Q(s,φ) = (s,φ+ρ(x,h)) + Oₖ(h^(2k+3)),
τ*(s,φ) = T(x,h) + Oₖ(h^(2k+3)).                            (4)
```

In detail, `R=Oₖ(h^(3k+3))` on these boxes by the degree chosen.
Solving the energy equation shifts `Y` by this amount. Division
by `δ` in the section Hamiltonian and differentiation on smaller
fixed strips costs at most `Oₖ(h^(-k))`, as in
[R20a-drift §2](R20a-drift.md#2-trap-the-launched-actions-at-every-time).
The vertical rate `ω(K_y+R_y)` has error `Oₖ(h^(3k+2))` at fixed
`x` by Cauchy on a `y`-disk of radius proportional to `h`.
The radial action changes by `Oₖ(h^(3k+3))` within one turn.
Integrate the reciprocal rate and the section equations over one
vertical turn to get (4). The section Hamiltonian is periodic in
both angles, so the map is exact symplectic for `ds∧dφ` (constant
rescaling of area).

Put `m=⌈32/δ⌉`. Up to `m` iterates in either direction, (4) gives

```
|sⱼ−s|=Oₖ(h^(k+3)),    |xⱼ−x|=Oₖ(h^(2k+3)),
φⱼ−φ−jρ(x,h)=Oₖ(|j| h^(2k+3)).                              (5)
```

These estimates persist for complex starts in fixed smaller strips:
the accumulated imaginary drift from `ρ` is at most a constant
times `mδ |Im s|`, so choose the `s` strip first small enough to
leave angular room. Use the bounds up to a putative first exit;
they keep `|Re s|≤5` from `|Re s|≤4` and preserve the spare
angular room. Cauchy then controls derivatives on smaller boxes.
In particular, after subtracting an integer from the lift,

```
Q^m(s,φ) = (s,φ+βₕ+Aₕ s) + o(1),
βₕ = mρ(x₀,h) mod 1,   Aₕ=mδ ρ_x(x₀,h) → −32·1395/(368ω).
```

There is an invariant essential analytic circle of `Q^m` in each
of `−3<s<−2` and `2<s<3`, with irrational dynamics. To detail
uniformity, take any purported failing sequence `h→0`, pass to
a convergent subsequence of the constant lift parts and choose
in each limiting twist interval a fixed Diophantine rotation in
its interior. Apply [Figueras–Haro–Luque Thm 2.5](https://arxiv.org/pdf/1601.00084)
with the corresponding limiting horizontal circle. In angular-first
coordinates use the standard form, primitive `s dφ` up to sign,
and vertical complement. The analytic bounds on the map derivatives
through order two are uniform by (5); the embedding has derivative
`(1,0)`, fixed strip and positive margin; the normal pairing is
unit and the averaged torsion tends up to sign to the nonzero
limiting shear. The two fixed frequencies have fixed divisor
constants. Thus (23) holds since the error tends to zero, and
(24) keeps the circles in the chosen interiors. Only the local
analytic domain is needed: the Newton corrections in their §2.4
evaluate the map and primitive inside the stated complex box.
Equivalently extend the section Hamiltonian with a smooth cutoff
outside the real working strip for the global exact map, retaining
analyticity on the box of the estimates. No claim of global analytic
cutoff is needed.

Each such circle is invariant under `Q` itself. Its image is another
minimal set for `Q^m`; if they meet they coincide. If disjoint, the
image lies strictly above or below the first circle. The map
preserves the order of disjoint essential circles (use the same
Hamiltonian extension), contradicting return after `m` images.
Thus the closed annulus between the two circles is invariant under
`Q` in both directions and contains the middle strip `|s|≤2`.

## 3. Three cycles and the physical clock

Let `p` be the nearest integer to `mρ(x₀,h)`. For each
`l=p−1,p,p+1` the equation

```
φₘ(s,φ)−φ = l
```

has a unique solution `s=g(φ)` in `|s|<1` for each `φ` by the
strict twist and the size of `Aₕ` (absolute value greater than
40 for small `h`). The graph is periodic. On it the lifted angle
increases by the constant `l`, so the integral of
`(Q^m)* (s dφ)−s dφ` along the graph is `∫(sₘ−s)dφ=0` by
exactness. Hence `sₘ=s` somewhere. This produces a cycle of length
dividing `m`; its mean winding is exactly `l/m` for the original
lift. No lower bound on the least period is used.

By (4)–(5) its mean duration `d_l` differs from `T(x,h)` at its
start by `Oₖ(h^(2k+3))`. Its mean winding differs from `ρ(x,h)`
by the same order, so

```
d_l = fₕ(l/m) + Oₖ(h^(2k+3)).
```

The middle second difference is at most `−σ/m²+Oₖ(h^(2k+3))`
by §1. The first difference is bounded below by a positive constant
times `1/m`. Summing (1) around each cycle would require
`d_l=a+b l/m` exactly, and a residual bounded by `ε` would require
the three errors to be at most `ε`. This costs at least a constant
times `δ²`, or `δ` for `b=0`. See the checked [cycle and concavity
implications](../ThreeBody/KickReturn.lean).

**Changing section.** In the normal tube the physical oscillator
angle `arg(w+iωz)` differs from the vertical normal angle, up to
choice of origin, by a single-valued `O(e²)` shift as in
[R20a-return §1](R20a-return.md#1-crossings-and-the-bounded-error-question).
Both angles increase with rates bounded above and away from zero.
Slide each normal-section state by the unique small signed time
`u` to the corresponding physical crossing; choose origins to match
at launch. The inverse slides back, and the slides conjugate the
first returns since the next crossing is one turn later in both
lifts. On the normal section the new roof is `τ*+u∘Q−u`, with
the same cycle sums. Width refers to `x` pulled through this slide.

The normal radial turn lift restricts to the annulus. One may
equally use the argument of `a−ib` in [R20a-return §2](R20a-return.md#2-two-successive-durations)
divided by `2π`: this complex number differs from the normal radial
coordinate divided by `e²` (using `Q₁−iP₁`) by `O(e)` uniformly
along the arcs. The leading magnitude is bounded below by the
nonzero free amplitude, so the phase difference has a single-valued
small lift. The extra slide adds another endpoint difference.
Thus the cycle windings agree. A different continuous return lift
adds a constant integer on this connected annulus and only changes
the intercept. The uncorrected radius about `r=1` need not have
this winding. Absolute azimuth is reconstructed by integrating
`1/r²` and using the [Cartesian decoder](R20a-kick.md#1-exact-physical-reduction);
the reduced point returns even if the triangle has rotated in space.

**Scope.** The proof iterate costs order `h^(-k)` returns if
expanded; it is not part of a prediction algorithm. The obstructions
are local to the shared law. For TB-233, if two cycles of unequal
mean duration occur in the closure of one orbit, its all-stride
discrepancy must be unbounded: a bounded error about one slope
passes with twice the bound to every finite run in the closure by
continuity. Repeating a cycle then forces its mean to equal the
slope. Containment in the same invariant annulus does **not** imply
membership in the same orbit closure.
