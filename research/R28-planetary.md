# R28-planetary · Exact time formulas at the fast-grid masses

[Version 1](https://github.com/stefan-ernst/three-body/blob/fd838b448979b19d1be521f2f77fd45057d95847/research/R28-planetary.md) · 20 December 2026 · TB-155 · [Register](../RESEARCH.md) ·
[Comparison](../PRIOR_WORK.md#tb-155--mixed-gates-at-planetary-mass-ratios) ·
[Parametric contract](../scripts/contracts/PlanetaryReturn.lean)

**Conditional paper result.** Assuming the physical return, continuation,
group closure and R25–R28 transport arguments in §§2–6, for every
rational `0<μ<1/3` the
[R28](R28.md) mixed scalar and linear exclusion holds at generic
spatial launches for `(μ,1,μ)`. On the **rational** rows selected by
the verified long-date machine, a different conclusion follows:
almost all require growing size for exact formulas regular at zero.
This additionally requires same-mass `(G)` and the R28-grid compiler,
contact and projection steps. See [the audit](premise-audit.md#other-inputs-and-decisions).

## 1. Statement and proof strategy

Fix the gravitational constant at one, one labeled body and a real
unit vector `n`. Use the twelve coordinates `L` of two independent
relative positions and velocities with distinct positions, and center
the state. If `L` is algebraically independent over `ℚ(μ,n)`, no
system in [R28 §1](R28.md#1-statement) gives the time germ of that
body's position dotted with `n`.

In particular, allow any finite list of rational rates `|b|<1`,
all mixed time and launch derivatives of the lifted shorter states
`Z(bt,L)`, time and complex constants. Allow a finite square rational
implicit system with arguments and output among its unknowns and
any finite mix of gates

```
Tv=(Tu)R(u,v),          TU=(Tu)A(u)U,          T=∂t,
```

with rational `R,A` of the indicated arguments and invertible
matrices `U` of arbitrary sizes. Work in `ℂ((t))` with defined
divisions and invertible total Jacobian, including the indicated
argument derivatives. Coefficients and branches may be chosen at
this one launch, with parameters constant in time. No differentiable
choice of formulas in `L` is required.

The mixed word and generic comparison of R28 need one special
orbit at **these fixed masses** where the closed paths invisible
to the shorter inputs generate all odd symplectic section jets.
We establish that input in §§2–5, then check the transfer in §6.
The statement is invariant under relabeling; §7 uses `(1,μ,μ)`.

## 2. Physical units from the three positions

Write `h=1+2μ`, `R₀³=1+μ/4`. Divide lengths by `R₀`, leaving time
unchanged. In these coordinates the two equal masses are at
`(±r cos θ, ±r sin θ, −y/h)` and the middle mass at
`(0,0,2μy/h)`. The distance from the middle mass to either other
body is `√(r²+y²)`. This centered isosceles locus is invariant:
rotation by `π` about the axis interchanges the equal masses.
Divide the Lagrangian by `2μR₀²`. The kinetic energy becomes
`(r′²+r²θ′²+y′²/h)/2`. The positive attraction potential is

```
(μ/(4r)+1/√(r²+y²))/R₀³ .
```

Take specific momentum `r²θ′=1`, reduce the cyclic angle, set
`z=y/√h`, `p=r′`, `w=z′` and add `1/2` to the Hamiltonian:

```
H = (p²+w²)/2 + 1/(2r²) − μ/((4+μ)r)
    − 4/((4+μ)√(r²+h z²)) + 1/2 .
```

This constant change of units rescales the canonical form and
energy together. In particular no factor is left on physical time.
The reflection negates `(z,w)`. On `z=w=0` the radial potential
is `(1−1/r)²/2`; the unit-spin ellipse of eccentricity `e` has

```
ε=H=e²/2,   A=1/(1−e²),   r=A(1−e cos E),
t=A^(3/2)(E−e sin E),    D=2πA^(3/2).
```

The oriented motion returns too: the horizontal vector is
`A(cos E−e,√(1−e²) sin E)`. At periapsis `p=0`, `p′≠0` for `e>0`.
The normal equation is `z″=−l z/r³` with

```
l = ω² = 4h/(4+μ),       ω>0.
```

We have `1<l<25/16`: the upper test reduces to `103μ<36`,
true for `μ<1/3`. Thus `k<kω<k+1` for `1≤k≤4`. This excludes the
needed roots of unity but **not** general rational resonance:
`μ=11/41` gives `ω=6/5`. The earlier `√6` irrationality argument
would not apply unchanged.

## 3. Two independent pole shears fixing the earlier data

Let `f=1−e cos E`. In anomaly coordinates the normal equation is
`f z_EE−f_E z_E+l z=0`; the factors of `A` cancel. Differentiate,
use `f_EE=1−f`, and set `E=is`, `v=z_E`. Then

```
v_ss = Q v,     Q=1+(l−1)/(1−e cosh s).
```

The change from `(z,A^(3/2)z′)` to `(v,v_s)` has determinant `il`.
For `a=acosh(1/e)` the residues at `±a` are
`q_±=∓(l−1)/√(1−e²)`, both nonzero. At a pole write `u=s∓a`.
The regular solution `φ_±=u+q_±u²/2+O(u³)` has a companion
`φ_±∫du/φ_±²` of Wronskian one. The integrand has residue `−q_±`.
Consequently positive continuation adds to a solution `g` the term
`−2πi q_± φ_± W(φ_±,g)`, with `W(f,g)=fg′−f′g` here in `s`.

On the intervening interval `Q≥1`, so `φ₋` starts with slope one
and stays positive with slope at least one by convexity up to
any possible first zero. At the right endpoint the two local
solutions are bounded, with at worst logarithmically growing first
derivatives. Hence `W=W(φ₋,φ₊)=φ₋(a)≥2a>0`. In this basis the
two matrices are opposite shears with the **same** nonzero
off-diagonal `−2πi q₋W`. Powers fill each additive root group in
Zariski closure, giving `SL₂`. This uses the sign `l>1`, not a
derivative of monodromy in eccentricity. Compare
[R26 §§2–4](R26.md#3-two-loops-invisible-to-the-supplied-data).

Use paths from zero to small circles around the poles and back,
mapped to physical time. The returned anomaly branch gives the same
state and reciprocal lift, regular everywhere on the paths. Include
also the loops obtained by going out along the real axis to `jD`,
following the translated loop, and coming back, for every integer
`j`. A period alone is **not** among the required closed paths.

Indeed the lifted ellipse is holomorphic for
`|Im t|<τ=A^(3/2)(a−e sinh a)`. On `|Im E|<a` the derivative of time
with respect to anomaly has positive real part, giving injectivity
by integration on segments. The boundary lines have images outside
the open time strip. The sine is bounded on the closed anomaly
strip, so bounded image sequences have bounded preimages. The
image is therefore open and relatively closed within the time
strip and contains zero. All launch jets are single-valued there
by the successive linear variational systems. Since `max |b|<1`
(use zero for an empty list), sufficiently small circles keep all
rescaled paths inside this strip, even after real translations.
Thus all earlier jets are fixed, to every order.

## 4. The physical radial return

Set `x=r−1`, `X=(x²+p²)/2`, `Y=(l z²+w²)/2`. Expanding §2 gives

```
H₂=X+Y,    H₃=−x³−3l xz²/2,
H₄=3x⁴/2+3l x²z²−3lh z⁴/8 .
```

In particular the `z²` term comes from `l z²/(2r³)`, not a
constant vertical spring. Use `{x,p}={z,w}=1`, `D₀={·,H₂}`,
`B₀={H₃,·}`. With `d=4l−1`, `V=9(hd+l(8l−3))`, take

```
6d S₃ = d(6x²p+4p³) + 9l(2l−1)pz² + 18l(xzw+pw²),

64ld S₄ = 24ld(xp³−x³p) + (24hld+72l²(2l−1)−lV)z³w + Vzw³
          + 8l[(6l−21l²)xpz² + 15l xpw² − 3x²zw + (6l−3)p²zw].
```

For example, the mixed cubic ansatz `Apz²+Bxzw+Cpw²` gives
`A+lB=3l/2`, `2A+B−2lC=0`, `B=C`. At degree four use the four
mixed monomials in the last line and the two vertical ones, leaving
`XY,Y²` as normal terms. Direct differentiation gives

```
D₀ S₃ = H₃,
H₄ + B₀ S₃/2 − D₀ S₄ = −3X²/2 − a₁ XY − a₂ Y²,
a₁ = 3(7l−1)/(2d),       a₂ = V/(16ld).
```

These are [parametric Lean identities](../ThreeBody/PlanetaryReturn.lean).
The signs correspond to pulling back by the time-one flows of
`S₃` then `S₄`: `{H₂,S₃}=−H₃` cancels the cubic, leaving half
its bracket at degree four. Both flows preserve reflection and the
radial plane. Write the resulting Hamiltonian `K(X,Y)+O(5)` with
`K=X+Y−3X²/2−a₁XY−a₂Y²`.

**Comparison in the source units.** In
[Grotta-Ragazzo–Liu–Salomão (5.1),(5.6)](https://arxiv.org/pdf/2503.03226#page=32)
put `α=μ`, spin parameter `ϖ`, and substitute into our series
`(x,p)=(x₁,y₁)/√ϖ`, `z=x₂/√(ϖω)`, `w=y₂√(ω/ϖ)`, multiplying
the Hamiltonian by `2ϖ`. The quadratic rates become `2,2ω`;
the `x₂⁴` coefficient before normalization becomes `−3h/(4ϖ)`.
After normalization the mixed and vertical squared-radius
coefficients are `−a₁ω/(2ϖ)` and `−a₂l/(2ϖ)`, agreeing with
(5.6) since

```
a₁=3(24+55μ)/(2(12+31μ)),
a₂=9(128+380μ+31μ²)/(64(12+31μ)).
```

**Return at fixed energy.** In canonical vertical coordinates
`(√ω z,w/√ω)` let `I` be half the squared radius, so `Y=ωI`.
The integrable vertical angle advance per radial revolution is
`2πω K_Y/K_X` on `K=ε`. Along that curve `dX/dI=−ω K_Y/K_X`.
At the origin it is `−ω`, so the limiting derivative of the
advance in **unscaled** `I` is

```
κ = 2π l (2a₁−2a₂−3),
2a₁−2a₂−3 = −279μ(4+μ)/(32(12+31μ)) < 0.                 (1)
```

This checks the combination corresponding to (5.7), not just a
nonzero quartic. At `μ=10` one recovers `l=6` and `−1395/368`.
At zero mass the slope would vanish.

To pass to the true return, scale both canonical pairs by `√ε`
(old equals `√ε` times new), and divide the Hamiltonian by `ε`.
This keeps physical time. On fixed smaller complex neighborhoods
of the scaled radial circle of action one the remainder is
`O(ε^(3/2))` with any fixed number of derivatives. Use increasing
radial angle as time: on scaled energy one the radial action is
solved analytically since the radial derivative is `1+O(ε)`.
Minus that action generates the section equations, by implicit
differentiation. It differs from the integrable generator by
`O(ε^(3/2))`. On smaller vertical disks the return through `2π`
has the same error through its third derivatives, by finite-time
continuous dependence and Cauchy estimates. One may work in a
finite covering of the radial circle by angle charts. The reflection
makes the map odd. The section is identified with one at periapsis
by a local flow shift, respecting reflection.

Choose a complex coordinate `u` turning in the positive sense,
with scaled action `u ū` (the conjugate coordinate complexifies
independently). The integrable rotation has angle `α→2πω` at
the origin and derivative `ε(κ+O(ε))` in scaled action. Its
`u²ū` coefficient is therefore `i exp(iα) ε(κ+O(ε))`. By §2 the
limiting eigenvalues are distinct, so an eigenbasis change of size
`O(ε^(3/2))` from this diagonal basis suffices for the true linear
part; the two eigenvalues remain reciprocal by area preservation.
For the positive multiplier `ρ` and actual scaled cubic `c` we get

```
ρ → ρ₀=exp(2πiω),           c/ε → i ρ₀ κ ≠ 0.
```

There are no quadratic terms. An odd identity-linear conjugacy
can change this cubic only by a multiple of `ρ²ρ⁻¹−ρ=0`. A
linear conjugacy can be stripped off first. Thus the return cannot
be linearized through degree three. Undoing the scaling divides
the coefficient by `ε`. Fix any sufficiently small positive `e`
for this mass; no uniform choice as `μ↓0` is used.

## 5. Why the periods force all odd section jets

We detail the use of [R27 §§4–6](R27.md#6-all-odd-area-preserving-jets).
Each closed path gives an analytic germ fixing the reference launch,
by ordinary dependence along finitely many charts on the path.
Continuation of the launch Taylor map acts by right composition
with that germ. It preserves the isosceles locus, spin and energy,
commutes with orientation changes and local flow, and is symplectic
in the reduced coordinates by the Hamiltonian variational equation.
Restrict to fixed energy and project along the flow to a reflection
invariant radial section. The restricted form has kernel the flow
direction, so these are odd area-preserving maps. Vertical tangent
vectors require no first-order radial adjustment at the ellipse;
the two linear parts are precisely §3's shears up to common basis.
The fixed-duration period induces the return `P` of §4 because
projection adjusts time along the flow. The subgroup from §3 is
normalized by `P`: translation through one period shifts `j` by one.

At finite jet order these restrictions and projections are algebraic
in the jet entries (compose with fixed section and projection jets).
The homomorphism identities extend from words to Zariski closure.
Images and truncations are onto the corresponding closures by
closedness of algebraic group images. At order three the odd
area-preserving group is `SL₂ ⋉ V₄`, with `V_j` homogeneous
Hamiltonians of degree `j`: a cubic tangent correction is
divergence-free. The subgroup projects onto `SL₂`. Its translation
kernel is a vector subspace stable under `SL₂`, hence zero or all:
the diagonal torus separates monomials and the two shear derivatives
connect adjacent ones.

If zero, the subgroup is the graph of a cocycle (the bijective
projection has invertible differential in characteristic zero).
The affine action has a fixed point by averaging over `SU₂` and
using its Zariski density. After a cubic translation the subgroup
is linear, and so is its normalizer because `V₄` has no invariant
vectors. This would linearize `P` through degree three, contradicting
§4. Thus the entire quartic kernel occurs.

At each subsequent odd order `j−1` the kernel is `V_j`, by the same
divergence argument and realization by Hamiltonian flows. The
leading Lie bracket is Poisson up to sign. Bracketing `V₄` with
`V_j` gives all `V_{j+2}` by irreducibility and the nonzero bracket
of opposite pure powers. Higher terms cannot affect this degree;
even orders add nothing. Surjectivity on Lie algebras in characteristic
zero therefore gives the full odd group at every order and compatible
formal lifts of any finite list of section Lie jets to the full
spatial holonomy. This is the part for which the two pole loops
alone, without the period test, would be insufficient.

## 6. Transfer at a fixed mass

Here are the dependencies and quantifiers in applying R28. Use
`B` for the shorter field of §1, `F=B(Z(t,L))`, and `P_N/F` for
the Picard–Vessiot field of the monomial substitution matrix of
the order-`N` launch displacement. Write `𝔤_N` for its Lie algebra.

1. **Consequence of a formula.** [R28 §§2–5](R28.md#2-a-common-identity-for-the-mixture)
   do not need the reference orbit. Coefficient derivations extend
   the twelve independent launch partials over the countable axis
   and mass field, commute with time and act on the physical rows
   by the rational lifted recurrence. Gate parameters need not be
   killed. Transporting shifted arguments back gives fixed-size
   matrix blocks over the commutative launch jet ring, and scalar
   vertical fields on the joint launch and scalar jet algebra.
   The common extension with unchanged constants contains the
   needed particular solutions. The total Jacobian then recovers
   output jets. The two transverse spin rows and `y,…,T⁹y` give
   the local state minor by [R25 §§2–3](R25.md) for **every**
   positive mass choice and label; no rank is needed on the
   symmetric ellipse. The PV quotient and dimension comparison
   gives at every `N` a subalgebra of `𝔤_N` of codimension at
   most `m`, the fixed transcendence degree of the unshifted gate
   and implicit data over `F`, killing all R28 mixed words of one
   fixed width `r>max d_gate²`. Scalar fields kill the alternating
   four-adjoint terminal, and matrices kill the outer alternation.
2. **Transport of relations.** Use [R27 §§7–8](R27.md#7-recenter-without-embedding-special-groups-in-generic-ones)
   at this fixed `μ`. For a finite span of compatible lifts `X`
   from §5, continuation and differentiation of relations act on
   the reference flow by `δΦ_t(L₀+v)=(∂vΦ_t)X(v)`. They fix
   time, reference state and every earlier jet by §3. Displace
   `L₀` by `p=ηu` with `u` independent over the countable
   reference data and base field. The displaced coordinates are
   independent by highest degree in `η`. Match the original launch
   to these coordinates by an isomorphism from `ℂ` to the algebraic
   closure of `ℂ((η))` over the base field, choosing reciprocal
   expansions by independence of the three edge square classes
   ([R24 §4](R24.md#4-the-generic-newtonian-level)). Both fields
   have transcendence degree continuum. This transports time
   coefficients, not analytic functions. Extend the reference
   lifts separately by the ordinary inclusion of constants.
3. **Bounded loss.** `X(p)=0` costs at most twelve conditions.
   As in R27 §7, clear denominators of transported relations,
   split the finitely many constants over `ℂ((η))`, and apply
   the reference action at each `η` coefficient before restoring
   the scalar factors. Earlier rows stay fixed. The state variation
   vanishes and the displacement variation is `∂f(h) X(p+h)`;
   no order-`N+1` flow derivative survives. Hence the recentered
   jet acts in the transported `𝔤_N` by preservation of relations.
   Pull back the subalgebra in step 1 at cost at most `m` more.
   Normalize a basis by a full-rank minor of least valuation.
   Cramer's rule gives integral entries and reduction preserves
   rank. Reexpansion on each fixed lift reduces to its original
   jet. The multilinear identities therefore descend to a subspace
   of codimension at most `12+m` in any chosen finite section span
   (lift a basis). No mass displacement or specialization of a
   proposed formula occurs.
4. **Contradiction.** [R28 §6](R28.md#6-the-fixed-triple-and-the-full-section)
   uses only the full section conclusion. In canonical section
   coordinates its scalar terminal on `x^(a+2)`, `x^(b+2)`, `x^c p²`,
   `x^d p²`, `x^(f+1)p` is `16(a+2)(b+2)(a−b)(c−d)` times
   `x^(a+b+c+d+f+1)p`. With `(a,b,c,d,f)=(2s,4s,2s,4s,2s)`
   this is nonzero. The [mixed word](../ThreeBody/ScalarGate.lean)
   separates the outer permutations at every width and scale.
   Take `12+m+1` copies with successive index ranges disjoint
   and increasing, then `N` large enough for all final degrees.
   In the quotient by the killing subspace two successive tail
   spans coincide by dimension. Correct every input of that copy
   by later inputs into the subspace. The corrections have higher
   degree and cannot cancel the surviving leading coefficient.

This proves §1. The generic transfer uses a Lie identity at bounded
codimension; density of a special monodromy group alone would not
justify an assertion at other launches.

## 7. A shared witness and the rational-row conclusion

[`fast_rows`](../kam/Prediction.lean) takes the positive cap `1/3`
in the spatial five-torus construction. Thus **one rational** `μ`
in the proved interval, one cube, offset `b₀`, density `η>0`,
binary machine and polynomial work bound are fixed before depth.
For every sufficiently large `B` the selected `G_B` has at least
`η 2^(12B)` rows of the full mesh. Each gets certified predictions
at all rational `|T|≤2^(B−b₀)` and precisions `p` in polynomial
work in `B+bits(T)+p+1`, including failed trials.

The machine orders the masses as `(1,μ,μ)`. Permute labels and
change the relative coordinates by the corresponding invertible
integer linear map. This preserves independence and transports
all shorter jets by constant linear combinations, so §1 supplies
exactly (G) of [R28-grid](R28-grid.md#1-quantifiers-and-model)
in the **original** coordinates. There is no need to transform
the mesh. The proof is existential, not a numerical value of `μ`.

Assuming that same-mass (G) and the compiler, contact, properness
and projection steps of R28-grid, the fraction of these same `G_B` admitting a **regular
at zero** exact formula of charged size at most `s` is at most
`(s+1)^(9s²)/(η 2ᴮ)`. Outside fraction `η⁻¹ 2^−⌈B/2⌉` every such
formula has size greater than `√(B/(18(⌊log₂ B⌋+1)))`. This uses
the complete finite shorter closure, circuits and slot charge of
[R28-grid §3](R28-grid.md#3-size-and-differential-closure).
Generic exclusion does not directly apply to a single rational
row. The count excludes neither an unbounded format nor singular
formulas on those rows. It is not a runtime lower bound.

## 8. Formal boundary

[PlanetaryReturn](../ThreeBody/PlanetaryReturn.lean) and its
[contract](../scripts/contracts/PlanetaryReturn.lean) verify the
homological identities, frequency interval, small-order multiplier
test, shear Lie span given the two infinitesimal shears and Wronskian
bound, angle derivative given the action tangent, (1), and persistence
of the resonant coefficient given the two limits. The
[fast-row contract](../scripts/contracts/FormatRows.lean) checks
the slope and frequency inequalities at the actual machine witness.
Run `lake build`, `lake env lean Play.lean`,
`lake env lean -DwarningAsError=true scripts/contracts/PlanetaryReturn.lean`
and the [pre-push checks](../scripts/README.md#pre-push-regression-checks).

The Newtonian reduction, continuation, analytic limits, algebraic
group closure and the R25–R28 observation, differential Galois and
recentring arguments are on paper. The R28-grid format compiler,
contact theorem and geometric projection are also paper inputs.
The formula-size conclusion is not an end-to-end Lean theorem.
