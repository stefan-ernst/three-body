# R28-grid · How short can an exact formula be on a fast row?

[Version 1](https://github.com/stefan-ernst/three-body/blob/1302074e7e40d8c46ab2116f6d3472053f523877/research/R28-grid.md) · 20 December 2026 · TB-154 · [Register](../RESEARCH.md) ·
[Comparison](../PRIOR_WORK.md#tb-154--exact-formats-on-fast-rational-rows) ·
[Independent contract](../scripts/contracts/FormatRows.lean)

An algorithm can give a certified answer at every requested precision
without giving one short implicit formula for the entire time germ.
Can we separate these tasks on the **same rational inputs**? Generic
exclusion alone says nothing directly about even one rational launch.

**Conditional paper result.** Fix the masses, labeled body and real
unit axis. Assume same-mass `(G)` in §1 and the paper compiler,
properness, finite-contact and projection arguments below. Among any
positive fraction of the full grid, each fixed format regular at zero
succeeds on at most `O(2⁻ᴮ)` of
those rows. Even choosing the format separately at each launch, almost
all those rows require size `Ω(√(B/log B))` in the encoding below.
The exceptional fraction is exponentially small in `B`.

* For `(20/7,2/7,20/7)` the separation additionally assumes
  [R28](R28.md) and the physical family of [R16-lunar](R16-lunar.md), with polynomial bit
  work through `2^⌊B/5⌋`.
* For the **Lean-verified** fast grids through `2^(B−b₀)` we select
  masses `(1,μ,μ)`, `μ` rational, `0<μ<1/3`. The exact-formula
  conclusion requires the separate generic exclusion argument in
  [R28-planetary](R28-planetary.md) (TB-155).

## 1. Quantifiers and model

Set the gravitational constant to one. Use two position differences
from body zero and the corresponding velocity differences as `L`,
with the center of mass and its velocity zero. Fix an integer translate
`a+[0,1)¹²`. Write `N=2ᴮ` and let `G_B` be **any** subset of
`a+{0,1/N,…,(N−1)/N}¹²` with distinct bodies at launch and
`|G_B| ≥ η N¹²`, for fixed `η>0` and all sufficiently large `B`.
The target is the germ at physical time zero of `y=n·qⱼ`.

Use [R28 §1](R28.md#1-statement), restricted to ordinary analytic
data at zero. In a square rational implicit system the scalar
unknowns include the output and all arguments. In addition to time
and constants, inputs can include finitely many mixed derivatives
of shorter states `Z(bt,L)` including reciprocal distances,
`b ∈ ℚ`, `|b|<1`. No mass derivatives. Gates at argument `u` are
scalar solutions of `dv/du=R(u,v)` or invertible matrices satisfying
`dU/du=A(u)U`, with rational right sides in the indicated variables
(`A` depends only on `u`). All coefficients are time constants.
Require every division defined, initial matrices invertible and
the **total** implicit Jacobian invertible at zero, differentiating
the gates through their arguments. No simple-root condition is
imposed on an individual row in isolation.

**Hypothesis (G).** For the fixed masses, body and axis there is no
such representation at any real launch algebraically independent
over `ℚ(m₀,m₁,m₂,n)`. It suffices to assume this for the regular
subclass. All complex coefficients and initial choices may depend
arbitrarily on the launch; (G) is pointwise. Fixing them over an open
set would change the problem.

We prove, with `s` defined in §3,

```
#{L ∈ G_B : some format of size ≤ s gives y}     (s+1)^(9s²)
-------------------------------------------  ≤  ----------- .      (1)
                    |G_B|                           η 2ᴮ
```

## 2. Why a fixed format misses most rational launches

Fix the discrete syntax, rates and shorter inputs. Make each free
complex slot a variable, shared wherever used. Work over `ℂ` with
launch variables and **one common lift** `w_e² Q_e(L)=1`, where
`Q_e` is the squared length of edge `e` using the bilinear dot
product. Both the target and all shorter initializations use this
lift. Free gate data are ordinary initial values at the respective
initial arguments. We can allow independent germs even for repeated
uses of the same equation: a formula sharing solutions is covered
by this larger model.

Impose the initial defining equations and localize at all the required
nonzeros. At order `k>0` the coefficient of a scalar gate is
`R(u₀,v₀) u_k` plus lower-order data: take coefficient `k−1` of
`v′=R(u,v)u′` and divide by `k`. The matrix analogue has multiplier
`A(u₀)U₀`. Thus the new scalar unknowns are solved by exactly the
same total Jacobian at every order. The lifted Newtonian recurrence
and its shorter derivatives are rational too (§3). Local analytic
ODE existence and the analytic implicit function theorem realize
these coefficients. Equality at every order is closed in this
finite-type localization, hence defined by finitely many equations
by Noetherianity. This extends [R26 §8](R26.md#8-fixed-formats-and-the-kepler-control)
and [R27 §10](R27.md#10-scope-and-checks) to scalar gates.

**Which sheet?** By [Chevalley](https://stacks.math.columbia.edu/tag/054K)
the successful complex lifts form a constructible subset of the
lifted launch variety. The latter is irreducible of dimension twelve:
the three quadratics `r₁²,r₂²,(r₁−r₂)²` are nonassociate and
irreducible by rank three, so their square classes are independent
by unique factorization. Over the open where their product is nonzero
the multiquadratic coordinate algebra is free of rank eight and its
generic fiber is a field. See [R24 §4](R24.md#4-the-generic-newtonian-level).
If the successful **complex** projection downstairs were dense, the
successful lifts would therefore be dense upstairs and contain a
nonempty Zariski open. That open meets the positive real sheet at an
independent launch: take a nonempty principal open inside it and
avoid the zero of its defining function's nonzero field norm,
clearing denominators. One can choose real coordinates independent
even over the countable field enlarged by these finitely many
coefficients. This contradicts (G). Discarding all but positive signs
only *after* proving properness is safe; using positivity as a
complex algebraic condition would not be.

Consequently some nonzero polynomial of fixed degree `D₀` in the
twelve original coordinates vanishes at every success. By
Schwartz–Zippel on twelve sets of size `N` it vanishes at at most
`D₀ N¹¹` grid points. Division by `|G_B|` proves the fixed-format
claim without an effective contact theorem. The issue is now to
control `D₀` uniformly as the syntax grows.

## 3. Size and differential closure

Use a prefix-free binary description. For example encode a natural
by writing the length of its successor's binary expansion in unary
with a zero terminator, then the expansion. Use length-prefixed
lists, numbered operation tags, indices and signed reduced rational
rates (sign bit, absolute numerator and positive denominator).
Include the shorter derivative indices, gate dimensions and argument
references, scalar equations, arithmetic circuits, sharing and
initial constraints. Complex literals other than fixed problem data
can all be free numbered slots. No bit charge for the value of a
slot. Matrix products and entries of `A`, `R` and all arguments
use scalar arithmetic wires; powers must be built from operations.
Gate right sides use only their own allowed variables and constants.
Additional initial restrictions, if used, are arithmetic equations
or nonvanishings, not tests involving extra functions.

For definiteness let `s` be the **sum** of the code length, the
number of scalar arithmetic operations and initial tests, and the
number of scalar coordinates in the following expansion, plus 12.
Charge every coordinate, not just the ones read by the output.

1. Include `t`, the twelve constant launch coordinates, three initial
   reciprocals, the full evolving target state, and each free slot.
   The lifted state consists of 18 Cartesian entries and three
   reciprocals. Its polynomial field `P` has degree at most five:
   accelerations use a displacement times `w³`, and
   `w′=−w³ Δq·Δv` ([field](../ThreeBody/BlockArc.lean)).
2. For each distinct `b` keep the whole lifted state in the truncated
   algebra of `h₁,…,h₁₂,τ` with exponents from zero to the respective
   maxima requested at that rate. Charge **every** entry of this
   rectangle. These are the ordinary Taylor coefficients of
   `Z(bt+τ,L+h)`; multiplying by factorials and by `b^k` if the time
   derivative is taken after rescaling gives the requested readings.
   Evolution in `t` is `b P` in this algebra. Each coefficient is
   polynomial of degree at most five in the entries regardless of
   truncation order. This works also at `b=0`.
3. Keep all scalar unknowns and gate entries. For arithmetic use
   addition, subtraction, multiplication and inverse, one coordinate
   and defining equation per wire, including the gate slopes
   `R` and `AU`. Keep initial-only wires separately. Include one
   inverse witness for each additional nonzero test, including
   matrix determinants and the total determinant in §4.

Initialization of the rectangles requires no new derivatives as
variables. At `τ=0` the centered state is linear in `L+h`; solve
`w(h)² Q_e(L+h)=1` coefficientwise with the prescribed constant
`w_e`. Each new coefficient has multiplier `2w_e Q_e(L)≠0`.
These equations have degree at most four. At the next `τ` level
impose `(k+1)Z_{k+1}=[τ^k]P(Z)` including all retained `h`
coefficients. These are degree at most five, triangular in `k`.
The zero displacement and target initial equations share exactly
the same centered state and reciprocal constants. Ordinary analytic
dependence and uniqueness give precisely these truncated samples.

Thus the ambient dimension is at most `s`. Pad with stationary zero
coordinates to dimension `s` for any larger budget. There are at
most `2^s` codes of size at most `s` by prefix-freeness. The encoding
charges derivative closure even when the requested multi-index has
a very short description. No bound in terms of that shorter code
length alone is inferred.

## 4. A nonsingular polynomial contact problem

Before clearing denominators let `X` contain the base coordinates
of items 1–2, with `t′=1`, constants stationary, `X′=V(X)` of
degree at most five. Let `W` contain scalar unknowns and dynamic
arithmetic wires, and `g` the gate entries. Implicit rows and wire
equations `E(X,W,g)=0` are quadratic at worst; an inverse uses
`ab−1=0`. The gate chain rule gives `g′=S W′`, where each row of
`S` selects the gate's scalar argument and multiplies by the
corresponding slope wire. In particular the slope is **not** frozen
as a parameter. Differentiate the rows to obtain

```
J W′ = −E_X V,       J = E_W + E_g S,       Δ = det J.
```

Arguments are named scalar unknowns. Eliminating the wire variations
in circuit order uses triangular pivots `1` or a nonzero inverse
denominator. It leaves precisely the original total Jacobian:
each gate variation contributes its current slope times its argument
variation. Thus `Δ≠0` is equivalent on the defined locus to the
required regularity. This avoids expanding repeated squarings into
high-degree polynomials.

At launch impose `t=0`, all initial and wire equations, ordinary
gate arguments and nonzero divisors, and `dΔ=1`. Impose invertibility
of each initial fundamental matrix by the same determinant-inverse
test. Other nonvanishings use their own inverse witnesses. Initial-only
variables, including `d`, are stationary; their equations are tested
**only at launch**. On `Δ≠0` use a new local parameter with field

```
Ẋ = Δ V,      Ẇ = −adj(J) E_X V,      ġ = S Ẇ .
```

This polynomial field preserves `E` by the adjugate identity.
Since `ṫ=Δ≠0` initially, the trajectory is nonsingular and the
parameter change preserves order of vanishing. In physical time the
gate equations are exactly the chain rules. Even at a stationary
argument they give the composition with the ordinary gate solution
by local uniqueness. Conversely every admitted germ with its wires
solves the cleared system after the same reparametrization. No extra
solution at a pole or on `Δ=0` is counted.

For `r=dim W≤s`, entries of `J` have degree at most two,
`deg Δ≤2r`, and `deg(E_X V)≤6`. The three field blocks have degrees
at most `2r+5, 2(r−1)+6, 2(r−1)+7` respectively. All are at most
`s²`; so are the initial polynomials, including `dΔ−1`. The output
discrepancy `P₀` is linear. Thus this is a
[`Problem s`](../ThreeBody/FormatContact.lean). In particular its
all-jet image is proper by §2, including over complex launches.

## 5. Finite contact and projection

Write `P_{k+1}=V_c P_k` for Lie differentiation by the cleared
field. A first nonzero evaluation at index `k` gives exactly finite
order `k`. [Binyamini (1), Corollary 1](https://arxiv.org/pdf/1406.1858#page=4)
uses upper bounds on degrees; take `n=s`, `d=s≥n−1`, `δ=s²`.
At the nonsingular point,

```
k ≤ 2^(s+1) (s+(s−1)(s²−1))^s ≤ K := 2^(s+1) (s+s·s²)^s .
```

Therefore equality as a germ is equivalent to vanishing through
index `K` **inclusive**, at one common initial point. No bound on
infinite contact was applied. The derivative degrees are at most
`s+k s²`, so all initial and contact equations have degree at most
`D=(s+1)^(8s)`. No new coordinate is introduced per derivative.

Here is the elimination estimate used in Lean. For equations of
degree at most `D≥1` in `ℂ^s` with a nondense coordinate projection
to `ℂ¹²`, one nonzero polynomial of degree at most `D^s` vanishes
on that image.

* Start with affine space. On each irreducible component not already
  contained in the common zero set, cut by one defining polynomial
  not identically zero there. Keep the irreducible components of
  the cut. Dimension drops, and their total degree is at most `D`
  times the previous degree by projective Bézout applied to the
  closure and homogenized hypersurface (discard pieces at infinity;
  see [Helfgott, Lemma 2.4](https://arxiv.org/pdf/0807.2027)).
  A failed constant test discards the component. Each branch has at
  most `s` nonempty cuts. The sum of leaf degrees is at most `D^s`,
  independently of the number of tests.
* For a nonempty leaf choose a maximal algebraically independent
  subset of the twelve projected coordinates, say `l<12`, and one
  more. Their image closure in `ℂ^(l+1)` is an irreducible
  hypersurface. Its degree is at most the leaf degree: a general
  affine line meets it in that many distinct points, all in the
  constructible image since it contains a dense open. Pulling the
  line back imposes only linear equations on the leaf. Each of the
  finitely many image points needs at least one irreducible component
  of this intersection, whose summed degrees cannot exceed the leaf
  degree by the same linear cuts. This also covers `l=0`.
* Pull each hypersurface equation back to the twelve variables and
  multiply. The product is nonzero; the empty product is one.

Finally multiply over all discrete templates. Their union is covered
by one nonzero polynomial of degree at most
`2^s D^s ≤ (s+1)^(9s²)` for `s≥1`. Smaller-than-minimum budgets
have no templates. Applying §2's grid count proves (1).

## 6. The same fast rows

For `B≥1` take

```
s_B = floor √(B / (18 (⌊log₂ B⌋+1))).
```

Since `s_B+1≤2^(⌊log₂ B⌋+1)`, the degree budget is at most
`2^⌊B/2⌋`. Outside relative fraction `η⁻¹ 2^−⌈B/2⌉` of `G_B`,
every representation has size at least `s_B+1`, strictly greater
than the unrounded square root. This is a per-depth count, not an
assertion that any particular rational row lacks a formula of
unbounded size. The freedom to choose slots separately is inside
each projection, before taking the union.

For the planetary version, [`fast_rows`](../kam/Prediction.lean)
uses the positive cap `1/3` in the five-torus selection. It fixes
`μ,a,b₀,η`, a binary machine and a polynomial before depth, then
chooses `G_B` **before** any polynomial or template tests. On each
row it gives the centered solution on the whole signed interval
and certified predictions for all rational `|T|≤2^(B−b₀)` and
precisions `p` in polynomial work in `B+bits(T)+p+1`, including
failed trials. A result for `(μ,1,μ)` transfers by permuting the
body label and invertibly changing the relative coordinates, which
preserves independence and transports shorter derivatives. We
count on the original grid. Assume (G) at that selected mass via the
paper argument of [R28-planetary §7](R28-planetary.md#7-a-shared-witness-and-the-rational-row-conclusion)
(TB-155). The machine theorem alone does not give (G).

For the lunar version choose exactly the first triple of R28 §1
in [R16-lunar's statement](R16-lunar.md). The coordinates and
centering agree, and its positive fraction at every sufficiently
fine depth is all the counting argument needs. Hence (1) applies
there with no new mass hypothesis, at the lunar prediction horizon.
This assumes both the physical lunar family and R28's generic
exclusion. It does not transfer that particular
triple to the longer verified horizon.

The lower bound is on regular **exact time germs**. It is neither
a bit-work lower bound nor a bound for a single approximate answer,
singular Laurent formats, or general nonlinear coupled ODE gates.
[R16-cell-degree](R16-cell-degree.md) instead varies launch at one
date and bounds polynomial degree at fixed error.

## 7. Formal scope and checks

[FormatContact](../ThreeBody/FormatContact.lean) checks Lie degree,
the finite test assuming `Contact`, the exceptional product assuming
`Eliminate` and properness, and the integer threshold inequalities.
[FormatGrid](../ThreeBody/FormatGrid.lean) uses Mathlib's dependent
Schwartz–Zippel bound on the actual translated axes; the fixed
polynomial count is unconditional. The [contract](../scripts/contracts/FormatRows.lean)
independently uses iterated derivations, states both estimates,
and requires the charged machine and exceptional fraction on the
same rows. It is part of the KAM pre-push suite.

The format compiler, analytic equivalence, generic exclusion to
properness, Binyamini estimate and geometric elimination are on
paper. Lean does not infer (G) from the polynomial count. Run
`lake build`, `lake env lean Play.lean`,
`lake -f lakefile.kam.toml build Prediction` and
`python3 scripts/audit_lean.py --lakefile lakefile.kam.toml --root kam --claims kam`.
