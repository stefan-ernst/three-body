# R20d-mirror · Measuring vertical instability at a reversing phase

Version 1 · 21 December 2026 · TB-179 · [Register](../RESEARCH.md) ·
[Comparison](../PRIOR_WORK.md#tb-179--a-curvature-test-on-a-bounded-variation)

**Question.** In [R20d-window](R20d-window.md) a jump of two disk
sections detects instability. Its magnitude can be arbitrarily small
even inside a gap. Does the Newtonian reversal give a quantity of
known magnitude, and does it force the surviving couplings to vanish?

**Result on paper.** Use the same matched equal-mass eight, external
inputs, planar nonperiodic tori, fixed Diophantine long base and two
good endpoint angles as in R20d-window §§1–3. For sufficiently large
recurrent `N` there are four reversing phases on each section torus.
In a frame adapted to the reversal, take **any one** of them, `x_*`.
Let `m` be the boundary solution there from R20d-window (2). Define

```
H(w) = Log((1+w)/(1−w)),                         |w|<1,
c_n = (1/(2πi)) ∮_{|z|=1} exp(−iπ n z) H(m(x_*,z)) dz,    n∈ℤ.
```

The contour is positive and the logarithm is principal. For the
open uniformly hyperbolic set `G` in normalized spin `−1<z<1`,

```
                     length_z(G) = 2 Σ_n |c_n|².                   (1)
```

There is a two-sided truncation estimate (§5) and, subject to a
spacing test, a way to isolate one arithmetic label (§6). The four
phases separate labels by parity. The short return and reversal
relations allow a nonzero coupling at **every** surviving label
in the abstract matrix problem (§7). Thus those relations alone
cannot prove that the right hand side vanishes for Newtonian motion.

The phase selection is at readout. Computing `m` still uses the
phase-dependent short return and the planar embedding. We have not
certified a positive value of (1) or proved that it vanishes.

## 1. Time reversal at positive spin

At the isosceles time `s₀` of [Maissouradze (5)](https://arxiv.org/pdf/2612.29181)
the reference solution satisfies

```
q(s₀−t) = P L q(s₀+t).
```

Here `P` swaps the equal partners and `L` reflects the plane in
the axis of the remaining body. Extend `L` to fix the normal.
Apply `P L` to position and `−P L` to velocity. This involution is
anti-symplectic, reverses the flight and preserves the axial angular
momentum: the angular momentum transforms by `−det(L)L=L`.
Compare [Chenciner–Féjoz–Montgomery §§3–4](https://www.ceremade.dauphine.fr/~fejoz/Articles/rotatingEights.pdf).
The sixth-circuit symmetry *without* time reversal would change
the spin.

Use the same section as in [R16-tilt §3](R16-tilt.md). If its marked
time is `t₀`, correct the reversed image by a flight near
`2(t₀−s₀)` back to the section. The germ `D` fixes the marked state.
It is anti-symplectic on the energy section since the variable-time
terms pair with `dH=0`. It respects reduction by axial rotations
(conjugating them to their inverses) and commutes with reflection
in the orbit plane. With `Q` the inverse-permuted third return of
[R20d-gap §1](R20d-gap.md#1-the-shorter-return-really-acts-on-the-same-torus),

```
D² = Id,                 D Q D = Q⁻¹ .
```

Indeed `P` conjugates the three-cycle to its inverse. Reversing
the flights cancels the two reference corrections, and uniqueness
of the hit near the combined time gives both identities for the
corrected germs. This uses symmetry of the equations, not an
assumption that individual perturbed trajectories are choreographies.

### Why the same nonperiodic torus is preserved

Apply the same scaled coordinate changes to `D` as to `Q`.
On the planar pole at zero scaled radius its fast linear map
conjugates the full fast rotation to its inverse. Simplicity of the
two elliptic pairs preserves each eigenplane; there it is complex
antilinear and anti-symplectic, hence a reflection. On the action
annulus the limit fixes actions and sends angles to `c₀−x`. This
follows by scaling the analytic germ: terms in spin are of weight
two, whereas fast variables have weight one. On body momentum
the limiting transformation is the constant reflection `L` in
the reference axes by angular momentum equivariance.

The exact fast torus `K` is a Lagrangian graph near constant
actions. Its image by `D` is again a graph by the limiting action
just described. These graphs have the same periods of the action
primitive. In fact `D*λ+λ` is exact on the fast ball for the
symmetric primitive `λ`, and the map of angles between the two
graphs has degree matrix `−Id`. The two minus signs cancel. The
argument on the ball is legitimate before the polar substitution;
the germ and all the finite normalizations extend there. The
difference of graph forms is therefore exact and its primitive
has a critical point. The graphs intersect. Both are minimal under
`Q^M`, `M=3N`, since `D` changes that map to its inverse. Hence
they coincide.

In torus coordinates `D` conjugates translation by `α` to `−α`.
Adding the identity to its angle map gives an invariant torus-valued
function, so `D:x↦c−x`. The shift is near `c₀` and analytic in
spin: read it at zero using the analytic inverse of the angular
parametrization of the graph. Recenter by `c/2`, taking one local
lift. On a slightly smaller spin disk and phase strip this is
admissible since the shift tends uniformly to a real constant.
The short translation `ζ` is unchanged. The four fixed phases are
now `x_δ=δ/2`, `δ∈{0,1}²`. These are section phases modulo axial
rotation, not four periodic orbits.

## 2. Straightening the odd reflection without losing the small error

Use the endpoint-corrected frame of [R20d-window §1](R20d-window.md).
Write `A_x` for the short odd map, `H_x` for the odd derivative of
`D` from phase `x` to `−x`, and `R=Rot θ(z)`. The odd plane is
invariant by reflection symmetry, and the sphere area density is
the same at the initial and final pole. Thus

```
det H_x = −1,       H_x H_{−x} = Id,
A_x H_{−x} = H_{−x−ζ} A_{−x−ζ}⁻¹,
A_x = R + W O(ε/M),         W=1−z²,     ε=ρ^32.
```

The identities hold first for real data, then analytically. The
limiting odd reflection in rotation units is a constant orthogonal
reflection: in the reference axes the reflection preserves one
horizontal axis and negates the other, and the leading top scaling
is diagonal. Equivalently it reverses the noncentral limiting long
rotation and has determinant `−1`. The scaled chart and near-identity
gauges converge with derivatives on smaller domains. Choose a fixed
rotation of axes so `H_x→S=diag(1,−1)`.

Use the frame `U_x=(Id+H_{−x} S)/2`, uniformly close to identity.
The important point is its **transported** error:

```
H_x U_x = U_{−x} S,
2(A_x U_x − U_{x+ζ} R)
  = A_x − R + H_{−x−ζ} (A_{−x−ζ}⁻¹ − R⁻¹) S.                  (2)
```

This follows by multiplication using `S R=R⁻¹ S`. Thus the error
is `W O(ε/M)` even if `H_x−S` is much larger. The determinants
of `U_x,U_{−x}` agree, and those of `U_x,U_{x+ζ}` differ by
`W O(ε/M)` by (2) and determinant one of `A_x,R`. Dividing each
frame by the analytic square root of its determinant near one
therefore preserves both conclusions. In the new frame, again
denoted by `A`, we have

```
A_{−x−ζ} = S A_x⁻¹ S,        A_x = R + W O(ε/M).
```

The endpoints are still exact rotations. In particular all the
estimates, disk contraction and monotonicity of R20d-window apply
in this frame. No large derivative of a changing frame was simply
discarded. The phase and frame changes have degree zero relative
to the original coordinates and preserve the gap labels.

## 3. Passing from almost every phase to a reversing phase

Use the ratio `(v₁+i v₂)/(v₁−i v₂)` as in R20d-window. Real lines
give the unit circle. On real lines `S` acts by conjugation. Write
`m⁺,m⁻` for the invariant disk sections on the upper and lower
spin half disks. On the open semicircles they agree with the single
boundary solution `m`, which satisfies `‖m‖_h≤R₀<1` with
`R₀=2η/s` in the notation of R20d-window §2.

On a real open gap the boundary traces of `m⁺,m⁻` are the unstable
and stable lines `w_u,w_s`, respectively, **at every phase**. To
see this, on a compact subinterval of a gap extend the transverse
invariant line pair continuously to nearby complex parameters. A
long enough forward projective iterate strictly contracts a fixed
tube about the unstable line into itself, by the uniform ratio of
stable to unstable expansion in the two line coordinates. The tubes
and contraction persist under small complex perturbations. The
pullbacks starting from ratio zero enter this tube uniformly at
the real parameter, since zero stays separated from the unit
stable line. The same fixed finite entry works nearby. Thus in the
upper half their limit is both the continued attracting section
and `m⁺`. For the inverse in the lower half the roles exchange.
The line argument only uses local lifts.

Outside `G`, [Avila–Krikorian Prop 2.12 and Lemma 2.6](https://arxiv.org/pdf/1310.0703)
give agreement of the two traces almost everywhere in **spin and
phase**, with the hypotheses checked in R20d-window §3. We cannot
specialize that statement to `x_δ`. Instead, for `0<a<1` put
`H_a(w)=H(a w)`. This is holomorphic and bounded on a neighbourhood
of the closed ratio disk. For any entire `f`, the two half-disk
contours give, for almost every phase,

```
(1/(2πi)) ∮ f(z) H_a(m(x,z)) dz
    = (1/(2πi)) ∫_G f(r) [H_a(w_s(x,r)) − H_a(w_u(x,r))] dr.    (3)
```

The orientation is lower trace minus upper. Use bounded convergence
on lines approaching the diameter, then Fubini and the trace
agreement. The left side is continuous in phase by the boundary
Fourier norm. The right side is continuous by continuity of both
lines on each open gap and the uniform bound for fixed `a`.
Since Haar measure has full support, (3) holds at **every** phase.

At `x_δ` reversal exchanges forward and backward decay, so
`w_s=conj(w_u)≠w_u`. Thus neither is `±1`. Their transformed values
under `H_a` are conjugates, with imaginary parts between `−π/2`
and `π/2`. Their difference stays bounded by `π` even as `a↑1`.
For `|w|=1`, `w≠±1`,

```
(1+w)/(1−w) = 2 i Im(w) / |1−w|²,
[H(conj w) − H(w)]/(πi) = −sign(Im w).
```

Consequently the limit in (3) exists by dominated convergence on
the right and uniform convergence on the left. This is the step
where phase selection matters. There is no need for integrability
of an unregularized logarithm at exceptional stable phases.
Compare the logarithmic boundary argument for reflectionless
Herglotz functions in [Poltoratski–Remling §2](https://arxiv.org/pdf/0805.4439).

## 4. Signed indicator and label parity

Set `σ_δ(r)=−sign Im(w_u(x_δ,r))` on `G` and zero elsewhere.
This is constant `±1` on each component by distinctness of the
two lines. Equation (3) now reads

```
(1/(2πi)) ∮ f(z) H(m(x_δ,z)) dz = ½ ∫_{−1}^1 f(r) σ_δ(r) dr.    (4)
```

With `f(z)=exp(−iπ n z)` these are exactly the Fourier coefficients
on the period-two interval with probability normalization. Since
`|σ_δ|²=1_G`, Parseval proves (1). In particular a zero mean
need not mean an empty unstable set. Equivalently one may use
`f(z)=exp(−iπ n z) √(ρ u'(z))` for **physical spin length**,
choosing the positive branch on the real interval. The near-affine
inverse chart has derivative uniformly close to a positive constant
on the disk, so this weight is holomorphic there with slack; (3)
only requires that much analyticity.

For an open gap of short line degree `k∈ℤ²`, lift the unstable
line to `v(x)` in half-turns on the universal cover. Its disk
coordinate is `exp(2πi v(x))`. The stable angle is `−v(−x)`
modulo integers, so `v(x)+v(−x)` never meets an integer. It lies
in some fixed `(j,j+1)` by connectedness. At `x=δ/2` this gives

```
j < 2v(x) − k·δ < j+1,           σ_δ = (−1)^(k·δ) σ_0 .
```

Thus for `p∈{0,1}²`, the four-term combination
`¼ Σ_δ (−1)^(p·δ) c_{δ,n}` is the coefficient of `σ_0` restricted
to gaps with `k≡p mod 2`, by character orthogonality. Substituting
these coefficients in (1) measures exactly the combined length of
that parity class. The origin depends on the chosen lift of the
recentered torus; changing it only permutes the four samples.

## 5. Two-sided error

Take the unweighted coefficients from one phase. For `D≥1` set
`P_D=2 Σ_{|n|≤D} |c_n|²`. Split `σ` into the intervals with
`|k|₁≤L` and the rest, with respective Fourier coefficients `a_n`
and `b_n`. The first group has at most `J=(2L+1)²` intervals by
monotonicity and the short sweep in [R20d-gap](R20d-gap.md).
The remaining length `τ_L` obeys

```
τ_L ≤ C ρ^24 (1+L) exp(−c L)
```

by R20d-gap §5, since `u'` is bounded below. For `n≠0` integration
on one interval costs at most `1/(π|n|)`, hence
`Σ_{|n|>D}|a_n|²≤2J²/(π² D)`. Also `2Σ_n |b_n|²=τ_L`.
Use `|a+b|²≤2|a|²+2|b|²` on the missing harmonics:

```
P_D ≤ length_z(G) ≤ P_D + Δ,          Δ=8J²/(π² D) + 2τ_L.       (5)
```

The same estimates hold after the parity restriction. Taking `L`
proportional to `log(2+D)` with a sufficiently large factor sends
the error to zero. This gives convergent upper and lower bounds
given the analytic constants; the asymptotic constants in the
Newtonian family have not been numerically enclosed.

The coefficient errors matter. If the boundary solve is known to
sup error `e` and both exact and approximate sections have modulus
at most `r₀<1`, an error allowance for `c_n` is

```
exp(π|n|) · 2e/(1−r₀²)
```

plus contour readout error, by the derivative of `H` on the disk.
Use the contraction and phase cutoff of R20d-window §5 for `e`.
For evaluation by finite residues, truncate `H(w)=2Σ_{j≥0} w^(2j+1)/(2j+1)`
after `B` terms; the extra pointwise error is at most
`2r₀^(2B+1)/((2B+1)(1−r₀²))` before the contour weight. The
finite Fourier iterates are meromorphic on the spin disk with
finitely many possible poles. This polynomial substitution avoids
logarithm branch choices inside the contour. With certified errors
`e_n` on approximations `ĉ_n`, use `max(0,|ĉ_n|−e_n)` for the
lower sum and `|ĉ_n|+e_n` for the upper sum. The exponential cost
of the spin weights precludes inferring a fast algorithm from (5).

## 6. Isolating a particular opening

Let `y(z)` be the lifted long line rotation in half-turns. The
short displacement bound, summed in the rotation number, gives
`|y(z)−b(z)/π|≤E` with `E=O(ρ^32)`; `b` is the affine long angle
from R20d-window §1. For a surviving label `|k|₁≤L`, let `y_k`
be its lift `k·α mod 1` in the sweep. Define

```
I_k = {z∈[−1,1] : |b(z)/π−y_k|≤E}.
```

If `2E<γ(2L)^(−τ)` for the base divisors and `L≥1`, these intervals
are pairwise disjoint for the low labels. Each contains its whole
gap, if any. This assertion uses the long label spacing, not a
claim that a model resonance is the actual gap center.

Write `p_D(z)=Σ_{|n|≤D} c_n exp(iπ n z)`. The squared `L²(dz)`
error of `p_D` is at most `Δ`. There is only one sign on the
target interval's own gap and at most `τ_L` length of other gaps
inside `I_k`. Thus the length `ℓ_k` of the specified gap satisfies

```
| ℓ_k − |∫_{I_k} p_D(z) dz| | ≤ τ_L + √(|I_k| Δ).              (6)
```

Add `|I_k| Σ_{|n|≤D} e_n` for inexact coefficients. The integral
is a finite sum of elementary interval integrals. A strictly
positive lower endpoint now proves opening **at that label**.
The spacing test limits `L` at fixed `E`; increasing `D` alone
does not remove the contamination by higher labels.

## 7. What symmetry actually forces

In the complex disk basis let `b_x` denote the full upper-right
entry of the short matrix (including the endpoint factor). On
real data reversal gives `b_{−x−ζ}=−conj b_x`, since `S` exchanges
the disk coordinates. Thus `exp(−iπ k·ζ) b_k` is purely imaginary.
At the model pole `θ=π k·ζ mod π` the quotient `b_k/exp(iθ)` is
purely imaginary, so the first residue in R20d-window §4 for
`n=0` is real. This removes one real component, not both.

To test the logical force of these identities alone fix any
surviving `k`. In the disk basis take

```
g = a (1−z²),        b_x = i g exp(2πi k·(x+ζ/2)),
A_x = [ √(1+g²) exp(iθ)       b_x
        conj b_x              √(1+g²) exp(−iθ) ] .
```

Here `a` is a small real constant and the conjugate entry extends
by reflection from real data. This has determinant one, exact
endpoints and the displayed reversal. For fixed `k` take `|a|`
arbitrarily small to meet the same strip and monotonicity bounds.
In the projective frame `diag(exp(iπ k·x),exp(−iπ k·x))` the
matrix is constant in `x`, with trace
`2√(1+g²) cos(θ−π k·ζ)`. At the interior model resonance the
absolute trace exceeds two for every nonzero `a`. This example
tests only the short-map symmetries. It is not a Newtonian orbit
or evidence that a particular Newtonian coefficient is nonzero.

**Checks and open step.** [Lean](../ThreeBody/TidalMirror.lean)
and the [independent contract](../scripts/contracts/TidalTilt.lean)
check the averaging identities, Cayley and log jump, lifted parity
sign, Parseval with the actual Lebesgue measure of the indicated
set, and the two-tail inequality under explicit hypotheses. The
germ, torus action, analytic continuation, boundary identification,
label isolation and application to Newtonian dynamics are on paper.
The unresolved step is to separate a true coefficient or prove
additional cancellations from the actual force law. The symmetry
calculation explains why a reversal argument alone cannot do this.
