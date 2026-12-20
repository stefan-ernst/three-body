# R17-cell · Fit the frequencies before taking the phases

Version 1.1 · 20 December 2026 · TB-173 · [Comparison](../PRIOR_WORK.md#tb-173--one-spectrum-for-a-whole-launch-cell)
· [Lean estimates](../ThreeBody/CellSpectrum.lean) · [Independent checks](../scripts/contracts/Spectrum.lean)

At date `N²` a polynomial in launch alone needs degree `Ω(N)` on
the cells below. Yet on the **same cells**, five polynomials of
**constant degree** suffice for the angular rates of a convergent
state formula. Its coefficients are learned before the launch
address, date or precision is known. This is conditional on the paper
normal form, label recovery, seed search and cost argument in §§3–6.

The key is to interpolate neither long flights nor sorted spectra.
Measure five strong lines at the same five window centers across
the cell. Solve for five basic rates, then use their integer
combinations to measure the *amplitudes* of all the other lines,
even at a zero. Check the force equation
with the five phases free. For the inverse frame one must be more
careful: start the pairing at the actual zero phase and transport
its error, not its individual factors.

## 1. Statement and format

Use `G=1`, masses `(1,μ,μ)` and the twelve relative launch coordinates
of [R16-cell-degree](R16-cell-degree.md). Let `N=2^B`, `H=N²`.
There are a fixed positive rational `μ`, an integer translate of the
unit cube, a constant `η₀>0`, one algorithm and polynomial bounds
such that at every sufficiently large `B` at least `η₀ N^12` distinct
closed mesh cells in that cube have **all** the following properties.
Write the launch as `x=x₀+u/N`, `u∈[0,1]^12`, with `x₀` the lower
corner. Reconstruct the zero-center, zero-total-momentum solution.

1. Given only the masses, `B` and `x₀`, the search produces and
   verifies one rational record in `poly(B+1)` bit work and space,
   including all failed trials. It certifies ordinary motion for
   every real `u` through every real `|t|≤H`. There are uniform
   confinement and positive separation bounds on these cells.
2. The record has five real rational-coefficient polynomials `Ω(u)`
   and a Laurent polynomial in five unit phases with polynomial
   amplitudes in `u`. Their offset degrees are bounded independently
   of `B`; the integer phase labels are `O(B)` in norm. This is the
   **seed**, not the exact solution. [R17c §§2–3](R17c.md#2-a-finite-test-using-the-force)
   gives one correction series with uniform truncation error on
   the whole cell and interval. Its terms use bounded sums of those
   same labels, polynomial time factors and primitives from zero.
   A common truncated arithmetic program through precision `p` can
   be prepared in `poly(B+p+1)` work and space.
3. For rational `u,T`, `|T|≤H`, joint Euclidean error `≤2⁻ᵖ` in
   all 18 positions and velocities costs
   `poly(B+p+bits(u)+bits(T)+1)` bit operations including readout.
   Readout may specialize the arithmetic and branch on **exact**
   zero rational rates. It needs no new fit, time mesh, acceptance
   test, orbit data or advice. Real addresses given by dyadic oracles
   also suffice by rounding **before** specialization (§5).
   No polynomial-amplitude claim is made
   for the fully integrated high orders across a resonance.
4. For one fixed centered position component and fixed small error,
   at either `T=±N²` every polynomial in launch fitting the cell
   has degree at least `cN−1` for a common `c>0`. Even the interior
   arc of TB-159 suffices. This bounds that representation, not the
   cost of a single query.

Acceptance is sound outside the selected family too. There is no
promise of rapid success there. The addresses and the extra scale
input `B` are part of this **cell** problem. In particular the
result is not an all-time guarantee for one rational corner.

## 2. A finite check independent of the address

Use a fixed rational invertible map `C` from relative coordinates to
canonical Jacobi variables. Write `z(u)=C(x₀+u/N)`. Use angular
phases, and let `Y(u,φ), W(u,φ)` denote the candidate 12-state and
three reciprocal lengths. Use Gaussian rational coefficients, with
opposite Fourier labels conjugate, and real `Ω`. Set

```
y=Y(u,tΩ(u)),       w=W(u,tΩ(u)),
P=N (∂ᵤY + t ∂φY DΩ) C⁻¹,          Q=P^♯.
```

Here `♯` is the symplectic adjoint in the canonical coordinates,
using transpose, and the arguments of the derivatives are `(u,φ)`
before `φ=tΩ(u)` is substituted. Thus `P` differentiates in the
physical canonical launch, *including* the change in frequency.
The time derivative on formal polynomials is
`L=∂ₜ+Ω·∂φ`. Build `F_W(Y)` and `A` exactly as in R17c §2:
in the Jacobian replace the reciprocals **after** taking the physical
derivative. In particular each edge derivative is
`W³ Id−3W⁵ X Xᵀ` for the linear edge `X` of `Y`. This is a symmetric
potential block, so `A^♯=−A`.

Collect by `(u monomial, time degree j, integer label k)` after
each polynomial operation. Define `|·|_*` as the sum over entries
and coefficients of `(|Re c|+|Im c|) H^j`. It bounds the Euclidean
or operator norm on the entire real cell, all phases and `|t|≤H`
([gate](../ThreeBody/CellSpectrum.lean)). It is submultiplicative
for products and contractions. For initial tests substitute `t=0`
**and** `φ=0`, collecting again, before taking the norm `|·|₀`.

Use `n=2B` (`B≥1`), and R17c's constants

```
R=N⁻⁶⁰,   M=N²⁰,   δ=η=N⁻²⁰⁰,   ε=N⁻⁸⁰,   d=1/128.
```

Check positivity of each initial `W` by a positive constant term
larger than the absolute sum of nonconstant coefficients. Bound
the linear edge and force maps, `|X|_*` and `|W|_*` by a common
rational `K≥1`. Check

```
|z−Y|₀ ≤ δ/2,                |Id−QP|₀ ≤ δ,
|W² X·X−1|_* ≤ R²           (each edge),
|F_W(Y)−LY|_* ≤ η,            |P|_*, |Q|_* ≤ M,
|LP−AP|_*, |LQ+QA|_* ≤ ε.
```

Finally check `b=δ+2MεH ≤ 1/2`, `2M²b ≤ d`, `26K⁴R≤1/2` and
R17c (3), i.e. with `D₀=η+10⁶K¹⁴R²`,

```
2 [4dR + M (Mδ + H (4εR + M D₀))] ≤ R/4.
```

These are rational tests; no universal real decision oracle is used.

**Why the inverse test follows.** On each actual phase line,
`(QP)'=(Q'+QA)P+Q(P'−AP)`. Integration in either direction costs
at most `2MεH`; for negative time use positive elapsed time and
change the sign of the generator. Thus `‖Id−QP‖≤b`. For every
vector `v`, `‖v‖≤2M‖Pv‖`, so the square matrix `P` is onto. Write
`x=Pv` and use `(Id−PQ)x=P(Id−QP)v` to get the required
`‖Id−PQ‖≤2M²b`. See [pairing and reverse](../ThreeBody/CellSpectrum.lean).
This argument never assumes that arbitrary formal phase shifts
are symplectic physical maps.

All the **inequalities** of R17c §2 now hold separately at every
address, with the same constants. Its proof uses no rationality
for existence: the complex correction operator maps the `4R` ball
into the `R/4` ball for `|ζ|≤2`, and contracts at one on the `R`
ball. The reciprocal residual and initial signs select the positive
branch throughout. Cancelling `P` in the fixed point equation gives
the true initial condition and Newtonian field. Consequently the
corrected state exists on the whole interval and is ordinary.
The error after orders `<m` is `≤3R 2⁻ᵐ` in canonical coordinates,
uniformly in `u,t`. The earlier energy-integral *implementation* of
the inequalities is unnecessary.

## 3. Why small formal defects exist

Fix one ordinary embedded analytic Diophantine physical five-torus
of nonzero spin, and a cell containing a point of it. Constants in
this section can depend on the witness, not on `B`. Use [R16d v2](R16d.md#the-local-result-for-a-physical-five-torus):
the spin direction gives two passive parameters, and the ten-dimensional
symplectic section has a canonical chart along the full Lagrangian
torus. The full product chart need not be canonical. Write the old
Hamiltonian on the section, up to a constant, as `ω·I+O(|I|²)`.
Take `r=N^(−1/2)` in [Bounemoura–Farré Thm 1](https://arxiv.org/pdf/2105.01297).
Apply the theorem with the constant frequency normalization of R16d,
then undo that time scaling. Use radians here (multiply period-one
angles by `2π` and divide their conjugate actions by `2π`).
On a fixed narrower strip and actions `<2r`, the new Hamiltonian
is `h_r(I)+P_r` with bounded `h_r''`, `h_r'=ω+O(r)` and `P_r`
and its first derivatives smaller than any fixed inverse power of
`N`. Indeed the exponential in (3.2) pays for the `1/r` Cauchy
loss, and (3.3) at order one gives the Hessian bound on inner balls.

For **complex** `|u|∞≤N^(1/3)` the old launch perturbation from the
witness is `O(N^(−2/3))=o(r)`. The same inverse normal change
therefore supplies a holomorphic launch phase `θ(u)` in one local
lift, new action `I(u)` of size `<r/2` and passive parameters `v(u)`.
Indeed in `(θ,I/r)` the change is identity plus `O(r)` in value
and derivative by (3.1) and Cauchy. Its inverse is a contraction
solve on a smaller scaled ball. In unscaled coordinates the two
off-diagonal derivative blocks are `O(1),O(r²)`, so the inverse
derivative is bounded as well. In particular the rates vary by
`O(1/N)` on the real unit cell.

Let `Z_r` be the chart back to physical canonical variables including
the rotation. Define the proof witnesses

```
Ω* = h_r'(I(u)),
Y* = Z_r(θ(u)+φ, I(u), v(u)),       W* = positive reciprocals of Y*.
```

All three are bounded analytic on this offset disk and a fixed
complex phase strip, shrinking the strip once for the reciprocal
branches. This follows by compact separation on the limiting torus
and convergence of the new charts there. `Y*(u,0)=z(u)`. For
**every** phase the defect `F_W*(Y*)−Ω*·∂φY*` is the image of the
omitted Hamiltonian vector field under the bounded chart derivative.
It is smaller than any fixed inverse power of `N` on smaller domains.
This is stronger than a small error sampled on one real orbit.
There is no long complex flight in this estimate.

### Coefficient accuracy needed

Take `q=2048B`. Truncate all phase series to `|k|∞≤K₀ B`, with
a sufficiently large fixed integer `K₀` that tails are `≤N⁻⁴⁰⁹⁶`
even on a narrower strip. Write `k` always in the original five
angles. By Cauchy and Fourier decay the joint Taylor–Fourier
coefficients are bounded by `C N^(−|α|₁/3) exp(−c|k|₁)` (a fixed
shrink of the radius can equivalently be absorbed by using `N^(1/4)`).
In particular the absolute coefficient sums on `|u|∞≤1` stay
bounded. The same estimate with arbitrarily small prefactor
applies to the formal field defect, using a smaller strip and disk.

Use degree `D=2048` **per coordinate** on a fixed tensor grid
`{0,1/D,…,1}^12`. For each retained coefficient and rate suppose
its values at these nodes are recovered with error `≤N⁻¹⁰⁰⁰`.
This grid is for a bit complexity proof; its size is a large
constant. The interpolation operator from maximum nodal error to
coefficient one-norm has fixed finite norm, by expanding the tensor
Lagrange basis. It reproduces the rectangular Taylor truncation.
The omitted series costs `O(N^{−(D+1)/4})` in coefficient sum,
also with one offset and a fixed number of phase derivatives by
summing the geometric tails with their index factors. Thus the
fitted `Y,W,Ω` differ from the witnesses by `≤N⁻⁵⁰⁰` in coefficient
sum for large `B`, including one offset and up to two phase derivatives.
Polynomial factors in `B` are harmless here. Symmetrize conjugate
labels by averaging. This estimate is **before** winding the phases.
The phase vector then incurs at most `H N⁻⁵⁰⁰=N⁻⁴⁹⁸` error.
The bounded first phase derivatives give `O(N⁻⁴⁹⁸)` state error
relative to the wound model, uniformly for real `|t|≤H`.

### Verification of the margins

The reciprocal residual `D_e=W²X·X−1` and the field residual
`G=F_W(Y)−Ω·∂φY` now cost `O(N⁻⁵⁰⁰)` in coefficient norm, also
after one offset or one phase derivative, by the product rule.
The initial state error has the same bound including its offset
derivative. `W(u,0)` has positive constant bounded below and
nonconstant mass `o(1)` by the offset disk. `K=O(1)` suffices.

For an offset column before multiplying by `N C⁻¹`, denote the
moving derivative by `V=∂ᵤᵢ+t(∂ᵤᵢΩ)·∂φ`. It **commutes** with
`L`: the derivative of `t` cancels that of `Ω`. Thus `VG` costs
`O((1+H)N⁻⁵⁰⁰)`. The discrepancy in differentiating each reciprocal
instead of using the true derivative slot is exactly

```
VW + W³ X·VX = (W/2) V D_e − D_e VW .
```

It has the same bound since `|VW|_* = O(1+H)`. Multiplication by
`3W²X` gives the discrepancy in the force derivative. Consequently
`|LP−AP|_* = O(N(1+H)N⁻⁵⁰⁰)` and the adjoint row has the same
bound by `A^♯=−A`. Both frame norms are `O(N(1+H))`; the initial
pairing differs from identity by `O(N N⁻⁵⁰⁰)`. These estimates
leave slack in §2: `2M²b=O(N⁻¹⁸)` and `M²H R=N⁻¹⁸`. The corrected
states remain uniformly bounded and separated since the seed is
uniformly close at **all real phases** to a compact ordinary torus,
and the correction is at most `R`. This last comparison uses the
successful constructed seed; any earlier accepted seed represents
the same motion by uniqueness.

## 4. Discovering a common labeling

No chart data from §3 enter the algorithm. The following argument
specifies a polynomial-size search containing a good choice.

**Five visible lines.** The union of the Fourier supports of the
twelve canonical components of the limiting embedding spans
`ℝ⁵`: otherwise differentiating in a nonzero annihilating direction
gives zero everywhere, contradicting immersion. Choose five
independent integer rows `aᵢ`, one component per row with nonzero
coefficient. Their moduli have a common positive lower bound on
the limiting torus, since translation of the phase only multiplies
each by a unit. Uniform convergence of the new embedding at
`I(u),v(u)` gives half that bound at every real node for large `B`.
The rows need not form a unimodular basis.

**Windows.** For distinct retained labels the old divisor is
`≥γ(10K₀B)^(−τ)`; rate motion costs `O(B r)` in each difference.
Thus a polynomial integer `W₀` in `B` bounds all absolute rates
and gives gaps `≥1/W₀` at all the nodes. Set `a=1/(16W₀)` and
`U=16(q+1)/a`. At rational center `g` compute at the node, for
the indicated scalar signal `f`, the moments

```
∫₀ᵁ a exp(−(a+ig)t) (at)^(l−1)/(l−1)! f(t) dt,    l=q,q+1.
```

Use the capped launch coefficients in [R17b §3](R17b.md#3-obtaining-the-moments-without-the-infinite-ray-promise),
including the reciprocal signals. On the good branch the finite
model applies through `2U`: the actual action changes by at most
`O(U sup‖DP_r‖)` and the angle error by `O((U+U²) sup‖DP_r‖)`,
by the Hessian bound and continuation inside the action margin.
This and the phase tail cost `O(N⁻⁴⁰⁹⁶)` in signal value there.
Polynomial window length, bounded physical variables and the gamma
chain bound give polynomial bit work in `B` to absolute error
`2⁻ᑫ=N⁻²⁰⁴⁸` by that construction. In particular the auxiliary
decay frequency, the number of appended equations and their
coefficient magnitudes are polynomial, and the capped field has
fixed degree. This step encodes a short time window from the launch,
not access to any other prediction oracle.

For a model line of coefficient `c` and rate `λ` the infinite model
response is `c(1−ix)^(−l)`, `x=(λ−g)/a`. The tail beyond `U`
costs at most `2^l exp(−aU/2)` times the absolute mass, by halving
the decay. All lines with `|x|≥4` together cost `O(4⁻ᑫ)`. These
facts give moment errors `O(N⁻²⁰⁴⁸)` relative to the single local
response whenever the center is within `a` of a retained rate.

**Anchor search.** Enumerate ordered tuples of five integer rows
in the retained box with nonsingular row matrix `Dₐ`, five component
choices and five centers in `(a/q)ℤ` through `±(W₀+a)`. The same
tuple is used at **every** tensor node. There is a tuple using the
visible rows and nearest centers at the corner. The motion of their
rates is `O(1/N)` across the entire cell, so `|x|≤1/q` at every
node for large `B`. Then `|(1−ix)^(−q)|≥exp(−1/(2q))`.
For the moment pair `u₁,u₂` estimate `x` by clipping
`−Im(u₁/u₂)` to `[-4,4]` (reject zero denominators). The weighted
estimate of [R17b §2](R17b.md#2-why-two-moments-per-cell-suffice)
and the positive amplitude bound give `O(N⁻²⁰⁴⁸)` error. Multiply
by `a`, add `g`, and solve the five by five system with `Dₐ` for
the nodal estimate `Ω̂`. For the good tuple its inverse is fixed;
even a guessed inverse has polynomial norm by integer minors.

**Weak lines.** For each retained `k`, take a new first moment at
`g=k·Ω̂` for every required state and reciprocal slot. Use the
moment itself as coefficient. Here `|x|≤poly(B)N⁻²⁰⁴⁸`, and

```
|u₁−c| ≤ |u₁−c(1−ix)^(−q)| + |c| q |x|.
```

See [weak](../ThreeBody/CellSpectrum.lean). This works for `c=0`,
including the zero label, with no threshold or choice among peaks.
The nodal errors are well below `N⁻¹⁰⁰⁰`. Interpolate as in §3.
The successful tuple need never be identified as such: accept the
first passing coefficient check. Wrong labels cannot compromise
soundness.

## 5. Cost and specialization

Enumerate fixed choices of cutoff `K₀`, window `W₀=(B+2)^j`
and positive integer moment parameters as separate programs.
At stage `i≥1` give each of the first `i` programs `(B+2)^i`
bit steps, including decoding, construction, storage and verification.
The successful program has a fixed index and a fixed polynomial
bound, so some fixed stage suffices. A program must time-limit bad
moments before moving to its next tuple: give each moment a further
`(B+2)^j′` step cap with `j′` a guessed fixed program parameter,
and reject out-of-band centers `|g|>W₀+1`. Include this exponent
in the enumeration. The good choice is unaffected.

There are polynomially many centers, labels and tuples since the
number of anchors and dimension are fixed. Round moment replies
to a dyadic grid with `2q` fractional bits. Complex ratios and
the fixed matrix solve have polynomial bit length. The second
window computation uses these rational centers, still of polynomial
bit length. The tensor transforms have fixed rational coefficients.
The checks use bounded-depth products, polynomially many coefficients,
and exact rational arithmetic with polynomial bits (clear input
denominators by their product). This proves polynomial construction,
checking and storage even accounting for earlier trials.

For readout use [R17c (1)–(4)](R17c.md#3-a-series-in-corrections-not-in-time).
Choose `m=O(p+1)` with `3R 2⁻ᵐ` times the fixed linear readout norm
below `2^(−p−2)`. The same formal recurrence through order `m−1`
works for every address. Keep a table indexed by correction degree,
time degree and integer **vector** label. Each update costs one
correction degree; each binomial argument spends a degree or
contains a child correction. Thus at order `<m` there are `O(m)`
seed factors and primitives per expanded term, as in R17c §3.
Time degree is `O(m)` and labels stay in a box of radius `O(mB)`.
The primitive of `t^j exp(iλt)` from zero uses the nonzero-rate
recurrence of R17c, with the constant at label zero; if `λ=0`
use `t^(j+1)/(j+1)` at label zero. Output both branches as guarded
arithmetic with a zero test on `k·Ω(u)`; evaluate only the chosen
divisions. There is no need to enumerate all joint branch patterns.
Distinct labels coinciding in rate need not be merged. This gives
a polynomial-size common program constructed by truncated convolutions.

**Crossing a zero rate (v1.1).** Write `Jⱼ(λ,t)` for this guarded
recurrence. Its derivative is `t^j exp(iλt)` on each branch and
its value at zero time vanishes. Subtract the zero-rate integral:

```
|Jⱼ(λ,t) − t^(j+1)/(j+1)| ≤ |λ| |t|^(j+2).
```

Indeed `|exp(iλs)−1|≤|λs|` and `|s|≤|t|` along the signed interval.
The [independent contract](../scripts/contracts/Spectrum.lean)
checks the formula and this bound at every real rate and date.
This is a bound on the *combined value*; the nonzero branch can
still have large individual coefficients.

At a rational address the rates are rational with polynomial bit
length including the address. Nonzero inverses have this same
property even near a crossing. Multiply the denominators of all
possible rates, nonzero inverses, specialized seed entries, field
constants, binomial coefficients and primitive integers through
the degree bound. This has polynomial bit length. Each expanded
term needs only a polynomial power of that product: even a single
primitive uses `O(m)` divisions, and the expression trees have
polynomial size with polynomially many choices per vertex. The
logarithm of the number of contributing trees is polynomial too.
The same reasoning bounds intermediate reduced numerators and
denominators. At a real date the analytic primitives agree by
continuity across zero; only rational addresses are used for bit
cost. Evaluate the finitely many rational-date phases by scaling
to a unit argument and rounded squaring. The logarithms of the
coefficient mass, `H^j`, label count and phase magnitudes are
polynomial, so polynomial guard precision suffices for the remaining
error including joint rounding. This specialization is arithmetic
on the checked seed; no new differential inequalities must pass.

**Real offset, rational date.** Request `k` bits of the offset
from a dyadic oracle with sup error `2⁻ᵏ`, clipping the reply to
the cell. At this rational offset freeze **everything except the
initial discrepancy** in R17c (2). For proof only, also solve that
same correction problem with the true initial state. The change
`Δ` in canonical launch has norm at most `√12 ‖C‖ 2⁻ᵏ/N`.
Require this upper bound `≤δ/2`; both problems then pass the disk
test with `δ`. At parameter one their operators differ by at most
`M²‖Δ‖` on the common ball, solely in the term `P Q(0) Δ`.
Contraction with factor at most `1/2` bounds the difference of
the exact solutions by `2M²‖Δ‖`. Choose `k=O(B+p+1)` making this
times the reconstruction norm `≤2^(−p−1)`, and run the rational
readout at `p+1`. This pays for the request and reply, and needs
no zero comparison on an oracle real.

## 6. Joint selection and proof boundary

Use the physical positive-volume family of [R16-kam](R16-kam.md)
at the mass choice in [inverse_degree_below](../kam/Prediction.lean).
Every witness has the preceding local estimates. Repeat the
countable selection of [TB-159 §§2–3](R16-cell-degree.md#2-two-levels-with-a-common-gap),
adding the successful program index, cost exponent, uniform bounds
and onset for this proof **before** selecting a positive outer-volume
class. These local budgets work for any closed cell containing that
witness. There is no need to compute membership. In the chosen unit
cube, if the class has outer volume `V>0`, removing boundary strips
of relative width `τ=min(V/48,1/4)` costs at most `24τ≤V/2`.
Thus at least `(V/2)N^12` cells have a witness in their core. They
support this certificate and the interior similarity arc and common
level crossings of TB-159. Its bound `d+1≥c|T|/N` gives §1(4)
on exactly these indices. No intersection of unrelated lower
density bounds is used.

The [Lean file](../ThreeBody/CellSpectrum.lean) and
[independent contract](../scripts/contracts/Spectrum.lean) prove
the weak-line inequality, the collected-row estimate with arbitrary
real frequency functions on twelve offsets, the pairing and
inverse estimates from the two differential defects, and the exact
signed primitive including its zero-rate limit. R17c checks
the abstract operator refinement separately. The physical chart,
uniform approximation, recovery of the strong labels, differential
identification, passing search, bit cost and joint application are
paper arguments. No numerical experiment is used.

**Update.** [R17-cell-A](R17-cell-amplitudes.md) answers the following
question on paper for uniform error by changing the primitive at high
orders. Can the integrated amplitudes themselves be prepared as
polynomials in the launch offset with polynomial total size at all
precisions, retaining five phases and dispensing with branching on
specialized rates? The integral is regular at zero; the separate
coefficients obtained by dividing by a frequency need not be.
Rounding the launch first gives bit access but does not produce
such a polynomial list.
