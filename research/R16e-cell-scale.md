# R16e-cell-scale · One closed cell through inverse-mesh time

Version 1, 20 December 2026 · TB-156 · [Comparison](../PRIOR_WORK.md#tb-156--one-inverse-mesh-record-for-a-closed-cell) ·
[Independent contract](../scripts/contracts/ClosedCells.lean)

**Paper result conditional on `Transfer` and `Bodies`.** Take the
spatial mass convention, centering,
units and 12 coordinates of [R16e §1](R16e.md#1-a-common-complex-neighborhood).
There exist a rational `μ>0` for masses `(1,μ,μ)`, an integer corner
`a` of a unit cube, an integer `b≥0`, and `η>0`. For every sufficiently
large depth `B`, choose at least `η·2^(12B)` distinct indices
`i∈{0,…,2^B−1}¹²` **before** the precision. Write

```
h = 2⁻ᴮ,   y = a + h i,   H = 2^(B−b),   M₀ = 2^b+1.
```

For every selected cell and every integer `p≥0`, construct one
verified record from `(μ,y,B,p,b)` before choosing the real normalized
address `z` or signed physical date `T`. It covers `x=y+h z`,
`‖z‖∞≤1` (in particular the closed cell), `|T|≤H`. The unique ordinary
motion exists on this interval, has position and velocity components
bounded by `M₀` and separations at least `1/M₀`. The joint Euclidean
error in all 18 centered components is at most `2⁻ᵖ`. The record is
polynomial in launch variables and **piecewise** polynomial in time,
with the piece coefficients given by binary-address matrix products.
No polynomial degree in a single global time variable is asserted.
Construction, including rejected trials and storage, costs polynomial
bit work in `B+p+1`. Exact rational evaluation costs polynomial work
also in the bit length of `(z,T)`. No orbit, chart or membership test
for the successful subset is an input. The constants are existential.

**Lean boundary.** [inverse_cells](../kam/Prediction.lean),
[ordinary and schedule](../ThreeBody/CellScaleBox.lean) give the
selection, ordinary bounds, common complex domain and bounded trial
index unconditionally. [mixed](../ThreeBody/CellScaleMixed.lean)
proves the weighted interpolation inequality. [accepted](../ThreeBody/CellScaleGate.lean)
proves acceptance from collected estimates. [certified](../ThreeBody/CellScaleCost.lean)
and `Review.Closed.checked` compose the first hit, all-real accuracy,
binary cost and rational readout **conditional on `Transfer` and
`Bodies`**. Sections 2–4 below justify those inputs on paper. Unlike
[the point-query theorem](R16-cell-scale.md), this is not yet an
unconditional Lean machine theorem.

## 1. Complex launches, real training and selection

Fix a member of the positive-volume spatial family in
[TB-158](R16-cell-scale.md#4-from-disks-to-the-binary-machine). Keep
its box exponent `k`, step depth `d`, margin exponent `m` and
quadratic budget `Q` for both signs. Set `n=d+B−b` for `B≥b`,
`N=2ⁿ=2ᵈ H`, `ℓ=1/N`. The extra conclusion of
[`controlledMargin`](../ThreeBody/CellScalePhysical.lean) retains
the exact-offset controls for this very choice.

Extend the positive graph lift scaled by `2⁻ᵏ` at the reference
launch `x*` to a holomorphic `g`. Reciprocal slots are nonzero near
the center. For each edge the analytic function
`w⁻²−∑ⱼ(Xᵣⱼ−Xₗⱼ)²` on the **unscaled** lift vanishes on the real
slice. The identity theorem gives exact zero on a complex neighborhood.
No complex norm is used to define a gap. In
[`Control.disk`](../ThreeBody/CellScaleComplex.lean) shrink to
`‖x−x*‖≤δℓ` so `‖g(x)−g(x*)‖≤η₁ℓ/2`, using a fixed local Lipschitz
constant and the restart constant `η₁`. For an arbitrary ambient point
`u` with `‖u−g(x)‖≤η₁ℓ²/2`, use `g(x)` itself as the zero-offset
witness in [Restart](../ThreeBody/CellScaleRestart.lean), chord
parameter one. Its two tests now cost `η₁ℓ` and `η₁ℓ²` respectively.
Bounding the offset of every ambient point by first-order launch
variation would lose the second test.

All signed mesh maps through `N` are thus bounded by `2ᵏ` and
holomorphic there. The local series on `|v|≤2` has bound
`2(2ᵏ+1)`. Cauchy on the ambient disk gives derivative `O(N²)`
in **all 21** coordinates; multiply by `2⁻ᵏ` to undo the input
scaling. This derivative is a holomorphic function on the same
physical launch domain. The result includes the last mesh point.

For `‖y−x*‖≤h` reserve `h` before translating the disk. For instance
`κ=δ/2^(d+1)` gives normalized radius `κ·2ᴮ/H` whenever
`δ·2^(b−d)≥2`. Increase `b` once so that this exceeds `2^128`,
`1+2^129≤δ·2^(b−d)` for both signs, the derivative constant is at
most `2^b`, and `b−d≥m+1`. The checked construction retains radius
`2^129`. The last inequality gives `2h≤2^(−m−n)`, covering both the
reference-to-corner and corner-to-node displacements. Neither `d` nor
the shrinkage depends on precision.

[`prepare`](../ThreeBody/CellScaleNodes.lean) retains the real flow,
regularity and mesh bounds on this entire real cell. On each unit
cell `unit_bound` adds at most one to the mesh bound; the graph and
time rescaling in `Result.bounded_orbit` identify both signed
ordinary arcs. Uniqueness on prefixes joins them and transfers the
bounds to the maximal orbit; the inverse slots give the stated
clearance. This proof is independent of which trial passes first.

For training set `L=(B+p+16)²`, `u₀=L⁴`, `D=16u₀`, `S=2^(L²)`.
Use `Cell.setup n u₀ d k (Q(n+4u₀))` with dates `±1` at the
`(L+1)¹²` rational nodes `z=i/L`. These dates set only the sign.
The size threshold for [training](../ThreeBody/CellScaleLearner.lean)
uses `B` and the dummy date; the actual denominator is priced below.
Interpolate `Setup.arrays` at that one setup, not the winners of
separate searches. Choose gap floor `2^(−b−2)`. `schedule` locates
the encoded trial below `(L⁴+L⁹+1)¹⁶` using `Uniform.within` and
`Search.index_lt`.

Only the cube, `b` and onset need be grouped. The sets of flattened
launches in those countably many classes cover a positive-volume
family. Some class has positive outer measure even without measurable
chart choices. Its incident dyadic cubes cover it at every finer
depth. [`prepared_fraction`](../ThreeBody/CellScaleNodes.lean) makes
the count before `p`; the proof below uses only `μ,b` in its eventual
estimates, so this same selection works.

## 2. The weighted tail

We prove the paper implication `Transfer` for a common trial as
specified in [`Common`](../ThreeBody/CellScaleBox.lean). Constants
hereafter may depend on `μ,b`, not on the setup, cell, precision or
word. Indeed `d,k≤b`, `N≤2ᴮ`, and the graph, derivative and real
mesh bounds in `Common` are uniform. Write `Y*` for the state,
`U` for its unscaled ambient fundamental matrix and `A*=σ DF(Y*)`,
with the polynomial field `F` and direction `σ=±1`. The elapsed
rate in cell units is `a₁=2ᵈ`. Use the source inverse and paired kernel

```
Vⱼ(v) = adj(Uⱼ(v)) ∏ₑ (wₑ(0) wₑⱼ(v) qₑ(Y*ⱼ(v)))³,
K*ᵢⱼ(u,v) = Uᵢ(u)Vⱼ(v).
```

Here `wₑ(0)` is the initial reciprocal, and `qₑ` the squared gap.
On the real ordinary graph [BlockVolume.source_inverse](../ThreeBody/BlockVolume.lean)
uses `det U·∏wₑ(0)³=∏wₑ³` and `wₑ²qₑ=1`. Thus the polynomial
expression gives the inverse without a complex denominator estimate.
Variation, inversion and uniqueness give
`a₁∂ᵥK*+K*A*=0`, `K*ᵢᵢ(v,v)=I` and `a₁∂ᵥY*=σF(Y*)`.
They extend from real open rectangles by analytic identity.

For clarity, `Disk` states launch holomorphy separately at each
complex time. The local series and its ambient derivative are jointly
holomorphic for real launches in the cell and a neighborhood of
each, by the mesh bounds and normal convergence. To recover time
holomorphy throughout the open launch polydisk using only the stated
bounds, take equally spaced Fourier sums on the time circle of radius
2 for each nonnegative Taylor index, dividing by the corresponding
power of 2. They are holomorphic in launch and uniformly bounded by
the sup bound times `2⁻ʲ`. On the real cell interior they converge to
the time coefficients. Local normal-family compactness and uniqueness
from the real slice force convergence on compact launch subsets.
Sum the resulting series for `|v|<2`; at each such `v` it agrees
with the given launch function by the same uniqueness. This also
applies to `U`. Hence product Cauchy estimates apply, taking limits
from inside. The 20 factors in an adjugate minor cost `O(N⁴⁰)`,
the multiplier is bounded, and the target factor costs `O(N²)`.
The kernel costs `O(N⁴²)` even for reversed local times in one cell.

Use absolute coefficient mass with weight `1+β₂` for time powers
`β=(β₁,β₂)` (target, source). This pays one source derivative,
including in the paired kernel, and is submultiplicative. A state
or Jacobian uses `β₁=0`. For all three arrays a scalar coefficient
at launch power `α` is bounded by

```
C N⁴² 2^(−|β|₁) ρ^(−|α|₁),       ρ=2^129.
```

For `Y*,A*` drop `N⁴²`. The sum outside the coordinate rectangle
`αᵢ≤L` costs at most `12 ρ^(−L−1)(1−ρ⁻¹)⁻¹²` times the time
majorant, by a union bound. The weighted sum of the two geometric
time series is `2·4=8`. Thus the omitted mass is
`2^(−129L+O(B+1))`; this also bounds the error of evaluating just
the rectangle at any node.

The true node labels in `Trained` are not independent approximants.
`Expansion.start,ode` force the local Taylor coefficients by induction;
`tail` determines the time-one value by passage to the limit.
The `along` and `semi` laws then identify every mesh map locally at
the start: for each finite mesh, continuity from `moves` lets one
shrink the neighborhood so each intermediate point stays in its
positive-radius tube. This identification need not have uniform
radius. Differentiation at the start identifies `Cell.slope` with
the corresponding Taylor coefficient of `U`. The time truncation
of state and tangent through `D` loses `O((1+N²)(D+1)2⁻ᴰ)` in the
weighted norm. In a product, telescope with the other factors bounded
by their full absolute sums. The resulting truncation loss in `A,K`
is `O((1+N⁴²)(D+1)2⁻ᴰ)`, including target powers.

`Trained` gives repaired jets with error parameter `≤S⁻³²` and size
`≤2ᴸ+1`. The [fixed polynomial losses](../ThreeBody/BlockPropagate.lean)
of `Close.jac` and `Close.kernel` cost at most `S` eventually. This
includes the rounded start, tangents and source derivative; see
[`kernel_accuracy`](../ThreeBody/BoxSchedule.lean) and
[`learned_A,learned_K`](../ThreeBody/BlockSubstitute.lean).
Adding truncation and omitted mass leaves at most `2^(−120L)` per
node against the exact launch rectangle, **summed** with the time
weight. The omitted mass itself meets the same bound.

[`coefficients`](../ThreeBody/BoxTransform.lean) identifies the
collected entries of the actual rational transform. For any finite
set of time powers, bound the maximum node error at each power by
the sum over nodes and interchange sums. The [tensor stability
loss](../ThreeBody/BoxInterpolation.lean) is `2^(72L)`, and
`(L+1)¹²≤2^(4L)` for `L≥16`. Thus [mixed](../ThreeBody/CellScaleMixed.lean)
gives

```
(2^(72L) 2^(4L) + 1) 2^(−120L) ≤ 2^(−40L).
```

Take the supremum over finite sets, counting zero outside the learned
support. This proves the full mixed error bound `E=2^(−40L)` per
entry. No interchange of a time sum with an uncharged worst-node
choice, nor inference of derivative accuracy from value accuracy,
is required.

## 3. From coefficients to a passing record

Put `R=2ᴸ`, `r=R⁻⁴`, `δ₀=defect=1/(16R⁶)`, `ε=1/(16R)`,
`M=R`, `f=2^(−b−2)`. At time zero the graph bound and regularity
give `s=√q≥2⁻ᵇ` and `s≤2√3·2ᵇ`. Hence the constant gap exceeds
`f²` by a fixed margin and the true reciprocal has a fixed positive
lower bound. Nonconstant initial squared-gap mass is `O(h)` by
expanding the centered linear coordinates. For the reciprocal,
expand `(q₀+(q−q₀))^(−1/2)` in this coefficient algebra: eventually
`‖q−q₀‖₁/q₀≤1/2`, so the nonconstant mass is also `O(h)`. This
step uses the **initial** gap, not a decaying long-time launch
variation. The computed reciprocal `W` differs by `≤E`. Thus
`lower(q)≥f²`, `lower(W)≥0`; the physical initial discrepancy costs
`≤E`, and `qW²−1=q(W−W*)(W+W*)` costs `O(E)≤fδ₀`. This proves
both signed `start` tests.

At each word collect equal launch and time/error powers before
estimating. The two exact joins follow from `joined_combine`.
With independent error coordinates `X` of unit coefficient mass,
the four bounds per scalar entry are:

| collected expression | absolute mass | required per entry |
|---|---:|---:|
| `σF(Y+rX)−a₁∂ᵥY−A(rX)` | `O(r²+E)` | `1/(16R⁶)` |
| `K` | `O(N⁴²)` | `R/21` |
| `a₁∂ᵥK+KA` | `O(N⁴² E)` | `1/(336R)` |
| `I−Kᵢᵢ(v,v)` | `O(E)` | `1/42` |

For the first, subtract the exact constant and linear terms: the ODE
and `A*=σ DF(Y*)` cancel them. Every remaining exact term contains
`r²`; changing each bounded state factor in turn costs `O(E)` and
the independent `A` error costs `O(rE)`. In the third subtract exact
transport and write `KA−K*A*=(K−K*)A+K*(A−A*)`. The differentiated
error costs `a₁ E`. In the fourth, identify both time addresses and
then add exponents; substitution cannot increase absolute mass. The
auxiliary predecessor digit is ignored by the line and pair maps,
so the bounds cover every word included by the energy check. Taking
absolute values of uncollected inputs instead gives the unusable
`1+‖K‖` diagonal estimate identified by TB-120.

The launch key count `J` and each time/error key count `W₀` are
polynomial in `L+D+1`: launch degrees are at most a fixed multiple
of `L`, time powers at most a fixed multiple of `D+1`, error degrees
bounded, and all dimensions fixed. One repaired series has degree
at most `D+1`; the inverse uses 20 tangent and at most 27 source
state factors. All subsequent products have fixed depth. Choose
`C` dominating every `J W₀ √(8ⁿ)` and every mass in the table
multiplied respectively by `R⁸,1,R⁴⁰,R⁴⁰`. Its logarithm is
`O(B+log(L+1))=o(L)` uniformly for `p≥0`, so `C²≤R/42`
eventually. This is exactly `Estimates`, proving the stated paper
transfer. [`Collected.test` and `accepted`](../ThreeBody/CellScaleGate.lean)
pay the energies, positivity, coverage `H·2ᵈ=2ⁿ`, readout margin and
strict continuation inequality `2[Mδ₀+H(εr+M·defect)]<r`.

[`checkAt`](../ThreeBody/BoxCheck.lean) uses the requested horizon
in **both** coverage and continuation. Passing the former short-window
checker would not suffice. `first` permits earlier acceptance and
records every preceding rejection. `approximate_at` and uniqueness
give the joint error on the independently bounded orbit of §1.

## 4. Binary accounting and remaining proof work

Use the [dense self-delimiting wires](../ThreeBody/CellScaleCost.lean):
signed reduced rationals in binary, natural size fields and powers
unary, separate sign tables, direct sums as lists. For *any* request
of length `s` and counter `j`, `Search.bounded` bounds all decoded
fields by `j`. Order is polynomial in `s`, and node heights are
`O(s+log(L+1))`. Train `2(L+1)¹²` arrays by the bounded
[single-trial constructor](R16-learn.md#14-the-launch-only-machine),
including its tabulated columns, clipped arithmetic, chopped
differences, capped precision and integer radical. These are the
all-input size and work estimates, not the promised approximation
argument. On a zero squared gap use the constructor's total rational
division and zero radical; the checker rejects. There is no need to
enumerate `2ⁿ` time cells.

The [cardinal recurrence](../ThreeBody/BoxBuild.lean) tabulates one
row before the next. A partial product of `(Lz−j)/(i−j)` has a
common denominator and numerator coefficient masses of bit length
`O(L log(L+1))`; multiply 12 factors. At most `(L+1)²⁴` node/key
pairs per sign scale and concatenate dense columns. As in
[R16e §6](R16e.md#6-one-algorithm-and-one-polynomial), expansion,
key collection, masks, joins and doubled contractions have fixed
product depth. Clear denominators per layer by products of all
entries' denominators. Across `n` layers the logarithm of the path
count adds `O((n+2) log(8(w+1)))` at width `w`; suffix tables use
polynomially many integers of polynomial length. This bounds
intermediates before cancellation. Thus both wire length and work
per attempt are polynomial in `s+j` even on rejection. A finite
binary stack program can implement the loops by scans of these
tables, restore the request and counter on rejection, and clear
scratch stacks before returning or halting. Polynomial scan overhead
is allowed. This is the paper argument for `Bodies.attempt`.

Read a supplied record at rational `(z,T)` by the sign and
`j=min(⌊2ᵈ|T|⌋,2ⁿ−1)`, local fraction `2ᵈ|T|−j`. This gives
fraction one at the terminal mesh endpoint. Contract only state
columns along that word, multiplying the indicated launch and local
powers. Unary exponents, the dense tables and the same denominator
argument bound work and reduced output length polynomially in the
record and address lengths, even outside the correctness promise.
This justifies `Bodies.read`; `readout_eq` identifies the answer.

`compose` proves the cost composition in Lean. A fixed cube gives
linear request length in `B+p+1`. The scheduler pays the first
acceptance **and** all rejections, counter increments, request and
sum of generated record lengths. The bound uses the full trial
limit above. A second polynomial covers readout time plus input
and output lengths. Storage is bounded by input plus work on finite
binary stacks. To close the Lean theorem it remains to implement
the two `Bodies` programs and formalize `Common → Estimates` with
the uniform onset of `Transfer`, in particular the analytic
coefficient identification, tails and cancellation. No branch of
the separate TB-109 proof is assumed.

**Limit of the result.** A fixed normalized radius only gives
`O(1/ρ)` nonconstant state mass. Multiplying by `√(8ⁿ)` does not
prove the separate oscillation test of [R16e §7](R16e.md#7-fixed-real-launches-with-dyadic-oracles).
Nor is the small derivative variation of [R19b](R19b.md) a consequence.
The result concerns one record per shrinking cell, not a common
dictionary across all cells or a general all-mass formula.

Reproduce with `lake build`, `lake env lean Play.lean` and the
[pinned optional audit](R16-cell-scale.md#5-reproduction), including
`python3 scripts/audit_lean.py --lakefile lakefile.kam.toml --root kam --claims kam`.

## 5. Contract review

**TB-188.** The following cross-check is on paper. It is important that
the two assumptions have different domains.

* **Transfer.** Fix `μ>0,b` first. In [Common](../ThreeBody/CellScaleBox.lean)
  the index decodes to `s=b+2`, `n=d+(B−b)`, `d,k≤b`. There is no
  upper bound on the corner code length here. Uniform analytic
  constants instead come from the real box and
  [Disk](../ThreeBody/CellScaleComplex.lean), including the ambient
  derivative bound `2ᵇN²`. At every node
  [Trained](../ThreeBody/PredictionNodes.lean) contains
  [Range](../ThreeBody/BlockGrowth.lean) with `c.u=L⁴` and `H≤2ᴸ`;
  it is not necessary to assume the particular setup returned by
  `schedule`. In [jet](../ThreeBody/BlockJetNorm.lean) the derivative
  is in the source variable. Differentiating monomials with positive
  source power is injective on their exponents, so the two masses
  add to exactly the weight in §2. The launch tail costs
  `O(2^(42B−129L))`; since `B≤√L`, this and the time and training
  tails fit `2^(−120L)` eventually. Summing all node errors and
  interpolating leaves at most `2^(−44L)+2^(−120L)≤R⁻⁴⁰`.
* **Matching the gates.** [lower](../ThreeBody/BoxCheck.lean)
  subtracts the mass *after* removing the constant. Thus the two
  `O(h)` bounds in §3 are used only for positivity. The two `start`
  budgets require the much smaller `O(R⁻⁴⁰)` errors, against
  `δ₀` and `2^(−b−2)δ₀`. Multiplying the four residual masses of
  [Data.passes](../ThreeBody/BoxResidual.lean) by `R⁸,1,R⁴⁰,R⁴⁰`
  respectively leaves `O(1),O(N⁴²),O(N⁴²),O(1)`. The distinct key
  counts, including zero coefficients left by cancellation, are
  bounded by the full degree rectangles. Thus one can take a
  common envelope `C=C₀(1+L)^k 2^(42B)` with fixed `C₀,k` large
  enough also for `√(8ⁿ)` times both key counts. Its square divided
  by `R` tends to zero uniformly as `B→∞`, even at unbounded `p`.
  This gives the onset **before** `y,p,j` required by
  [Transfer](../ThreeBody/CellScaleGate.lean).
* **Bodies.** [The wires](../ThreeBody/BlockWire.lean) store a column
  of width `w` by `2w+4nw²` rationals plus unary dimensions. In
  `attempt` the bound must include the entire wire even if rejected.
  With input length `s` and unary counter `j`, every loop dimension
  in §4 is polynomial in `s+j+1`; the layerwise common denominator
  for a contraction of width `w` with `h`-bit entries costs
  `O((n+1)(w+1)²(h+1))` bits including boundary rows. The numerator
  adds only the path-count logarithm and entry products. Doubling
  for squares still uses polynomial dimensions. This permits scans
  with saved input and counter, including restoration on rejection;
  charging the successful path alone would not meet `attempt`.
  `read` quantifies over **all** records. Even outside the horizon
  [atAddress](../ThreeBody/BoxCheck.lean) clips the index, not the
  local fraction. That fraction has `O(s+1)` bits for combined
  record/address length `s`, since `n,d` are unary. Each exponent
  is at most `s`, so direct powers have `O((s+1)²)` bits. Summing
  over the listed terms by a product denominator also pays for
  output length. Neither these estimates nor the point machine
  implements the two required TM2 programs in Lean.

Consequently [ClosedCells](../scripts/contracts/ClosedCells.lean)
still exposes both assumptions for priced acceptance. The reviewed
estimates concern that check alone, not the separate oscillation
or phase-variation tests.
