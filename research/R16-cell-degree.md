# R16-cell-degree · One polynomial at one signed date

Version 1, 20 December 2026 · TB-159 · [Comparison](../PRIOR_WORK.md#tb-159--degree-on-the-same-inverse-mesh-cells) ·
[Lean theorem](../kam/Prediction.lean) · [Independent statement](../scripts/contracts/CellDegree.lean)

**Result.** On a positive fraction of the same cells where the
inverse-mesh machine works at the corner, a single polynomial in the
launch must have total degree

```
d ≥ c |T| / 2^B − 1
```

even for one centered Cartesian position component at fixed absolute
accuracy. The polynomial may be chosen afresh for each cell and real
date. The bound uses only a curve of globally ordinary launches
strictly inside the cell. It has content at times large compared
with the inverse mesh; it does not force large degree at the
guaranteed prediction horizon itself.

## 1. Quantifiers and domain

Use `G=1`, masses `(1,μ,μ)` and the twelve relative coordinates of
[R16e](R16e.md): two planet positions relative to the Sun followed by
two relative velocities, in groups of three. Subtract the barycenter
and center velocity to recover the Cartesian data. There exist a
positive rational `μ`, an integer corner `a` of a unit cube, a
nonnegative integer `b`, one body `j`, one axis `k` and constants
`η,ε,r,c>0`. For every sufficiently large integer `B`, put `N=2^B`,
`h=1/N` and `H=2^(B−b)`. There is a set of at least `η N^12` distinct
grid indices `i∈{0,…,N−1}^12`. Write `y=a+hi` for the lower corner.
All three assertions hold on **every one** of these indices:

1. At `y` the [TB-158 machine](R16-cell-scale.md) works through
   `|T|≤H` for every rational date and every precision `p≥0`. One
   machine and polynomial bound, fixed before `B`, cover steps, input
   and all trial lengths through first acceptance in
   `poly(B+bits(T)+p+1)`, with joint Euclidean error `≤2⁻ᵖ`.
2. The closed cell `y+[0,h]^12` has ordinary motion, uniform bounds
   and positive clearance through `|T|≤H`. It has the common training
   data of [TB-156](R16e-cell-scale.md) at all precisions. Thus the
   paper whole-cell certificate applies here too. Its **priced
   whole-cell** Lean theorem still takes `Transfer` and `Bodies`;
   neither is an assumption of the degree theorem or the corner result.
3. Some `x=(q,v)` in the cell has a whole segment
   `D_s x=(s²q,v/s)`, `1≤s≤1+rh`, strictly inside. Every launch on
   the segment has an ordinary motion on **all** of `ℝ`. Write
   `Q_s(T)` for its centered position of body `j` on axis `k`. For
   every `T∈ℝ` and real polynomial `P` in the twelve variables,
   `sup_s |P(D_s x)−Q_s(T)|≤ε` implies the displayed degree bound.
   In particular a uniform fit on the ordinary part of the cell at
   `T` must meet it. No late-time existence outside the segment is
   needed. Ordinary uniqueness fixes the histories independently of
   the choice of approximation.

The [joint selection](../ThreeBody/CellObstruction.lean) and the
optional `PredictionTarget.inverse_degree` prove this without a
promise about where to find the indices or how large the constants
are. In particular this is not a statement about every successful
cell of an arbitrary search.

## 2. Two levels with a common gap

Start on the positive-volume physical five-torus family used in
`inverse_grid`. At each witness the axial angular momentum is positive.
If every Cartesian position component were constant along that orbit,
all its velocity components would be zero at launch. Hence some
component `f(t)=F(θ+tω)` takes two different values, say at `u,v`
in increasing **value** order. Pick rational `m` between them and
`ε=1/(e+1)` so `f(u)<m−ε<m+ε<f(v)`. Continuity keeps both strict
inequalities under any common phase displacement smaller than `δ>0`.

Here is the [bounded-gap argument](../ThreeBody/CellVisits.lean).
Take a finite `δ`-net **from the range** of `t ↦ frac(tω)` inside
the unit five-cube. Pick one real time per center; their magnitudes
are bounded by `R`. For any signed `t` some center time `b′` makes
`(t−b′)ω` differ from an integer vector by less than `δ`. By
periodicity the two dates `t−b′+u` and `t−b′+v` still give a low and
a high. Both are within `L` of `t` for an integer `L>R+|u|+|v|`.
No rate of equidistribution or discrete sampling condition enters.

Use `grid_ready` at each witness, giving a point-machine offset `l`.
[`prepare_after`](../ThreeBody/CellScaleNodes.lean) chooses the common
training offset `b≥l`: increase the reserved physical disk exponent
before choosing the onset. The shorter date window is inside the
machine window. Group the integer unit cube, `j,k,m,e,L`, `b`, the
point-machine budget and joint onset by a countable cover. One class
`S` has positive outer volume `V`. This avoids intersecting two sets
known only to have positive fractions. The [local cost implication](../ThreeBody/PredictionFamily.lean)
`ready_through` fixes a single polynomial for the cube.

## 3. Space for the whole arc

Take `τ=min(V/48,1/4)`. In each half-open cell use the half-open
concentric core of side `(1−2τ)h`. The discarded volume over all
cells is at most

```
N^12 h^12 [1−(1−2τ)^12] ≤ 24τ ≤ V/2.
```

Cover `S` by all strips together with the full cells whose core
meets `S`. Subadditivity forces at least `(V/2)N^12` such cells.
[The calculation](../ThreeBody/CellInterior.lean) subtracts only
measurable boxes. For any witness in such a core the corner is within
`h`, as required for **both** upper bounds.

Set `M=‖a‖∞+1` and `r=τ/(6M)`. For `1≤s≤1+rh≤2` each component
moves by at most `3M(s−1)≤τh/2`: use `s²−1=(s+1)(s−1)` and
`1−1/s≤s−1`. This gives strict interior containment including the
two ends. Centering commutes with multiplying positions and velocities
by their respective factors. [Newtonian similarity](../ThreeBody/PhaseDrift.lean)
on the entire real line gives the scaled history
`(s²X(T/s³),V₀(T/s³)/s)` from the witness history `(X,V₀)`.
All pair distances scale by `s²`. In particular `Q_s(T)=s²f(T/s³)`.

## 4. Clearing the denominator and counting crossings

Let `d=totalDegree(P)`. Form the real univariate polynomial

```
p(s) = s^d [P(D_s x) − m s²].
```

For a monomial with position degree `a′` and velocity degree `b′`,
the exponent is `d−(a′+b′)+3a′`, between zero and `3d`. The
comparison term has exponent `d+2`. Thus `deg p≤3d+2`, including
the constant predictor case. Since `s≥1`, a low or high visit at
`T/s³` forces `p(s)<0` or `p(s)>0` respectively, even if the fit
uses all the allowed error.

The increasing sweep coordinate `g(s)=|T|−|T|/s³` covers `[0,W]`
with `W≥|T|rh/8`, by `(1+rh)³≤8` and `(1+rh)³−1≥rh`.
For a center `t` in `[L,W−L]`, use the visits around `T−t` for
`T≥0` and `T+t` for `T<0`. Both dates pull back to parameters with
`|g(s)−t|≤L`. Their signs differ, regardless of order. If
`W>4L(deg p+1)`, the centers `(4i+2)L` for `0≤i≤deg p` supply
`deg p+1` disjoint sign changes. [EndpointGuard.oscillations](../ThreeBody/EndpointGuard.lean)
rules this out, including the zero polynomial. Therefore

```
|T|rh ≤ 8W ≤ 32L(3d+3),     c = r/(96L).
```

[`restrict` and `degree`](../ThreeBody/CellDegree.lean) check the
actual `MvPolynomial.eval` and `totalDegree`, without coefficient
height, continuity in date or a shared polynomial across cells.

## 5. What the bound excludes

Affine normalization `z=(x−y)/h` preserves total degree, so the same
bound holds for a single polynomial in normalized addresses. In
particular a tensor degree cap `D` gives `12D≥c|T|/N−1`. At
`|T|=N^(1+α)` for fixed `α>0`, the required degree grows exponentially
in `B` even at fixed error. At `H=N/2^b` the right side is only a
constant. This distinguishes a mesh scale, not the precise cost or
optimal polynomial degree of R16e. A binary choice of time piece
independent of launch still leaves a single polynomial at fixed date.
Launch-dependent branches, nonlinear phase evaluation, sparse circuit
cost and individual query time are different questions. Nor does the
bound assert a rank lower bound for a common library as in [R17](R17.md).

Reproduce with `lake build`, `lake env lean Play.lean`, then the
[pinned optional setup](R16-cell-scale.md#5-reproduction) and
`python3 scripts/audit_lean.py --lakefile lakefile.kam.toml --root kam --claims kam`.
The independent contract specifies the first six and last six input
coordinates, the Newton equations, the all-time interval, the cost at
the corner and the strict cell and degree inequalities.
