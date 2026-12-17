# Cost of one distance query

The question is how much computation it takes to enclose one labeled
distance at a given **physical** time. The output is not a trajectory, a
count of encounters or a list of events.

## Contract (TB-10)

* Use `G = 1`. A general launch `L` is three positive masses, nine positions
  and nine velocities in labeled Cartesian order, all explicit rationals.
  A restricted family can instead supply a tag and a fixed finite list of
  rational parameters. Document the map to the exact initial state, charge
  for its use, and label this as a separate input class: even rational
  parameters may generate irrational Cartesian coordinates.
* Promise an ordinary Newtonian solution on the closed interval joining
  zero to `T`, with no pair collisions. Include `T = 0` and reverse time.
  No lower separation bound is silently supplied. If an algorithm requires
  one, give its encoding and justification or book the cost of proving it.
  State any additional energy or angular momentum conditions.
* Encode rationals by a signed binary numerator and a positive binary
  denominator, reduced, with length prefixes. Let `B` be the launch length,
  `H` the length of the time fraction and `p ≥ 0` the requested fractional
  bits. Count precision by **p**, not the length of its binary spelling.
  For integer times, `H = Θ(1 + log₂(1 + |T|))`. A large denominator costs
  bits too. No unit-cost unbounded real constants or digit oracles.
* Return dyadic endpoints `l,u` with `l ≤ r₀₁(T) ≤ u` and `u−l ≤ 2⁻ᵖ`.
  Encode the endpoint integers and shared power-of-two exponent. Include
  checkable evidence for both containment and width. Give the assumptions
  connecting that evidence to the launch. A failed check or timeout is no
  answer. A simulation agreeing to printed digits is not a certificate.

**Two different experiments.** First fix `L` independent of the requested
horizons and vary `T` at fixed `p`; report precision sweeps separately.
Second, take the worst case over promised inputs of bounded `B,H,p`,
including the slice with a fixed observation time. A bound for one launch
does not give a uniform bound over launches. The converse inference from
worst-case hardness to a time lower bound for one launch also fails.

**Accounting.** Use binary bit operations. Give the largest operand size
and the arithmetic model (e.g. schoolbook multiplication on `b` bits costs
`O(b²)`). Include input/output, precision increases, rounding, clock search,
root extraction, preprocessing, storage and certificate generation. Count
checking separately. Report peak workspace and retained data in bits.
For a cold query report `setup + query + check`. For `q` queries, report
`setup + Σ(queryᵢ + checkᵢ)` and the amortized figure. A table built for
a particular window or precision is charged to that batch, including
extensions. No free advice about future states. Distinguish the mathematical
checker from startup, parsing and elaboration by a particular proof assistant.

## What existing results count

[Doron-Arad and Mossel, v1](https://arxiv.org/abs/2612.22767v1), Definition 1,
Theorem 1 and Corollary F.3 report PSPACE-hardness of **multiplicative**
`2^(|I|^δ)` approximation for some `δ > 0` on promised collision-free planar
rational instances, even with `T = 10⁹`. The launch varies. Their small/large
distance gap around 1 can also be distinguished by sufficiently narrow
absolute enclosures on those gap instances. The two error criteria are
not generally interchangeable near zero. The v1 [source archive](https://arxiv.org/src/2612.22767v1)
checked here contained `00README.json` and `main.tex`; a commented line
names `three-body-lean.zip`. We did not locate or replay that Lean artifact.

The upstream comparisons below use flyryan's pinned revision `dcfa48c`.
They describe the upstream statements, not a fresh replay of the proofs.

* [Series](foundation/three-body-lean/docs/Series.md) gives a finite position
  test inside a flight, including specified binary continuations. The clock
  has to be inverted. Two position balls of radius `ε` give a distance
  interval of width at most `4ε` by the triangle inequality, before any
  rounding of endpoints. Allocate a rounding margin for dyadic output.
* [Horizon](foundation/three-body-lean/docs/Horizon.md) and
  [Plan](foundation/three-body-lean/docs/Plan.md) give an advance budget
  with nonzero angular momentum. The exhaustive count is at most
  `4(S+1)²(n+1)N(S)` vector terms for step limit `S`, grid size `n` and
  longest series length `N(S)`. [Reuse](foundation/three-body-lean/docs/Reuse.md)
  describes `(2S+1)N(S)` stored terms for both directions with a shared
  first series, and `d(S)+2d(n)` search comparisons plus final checks,
  with `d` binary digit length. Comparisons can evaluate long polynomials;
  term counts alone omit bit lengths, rounding and retries.
* [Fast forecast draft, Theorem AA](foundation/three-body-lean/docs/drafts/fast_forecast.md)
  proposes polynomial bit work under additional scale assumptions, including
  masses in a fixed compact positive interval. With nonnegative energy and
  nonzero angular momentum it proposes polynomial dependence on time
  **length in bits**; for negative energy it charges a term proportional
  to elapsed time times `|E|^(3/2)`. Proximity to total collapse also
  matters. This is a draft, distinct from the checked term budgets.
  The fixed-time hard instances permit unbounded mass ratios.

## Parabolic control (TB-19)

**Launch.** Take the mass-centered unit triangle from `Circular.a` and its
quarter-turn `Circular.b`. At zero the positions are `a` and velocities
are `2√(M/2) b` for total mass `M`. This fixes phase, orientation, drift
and length scale. [Parabolic.solves](ThreeBody/Parabolic.lean) supplies the
global solution. The inputs are the tag for this family and three positive
rational masses, not rounded Cartesian states. No square roots or orientation
recovery are needed for a distance query.

**Eliminate the clock.** For `x = r−1 = s² ≥ 0` the equation for `s` gives
`2x(x+3)² = 9MT²`. The left side strictly increases on `x ≥ 0`. Squaring
loses the sign of `s` but preserves the unique distance, even for negative
time. This calculation does not recover a signed phase for the whole state.

Use the common denominator representation `(a/d,b/d,c/d)` of the masses
and time `t/e`. Put `Q = 2ᵖ`, `A = 9(a+b+c)t²`, and `R = A Q³`. Define

```text
F(k) = 2 d e² k (k+3Q)².
```

`F(k) ≤ R < F(k+1)` certifies `r ∈ [(Q+k)/Q,(Q+k+1)/Q)`. Equality goes
to the lower endpoint. Because `F(k) ≥ k³`, the initial upper bound
`2^N` suffices for `N = 1 + floor(log₂(R)/3)` using integer log with
`log₂(0) = 0`. Test each bit of `k` from high to low, keeping it exactly
when the resulting candidate satisfies `F(k) ≤ R`. Even at `t=0` this
terminates (one comparison). No intermediate physical times are queried.

**Formal guarantees.** In [DistanceCertificate.lean](ThreeBody/DistanceCertificate.lean),
`side_unique` identifies the branch; `initial_upper`, `search_spec` and
`answer_correct` prove the initial bound, inductive search invariant and
end-to-end result. `steps_le` proves `N ≤ p + floor(log₂(A)/3) + 1`.
`verify` checks the actual interval and agreement with the reference
search using the two adjacent tests, without repeating the search.
`Play.lean` includes a negative-time dyadic boundary case.

**Bit estimate.** Let `L = 1+B+H+p`. Reducing a fixed number of fractions
and forming the common denominator by gcd/lcm take `O(B²+H²)` bit operations
with classical arithmetic on compact inputs. Retain `O(B)` launch bits.
The common denominator divides the product of three denominators. Hence
`A` has `O(B+H+1)` bits, `N = O(L)` and every candidate, product and
endpoint has `O(L)` bits. Each comparison takes `O(L²)` bit operations
by schoolbook arithmetic. The search therefore takes `O(L³)` bit operations
and `O(L)` working bits in an iterative implementation. The certificate
has `O(L)` bits and its two checks cost `O(L²)` bit operations. Decimal
I/O of canonical integers fits the same bound by elementary conversion.
Count extra input text if accepting redundant digits or unreduced fractions.
These are algorithmic upper bounds; the bit estimates are a paper analysis,
not formal runtime theorems about `math/big` or the Lean kernel.

For a fixed launch, precision and integer `T`, the number of search steps
is at most logarithmic in `2+|T|`. Bit work need not be logarithmic.
For the [Go replay](README.md#run-a-direct-prediction-go-124-and-lean)
at `T = 2¹⁰⁰`, masses `1,2,5` and `p = 64`, the offset is
`7134336677672668707524229349517226858218`, with 133 comparisons.

## Changing shape (TB-20)

**Launch-only evaluation.** The [isosceles launch](README.md#a-triangle-that-changes-shape)
has rational initial data for rational `0 < μ ≤ 1`. Use only the forward
ray `t ≥ 0`. The exact half-base acceleration is
`F(x,y) = −μ/(4x²) − μx/(x²+y²)^(3/2)`. Use the positive square root.
The [inverse-square comparison](ThreeBody/EscapeBounds.lean) bounds it
between `−2μ/(1+t)²` and `−(μ/36)/(1+t)²`. Integrating twice from launch
gives two functions of the form `1+at+b log(1+t)` for the half-base.
For the base, bounding the natural logarithm below by `t/(1+t)` and
above by `t−t²/(2(1+t))` gives

```text
U = 2 + 6t,    D = μt²/(1+t)
U − 4D ≤ B(t) ≤ U − D/36.
```

The [Go command](cmd/escape/main.go) rounds outward on the `Q = 4·2ᵖ`
grid. With `μ=a/d, t=n/e`, the [Lean evaluator](ThreeBody/EscapeCertificate.lean)
uses the common denominator `36de(e+n)` and numerators
`36d(2e+6n)(e+n) − ka n²` for `k=144,1`. It floors the lower and ceils
the upper after scaling by `Q`. The kernel checks both dyadics and rejects
a gap larger than four units. Before rounding the width is `143D/36`;
rounding adds less than `2/Q`. For fixed positive mass this width grows
linearly at large times. More arithmetic precision cannot remove it.

| Common mass | Physical time | Requested bits | Rounded width | Result |
|---|---:|---:|---:|---|
| 1/16 | 1 | 3 | 4/32 | passes |
| 1 | 2⁻³³ | 64 | 4/2⁶⁶ | passes |
| 1 | 2⁻³² | 64 | 16/2⁶⁶ | fails |
| 1 | 1 | 0 | 8/4 | fails |
| 2⁻¹⁶⁸ | 2¹⁰⁰ | 64 | 1/2⁶⁶ | passes, different launch |

The last row tests large integers, not fixed-launch horizon scaling:

```sh
go run ./cmd/escape -time 1267650600228229401496703205376 -bits 64 -lean 1/374144419156711147060143317175368453031918731001856 | lake env lean --stdin
```

With `L = 1+B+H+p` as above, setup reduces one mass fraction and retains
`O(B)` bits. Each attempt and each mathematical check uses a fixed number
of arithmetic operations on `O(L)`-bit integers, including normalization
and quotient/remainder for rounding. With schoolbook arithmetic budget
`O(B²)` setup, `O(L²)` per query and `O(L²)` per check, `O(L)` working
bits and certificate bits. There is no clock inversion or trajectory
precomputation. These estimates exclude proof-assistant overhead.

**Three-measurement evaluation.** [Flight.jump](ThreeBody/EscapeLog.lean)
uses actual inputs at `s−1, rs−1, r²s−1` for `s,r ≥ 1`, targeting `r³s−1`.
For rationals the readout takes a fixed number of additions and products.
To bound the error without a logarithm oracle, choose `N ≥ 0` with
`s ≤ 2ᴺ` by bit lengths; `log s ≤ N log 2 ≤ N`. If each input is known
within `ε`, use the rational radius
`(4r+4)·96μ(2+N)/s + (4r+3)ε`, then round outward and test the width.
The arithmetic after obtaining the inputs has quadratic schoolbook cost
in their combined bit length plus `B+H+p` for a given rational grid.
No clock inversion is needed. Charge the cost of producing and validating
all three inputs **in addition**. The [worked proof](Play.lean) assumes
those measurements; the launch-only bound above cannot supply them at
unit mass. No end-to-end speedup follows from the jump alone.

## Certifying the three inputs (TB-21)

For **one fixed unit-mass launch**, [cmd/flight](cmd/flight/main.go)
produces a sequence of polynomials starting at the exact rational state.
It needs no scattering data or initial integration supplied by the caller.
The direct comparator uses the same algorithm up to the requested time.
The two routes share the same [log-time motivation](PRIOR_WORK.md#tb-21--prior-work-check-before-computing-the-three-inputs)
but use physical-time polynomials. Neither invokes a general IVP oracle.

### What is checked

Use `Q=2^work`, `S=2^e`. Each doubling `1+t ∈ [S,2S]` comprises 16
cells `t=t₀+Sh/16`, `0≤h≤1`. Times are exact; there is no clock inversion.
Propose polynomials `X,Y,b` in `h` for `x/S, y/S, 1/√(X²+Y²)`, each
with integer coefficients divided by `Q`. Go generates coefficients from
the force series, using `2Db′+D′b=0` for `D=X²+Y²`. It truncates when
coefficients become small or a degree cap is reached. **Neither choice
is an error estimate.**

The [checker](ThreeBody/FlightCheck.lean) requires `1≤X,Y≤16`, `0≤b≤2`
and bounds the coefficient absolute sums of all three residuals by `d/Q`:

```text
b²(X²+Y²) − 1
4X²(256 S X″ + X b³) + 1
256 S Y″ + 3 Y b³
```

It clears denominators `Q⁴,Q⁶,Q⁴` respectively, retaining **all** product
coefficients. [CellPoly](ThreeBody/CellPoly.lean) proves that these sums
bound the residuals throughout the cell. [CellEstimate](ThreeBody/CellEstimate.lean)
converts them to force errors, including error in the reciprocal length.
At entry, let `p₀,w` bound position and velocity errors in units `S/Q`
and `16/Q`, including the mismatch with the preceding endpoint. Require

```text
256 S w + 32 (p₀ + V) + 512 d ≤ 256 S V.
```

The maximum velocity error on the cell is then at most `16V/Q` and the
endpoint position error at most `S(p₀+V)/Q`. The factor `S` on the left
of the force equation comes from inverse-square scaling. A constant
physical-time Lipschitz estimate over the whole trajectory would lose
this improvement. [Cell.sound](ThreeBody/CellCheck.lean) relates the test
to the actual flight, starting with `x=y=1, u=3, v=7`.

The file header is `j k p work lo hi`, then four lines per cell:
`S p₀ w V d` and the three integer coefficient lists, constant first.
`[lo/Q,hi/Q]` is a closed interval. [CheckFlight.lean](CheckFlight.lean)
reads segments of `16j,16k,16k` cells. Independent residuals can run
concurrently; `walk_cons` reduces to the same ordered check by `rfl`.
The [soundness theorem](ThreeBody/FlightCertificate.lean) checks actual
endpoint times, rather than inferring them from cell counts. It applies
`Flight.jump` with `s=2^j,r=2^k` and twice the largest half-base radius.
The center stays on the `1/Q` grid. Go rounds the analytic radius **up**
to the next grid point if needed. Lean checks both endpoint inequalities
by cross multiplication, and the width separately. With `k=0` the first
observation is returned directly, without charging an extrapolation error.

### Matched queries

Both routes start from scratch. There is no launch-specific preprocessing
or stored trajectory. The jump computes its three observations in one pass;
the comparator goes to exponent `N=j+3k` with the same launch and width
requirement. `T=2^N−1`. The width column is the actual interval width
divided by `2⁻ᵖ`, rounded for display. Products count coefficient pairs
in Go's full residual convolutions per file, excluding series generation,
scalar arithmetic, serialization and the independent Lean replay.

| N | p | Route (j,k) | Work bits | Cells | Max degree | Products | File bytes | Width / budget |
|---:|---:|:---|---:|---:|---:|---:|---:|---:|
| 29 | 2 | jump (20,3) | 93 | 416 | 62 | 6,740,884 | 391,211 | 0.834 |
| 29 | 2 | direct (29,0) | 89 | 464 | 61 | 6,958,738 | 398,165 | 0.856 |
| 120 | 64 | jump (96,8) | 249 | 1,792 | 164 | 155,256,466 | 9,049,002 | 0.743 |
| 120 | 64 | direct (120,0) | 247 | 1,920 | 163 | 163,182,364 | 9,370,836 | 0.695 |
| 500 | 64 | jump (200,100) | 672 | 6,400 | 438 | 3,570,736,194 | 203,653,640 | 2.26·10⁻⁶ |
| 500 | 64 | direct (500,0) | 672 | 8,000 | 438 | 4,459,346,794 | 235,705,389 | 4.50·10⁻¹³ |

The intervals overlap in each pair. At 29 and 120, reducing `work` by
one bit failed the width test for each route. These are observed adjacent
failures, not proofs of minimal precision. The 500 experiment instead
holds `work` fixed to compare identical prefixes: the first 6,400 cells
are byte-for-byte equal. The jump saves 20% of cells and 19.9% of
residual products, but its interval is about five million times wider.
The direct route may be able to use substantially fewer work bits.

For maximum degree `D`, each cell takes `O((D+1)²)` coefficient
operations for generation and again for checking. Actual integer lengths
include powers through `Q⁶`, `S`, derivative factors and accumulated
error numerators; `work` is not the largest integer bit length.
If `L` bounds all intermediate bit lengths, budget `O((D+1)² L²)`
schoolbook bit operations per cell, plus reading/writing the file and
the final integer operations. Both programs retain the proposed cells.
These costs are conditional on the observed degrees and precisions;
there is no proof this generator meets every requested width.

### The original three measurements

At work precision 672 the three radii are below `2⁻⁴⁰⁶, 2⁻³⁰⁶, 2⁻²⁰⁶`,
respectively. For compact replay, the following integers `a` give inputs
`a/2¹⁸⁰` to the [conditional example](Play.lean). Both endpoints of
each checked base interval lie in `[a/2¹⁸⁰,(a+1)/2¹⁸⁰]`. To recover them
from the last cell of each segment, take the floor after scaling
`2S(sum(X coefficients) ± (p₀+V))/Q` by `2¹⁸⁰`, using integer coefficients.

```text
200  14089620625045442548950029887440289746944160892393003988112781161381873455808126622044584997030439289214986618809745
300  17860716042326895957011761434550266201754144102292626763365379983957349992002399045210839940065281429485334342052525906331374578709654694356355036
400  22641147411561655588686366608556935854439866790447540405295470978311128253342200436422857876010939994967430803148579961420204521107217466955364994728867245594894040533772367225
```

The program uses the full centers and radii. Both final intervals fit
inside `[a/2⁶⁴,(a+1)/2⁶⁴]` at `2⁵⁰⁰−1` with

```text
a = 345476492485987176341039529549513791724241131446037909016349349644640018514132697088971830383467712325552838182809142477320300238778974566807137296708653005125176071078307
```

### Replay and interpretation

Use the table rows as arguments, for example:

```sh
lake build
go build -o flight ./cmd/flight
GOMAXPROCS=1 ./flight -first 20 -stride 3 -bits 2 -work 93 -cert flight.txt
LEAN_NUM_THREADS=1 .lake/build/bin/checkFlight flight.txt
go test -count=1 ./cmd/flight
```

Apple M4 Pro, 48 GiB, macOS arm64, Go 1.24.1, Lean 4.36.0. Timings
exclude compilation. At exponent 29 five alternating runs per route
used one worker per program and fresh processes, including file I/O.
Elapsed seconds, median [range]:

| Route | Go | Lean | Total |
|---|---:|---:|---:|
| Jump | 0.184 [0.181–0.190] | 0.804 [0.801–0.815] | 0.988 [0.985–1.005] |
| Direct | 0.190 [0.189–0.191] | 0.798 [0.794–0.805] | 0.989 [0.983–0.996] |

There is no clear time advantage in that comparison. Both exponent-500
files also passed the compiled checker. Here are **single runs**, with
one Go worker and `LEAN_NUM_THREADS=8` for verification. Times include
file I/O; RSS is the largest resident set across the two processes.

| Route | Go | Lean | Sum | Peak RSS |
|---|---:|---:|---:|---:|
| Jump | 221.01 s | 161.65 s | 382.66 s | 1,054,801,920 B |
| Direct | 283.31 s | 173.16 s | 456.47 s | 1,121,157,120 B |

These runs overlapped other work and used the producer before adding
the product counter. The sums describe the cost of these runs, not a
reliable speed ratio. The full TB-16 protocol below is separate. To
check reproducibility without storing 439 MB in Git, the SHA-256
digests of the accepted files are:

```text
71ae6b01a6c28e098efd2c85fd47719d0451e55b2a75e27bab31d890d9eacc5f  jump500.txt
74154311bdc342dc4befb7cf06ac3f998cb35df9f26075031d22eedcc189b158  direct500.txt
```

**A limit on this jump.** [Request.jump_limit](ThreeBody/FlightCertificate.lean)
proves `4k+p+11 ≤ N` for every accepted file with `k>0`. Even with exact
samples, twice the analytic radius is greater than `2^(k+10)/2^j`.
Consequently the jump must compute more than three quarters of the
doublings. At `N=500,p=64` it can skip at most 106. This does not rule
out sharper error bounds, different grids or other predictors. The
result concerns one jump; the amplified error cannot be reset when
reusing an estimate as a new measurement.

## Recovering escape coefficients (TB-22)

**Question.** Can we obtain the scattering data of the fixed unit launch
without feeding one numerical solution into the next? [Parareal with a
ballistic coarse flow](cmd/flight/parallel.go) removes that dependence
within each round. It still solves a discretized initial-value problem
over the earlier arc. See [prior work](PRIOR_WORK.md#tb-22--from-the-launch-to-the-scattering-coefficients).

**Generation.** Write the state in TB-21 integer units. For a cell of
length `s` ticks, free motion maps `(x,u)` to `(x+su,u)`, likewise for
`y,v`. Start with this ballistic solution everywhere. Evaluate TB-21's
polynomial proposer on each current guess independently. Subtract its
ballistic endpoint to get a correction `(a,b)` per axis. The next set
of guesses is obtained by applying all prefixes of the affine maps

```text
(x,u) ↦ (x + su + a, u + b).
```

For consecutive maps, the combined correction is
`(a₁ + s₂b₁ + a₂, b₁ + b₂)`. A balanced tree supplies all prefixes
without any same-round nonlinear dependency. The Go tree traversal is
serial, with linear work; the force proposals run on worker goroutines.
Only the final proposals are certified. We charge both position and
velocity discontinuities between cells in the ordered error pass.
Neither the check nor its proof assumes convergence of Parareal.
The file is the standard TB-21 certificate: it authenticates a result,
not which algorithm generated it.

**Extraction.** Let `S=2^j` and `X,Y,Z` be the three base centers at
shifted times `S,2S,4S`, in physical units. Write the leading terms at
`t=2^n−1` as `M(n)=A+2c(2^n−1)+nD`, with `D=−2F(c,d) log 2`.
Bound the errors of all three centers relative to `M` by

```text
R = (floor(Q/S)+1)/Q
E = largest measurement radius + 96(j+4)R.
```

Here `R` rounds `1/S` strictly upward. Taking two differences gives the
following simultaneous estimates; right column entries are radii:

| Quantity | Center | Radius |
|---|---|---|
| `P=2Sc` | `P₀=Z−2Y+X` | `4E` |
| `c` | `P₀/(2S)` | `2E/S` |
| `D` | `D₀=Y−X−P₀` | `6E` |
| `A` | `X−jD₀−(1−1/S)P₀` | `(5+6j)E` |
| `d` | vertical velocity at `4S−1` (cell center estimate) | velocity radius `+ 3R` |

For `i≥0` use the anchored forecast `X+(2^i−1)P₀+iD₀` at exponent
`j+i`. Its radius is `[1+4(2^i−1)+6i]E + 96(j+i+2)R`. All readouts
are exact fractions. [Request.recover](ThreeBody/Scatter.lean) relates
these balls to actual limits and the vanishing-remainder expansion.
`verify_forecast` gives closed-interval containment for every solution
of the launch and the requested width. The executable reads and verifies
one file per batch and makes one inexpensive endpoint pass. Each extra
forecast then needs a fixed number of integer operations, on numbers
whose bit lengths include the target exponent.

**Experiment.** Use the [replay commands](README.md#recover-the-coefficients-from-launch).
The 28-sweep certificate yields the following common decimal prefixes
of the two endpoints, truncated at 18 places. Only the full intervals
are suitable for extrapolation.

| Quantity | Decimal prefix | Interval width below |
|---|---:|---:|
| `c` | 2.860691012496663718 | `2⁻¹⁹²` |
| `d` | 6.760673051253340546 | `2⁻¹⁰¹` |
| `D` | 0.052374476361296527 | `2⁻⁸⁷` |
| `A` | 2.090613918609995484 | `2⁻⁸⁰` |

The width at exponent 120 is about `2.68·10⁻²²`, or 0.495% of the
`2⁻⁶⁴` budget. The interval overlaps the independent direct and jump
TB-21 runs. At 127 the width consumes 63.3% of the budget; 128 fails.
The same coefficient extraction on an ordinary sequential file
(`-sweeps 0`) gives overlapping intervals for all four parameters.

Both methods produce 1,696 cells, maximum degree 179, file size
10,459,706 bytes, and 172,606,424 coefficient products in the final
residual pass. The following are single elapsed observations on the
TB-21 machine, with concurrent load, including file I/O and checking
one extra exponent (120). Worker counts are Go/Lean.

| Method | Workers | Fine proposals | Generate | Check | Sum |
|---|---|---:|---:|---:|---:|
| Sequential | 1/8 | 1,696 | 6.26 s | 7.35 s | 13.61 s |
| Global, 28 sweeps | 8/8 | 47,488 | 12.77 s | 7.36 s | 20.13 s |

Twenty sweeps also passed at exponent 120. Sixteen failed the initial
width test. For `j=32, work=136, p=8`, one and four sweeps failed,
eight passed the initial test but missed exponent 40, and twelve
passed at 40. The sweeps are sequential in iteration number. They
repeat proposal work, but not the expensive residual checks. They
store guesses, the scan tree and the final polynomials; earlier
polynomials need not be retained. There is no demonstrated speedup.

**Two different limitations.** `Request.forecast_limit` proves every
accepted extra query satisfies `i+p+10 ≤ j`: even exact measurements
leave `E ≥ 384/S`, and the forecast width is at least `2·2^i E`.
For target exponent `N=j+i` this forces `2j ≥ N+p+10` for this
certificate. Independently of our numerical method,
`Flight.fixed_coefficients` proves any single fixed affine-plus-log
model with eventually bounded absolute error must have the exact slope
and log coefficient, for all common masses `0<μ≤1` in this family.
It does not forbid computing more digits per query, and constant
offset error alone stays bounded.

## Expanding in gravity (TB-23)

The question here is whether a perturbation at zero gravity reaches
the unit launch, **including at infinity**. For this one isosceles
family the answer is yes. The functions being expanded are determined
by the launch; no TB-21 or TB-22 data enter their construction. See
[prior work](PRIOR_WORK.md#tb-23--expansion-in-gravitational-coupling).

### Why the series reaches one

Write `F` for the **vector** of reduced accelerations at unit coupling.
For complex `z` start with `v₀=(3,7)` and repeat the following substitution
as an operation on functions, with physical time `t≥0`:

```text
Xₙ(t) = ((1,1) + ∫₀ᵗ vₙ(s) ds)/(1+t)
vₙ₊₁(t) = (3,7) + z ∫₀ᵗ F(Xₙ(s))/(1+s)² ds.
```

1. [Force bounds](ThreeBody/CouplingForce.lean) and
   [Picard iteration](ThreeBody/CouplingPicard.lean). Suppose the
   velocity components differ from free motion by at most 1 and 2.
   At `r=t/(1+t)` the normalized positions `X,Y` then differ from
   `1+2r,1+6r` by at most `r,2r`. Consequently `|X|≥1` and
   `Re(X²+Y²) ≥ (6/5)²(1+3r)²`. The complex square root is regular.
   For `|z|<2` the two acceleration bounds are `4,8` divided by
   `(1+4t)²`. Integrating gives back the assumed velocity bounds.
2. [Parameter integration](ThreeBody/CouplingIntegral.lean) and
   [convergence](ThreeBody/CouplingLimit.lean). Each iterate is
   holomorphic in `z`. The force Lipschitz constant 2000 suffices
   on the normalized domain. With `W=exp(8000t/(1+t))` a difference
   bounded by `bW` becomes at most `bW/2` in one substitution.
   `W≤exp(8000)` gives uniform convergence on the whole ray but a
   poor practical iteration bound. [Real identification](ThreeBody/CouplingReal.lean)
   shows agreement with every reduced flight at `0<μ≤1`.
3. [Complex tail](ThreeBody/CouplingTail.lean). The limiting velocity
   `C` has error `≤8/(1+t)` at time `t`. Put `P=z F(C)` and
   `H=lim(q(t)−tC+P log(1+t))` for the unscaled position pair `q`.
   The adjusted velocity differs from `C` by at most
   `48000(1+log(1+t))/(1+t)²`. Its integral gives the uniform
   position allowance `48000(2+log(1+t))/(1+t)`. Thus both limiting
   operations preserve holomorphy. In TB-22 notation `C=(c,d)`,
   `D=−2Pₓ log 2`, `A=2Hₓ`. The sharper real remainder from TB-20
   still applies.
4. [CouplingSeries](ThreeBody/CouplingSeries.lean). In the maximum
   norm the bounds on `C,P,H` are `10,1,96001`. Cauchy estimates on
   circles approaching radius 2 from below give `M/2ⁿ` for coefficient
   `n` of a function bounded by `M`. The tails from index `N` on
   `|z|≤1` are therefore bounded by `20,2,192002` times `2⁻ᴺ`,
   respectively. These are vector bounds: double the offset error for
   the base. The radius is a lower bound; no singularity at 2 is claimed.

### What a coefficient costs

`finite_velocity` and `finite_arc` prove that index `n` needs just `n`
substitutions. The difference from the limiting velocity **function of
time** is bounded by `8·2000ⁿ|z|ⁿ⁺¹`. This is useful near zero: Cauchy's
estimate on shrinking circles makes the first `n+1` coefficients agree
exactly. At unit coupling use the geometric Taylor tail above instead.

For the scattering coefficients, `recover_speed` bounds the errors of
using order `n` from `vₙ(s)` and `z F(vₙ(s))` by `8,32000` times
`2⁻ⁿ/(1+s)`. For `H` use the order-`n` position at `t`, subtract
`t` times that velocity estimate and add `log(1+t)` times that force
estimate. `recover_offset` bounds its error by

```text
2⁻ⁿ [48000(2+log(1+t))/(1+t) + (8t+32000 log(1+t))/(1+s)].
```

Taking `s=(1+t)²` makes both contributions vanish. All integrals so
far are exact mathematical operations. [The first velocity correction](ThreeBody/CouplingImpulse.lean)
reduces to radicals by integrating the free-line force.

For a single finite-time query `direct` bypasses scattering altogether:
the exact base series has error at most `4(1+10t)2⁻ᴺ`. If `1+t≤2ᵏ`,
`launch_query` takes `N=k+p+8` terms. An evaluator within `2⁻ᵖ/4`
of the finite sum gives a center whose radius `2⁻ᵖ/2` encloses the base
of **every** Newtonian solution of the specified launch on `[0,t]`.
Thus `k=120,p=64` needs at most 192 terms under this rule. The term
count does not bound the bit cost of evaluating nested integrals.

### Numerical cross-check

[Go](cmd/coupling/main.go) uses `r=t/(1+t)` so the normalized free
position is `(1+2r,1+6r)`. For order `n≥1` let `g` be order `n−1`
of `F` applied to the normalized position. Changing variables in
the integrated equations gives the numerical recipe

```text
Xₙ(r) = ∫₀ʳ (r-s)/(1-s) g(s) ds      (here n denotes Taylor order)
Cₙ = ∫₀¹ g(s) ds,   Pₙ = g(1)
Hₙ = −∫₀¹ s/(1-s) [g(s)−g(1)] ds.
```

The last formula subtracts the constant force term before taking
the endpoint limit. Indeed a constant `g(1)` contributes exactly
`g(1)(t−log(1+t))` to unscaled position. The implementation computes
only the horizontal component of `H`. It integrates the position
kernel exactly for piecewise constant forces and uses midpoint
quadrature for the subtracted offset. The `m` panel boundaries are
`u²(3−2u)` for `u=i/m`. Each order uses linear prefix sums for
integration, with no feedback from the current order into its force.
With ordinary series products the work is `O(m·degree²)` float
operations and storage `O(m·degree)`. This represents lower-order
functions across the interval, not just a few scalar coefficients.

```sh
go run ./cmd/coupling -degree 12 -panels 262144 -coupling 1
```

Absolute discrepancies of the printed sums from TB-22 (maximum
distance to either endpoint, rounded for display):

| Degree | Panels | c | d | D | A |
|---:|---:|---:|---:|---:|---:|
| 1 | 16384 | 2.97e−3 | 4.44e−3 | 4.45e−3 | 1.12e−4 |
| 4 | 16384 | 4.08e−7 | 3.82e−7 | 2.77e−6 | 5.83e−6 |
| 8 | 16384 | 5.78e−10 | 9.82e−10 | 1.72e−10 | 6.81e−10 |
| 12 | 1024 | 1.46e−7 | 2.50e−7 | 4.98e−9 | 3.56e−8 |
| 12 | 4096 | 9.10e−9 | 1.56e−8 | 3.11e−10 | 2.37e−9 |
| 12 | 16384 | 5.68e−10 | 9.78e−10 | 1.94e−11 | 1.58e−10 |
| 12 | 65536 | 3.55e−11 | 6.11e−11 | 1.22e−12 | 1.05e−11 |
| 12 | 262144 | 2.23e−12 | 3.82e−12 | 8.46e−14 | 7.25e−13 |
| 20 | 16384 | 5.68e−10 | 9.78e−10 | 1.94e−11 | 1.57e−10 |

At fixed mesh, increasing degree eventually stops helping. The
finest run took 0.18 s and 215,416,832 bytes maximum RSS in one local
observation of the compiled binary. This is a floating-point comparison
against independent certified values, **not** a certified solver timing.
It supplies neither a verified mesh/roundoff budget nor a demonstrated
speedup at matched precision. In particular a small error in `c` is
multiplied by `2t` in the base prediction.

## Power-log recurrence (TB-24)

For the **unit** changing triangle there is a series with no quadrature,
no time mesh and no fitted coefficients. Its terms differ from TB-23.
Start from `x=y=1`, set the initial velocities to `(5−2w,5+2w)` and
multiply gravity by `w`. We expand at `w=0` and evaluate at `w=1`.
The zeroth-order position is now `(U,U)` with `U=1+5t`. This choice
makes the zeroth-order normalized leg length constant, `√2`.
See the [prior-work comparison](PRIOR_WORK.md#tb-24--algebra-instead-of-mesh-integration).

### Why the new series converges

The TB-23 disk cannot simply be reused after changing velocities.
[TB-24's original disk](https://github.com/stefan-ernst/three-body/blob/4d06a5bf2854fcf91b8247f470df642679d55660/ThreeBody/DeformDisk.lean)
used `w=21z/40`, `|z|<2`,
so the unit endpoint is `z=40/21`. The velocity components stay
within `1/2,21/20` of their respective complex launch values. Indeed,
write `r=t/(1+t)`, `a=1+4r`, `d=2wr`. For positions divided by `1+t`,
the centers are `a−d,a+d` and errors are bounded by `r/2,21r/20`.
The center squares add to `2a²+2d²`; keeping this cancellation gives
`Re(X²+Y²) ≥ (7/5)²(1+2r)²` even after allowing for both errors.
The resulting physical acceleration bounds are `3/2,63/20` divided
by `(1+3t)²`. Their integrals reproduce the velocity radii. A first
attempt with absolute, time-independent majorants for the mean and
difference coordinates grew beyond its domain even at `w=1`; that
failure was a limitation of the estimate.

[DeformFlow](ThreeBody/DeformFlow.lean) applies the shared Picard
and scattering limit theorems. At the endpoint the integral equation
coincides with TB-23, so uniqueness identifies both the solution and
the data at infinity. For the first **N** exact terms (orders `0..N−1`),
the common Cauchy tail factor is `21(20/21)^N` times the disk bound.
[The original `distance` and `scattering_tail`](https://github.com/stefan-ernst/three-body/blob/4d06a5bf2854fcf91b8247f470df642679d55660/ThreeBody/DeformReadout.lean)
gave these absolute bounds, with the maximum norm for pairs.
[TB-25](#sharper-bounds-and-faster-products-tb-25) improves all four.

| Output | Bound divided by `(20/21)^N` |
|---|---:|
| base `2x(t)` for every solution on `[0,t]` | `42(1+10t)` |
| velocity pair `C` | `210` |
| force pair `P` | `21` |
| offset pair `H` | `2016021` |

These are sufficient bounds, not estimates of the actual radius.
For example at degree 48 the speed allowance still exceeds 19.
For `1+t≤2^k`, reserving `2^(−p−2)` for truncation of the base
suffices if `1680·2^(k+p)·(20/21)^N≤1`. At `k=120,p=64` this
rule gives 2,767 terms (checked by rational comparison), versus
192 terms with the original nested integrals. The logarithmic term
count alone says little about practical cost.

### What replaces integration

Let `Q=(x,y)/U`, `s=log U`, `V=(x′,y′)/5` where the primes on `x,y`
are physical-time derivatives. Write subscripts for powers of `w`.
At order zero `Q₀=V₀=(1,1)`. For `n≥1` take `g=[w^(n−1)] F(Q)`,
with `F` the unit reduced acceleration. Then

```text
dVₙ/ds = exp(−s) g/25,     dQₙ/ds + Qₙ = Vₙ.
Qₙ(0) = 0,    V₁(0) = (−2,2)/5,    Vₙ(0) = 0 for n>1.
```

Store each order in rows `exp(−js) s^k`, `0≤k≤j≤n`. Products add
the indices. For each positive row `j`, descending in `k` gives

```text
V[j,k] = ((k+1)V[j,k+1] − g[j−1,k]/25)/j
Q[j,k] = ((k+1)Q[j,k+1] − V[j,k])/(j−1)       (j≥2).
```

Missing coefficients are zero. Set `V[0,0]` by the velocity at launch.
Then `Q[0,0]=V[0,0]`. The exceptional row `j=1` satisfies
`Q[1,1]=V[1,0]`; choose `Q[1,0]` to make the sum at launch zero.
This resonance is why a logarithm appears.

The Lean proof uses physical-time primitives. [`prim_jet`](ThreeBody/CouplingIntegral.lean)
commutes arbitrary parameter derivatives with integration on finite
arcs. [`Rows.reduce`, `kick` and `drift`](ThreeBody/PowerLog.lean)
prove the two solves stay in the finite basis, including the resonant
case. [`Known`](ThreeBody/PowerLogJet.lean) uses Leibniz products,
`q·q⁻¹=1` near zero and `R²=X²+Y²` to recover each new inverse and
root derivative. [The normalized force](ThreeBody/DeformForce.lean)
has no division by a vanishing leading term. [The order induction](ThreeBody/DeformRows.lean)
proves the finite representation for every order of the actual path.
The scalar field `K` is the subfield of `ℂ` generated by the positive
real `√2`. The factors `target^n/n!` turn the Lean derivatives in `z`
into ordinary coefficients in `w` at the unit endpoint.

For either coordinate, read `a,b,l` from slots `(0,0),(1,0),(1,1)`.
Multiplying by `U` leaves `aU+b+l log U` plus terms tending to zero.
[`algebraic_scattering`](ThreeBody/DeformReadout.lean) proves `a,b,l∈K`
and identifies the corresponding **order** of the three scattering series:

```text
Cₙ = 5a,       Pₙ = −l,       Hₙ = a+b+l log 5.
```

The last conversion uses `log U−log(1+t) → log 5`. Summing and taking
the horizontal component gives `D=−2Pₓ log 2`, `A=2Hₓ`. Thus one
logarithm of the requested time suffices for a finite position sum;
the scattering formulas use only fixed logarithms.

### Checks and cost

```sh
go run ./cmd/powerlog -degree 48 -time 1
go test -count=1 -v ./cmd/powerlog
go run ./cmd/flight -first 1 -work 160 -bits 80 -cert one.txt
lake exe checkFlight one.txt
```

[Go](cmd/powerlog/main.go) convolves ordinary coefficients and uses
`q b′=α q′ b` in the embedding variable for inverse powers `b=q^α`.
Lean verifies the mathematical reduction, not this float64 code or its
rounding. Maximum discrepancy of each printed decimal from the two
endpoints of its independent TB-22 interval, or TB-21 for `B(1)`:

| Degree | c | d | D | A | B(1) |
|---:|---:|---:|---:|---:|---:|
| 4 | 3.22e−3 | 1.85e−3 | 5.57e−3 | 3.41e−4 | 9.80e−4 |
| 12 | 4.51e−6 | 1.14e−7 | 2.36e−5 | 3.71e−5 | 1.29e−7 |
| 24 | 5.31e−10 | 2.69e−13 | 6.84e−9 | 2.01e−8 | 4.33e−13 |
| 32 | 1.58e−12 | 2.53e−16 | 3.01e−11 | 1.06e−10 | 8.43e−16 |
| 48 | 3.18e−16 | 2.53e−16 | 5.80e−16 | 2.62e−15 | 8.43e−16 |
| 64 | 3.18e−16 | 2.53e−16 | 3.70e−18 | 1.50e−17 | 8.43e−16 |

The discrepancy mixes truncation and floating error. To inspect
cancellation separately, the test divides the sum of absolute monomial
contributions to `Qₙ,x(1)` by the absolute signed sum. The observed
ratios at orders 12, 24, 36 and 48 are `835,1.26e5,1.47e7,2.09e7`.
At order 48 the terms total `3.41e−15` in absolute value but their
computed sum is `1.63e−22`. This does not measure errors already
incurred when constructing the coefficients.

Through degree `m` the dense arrays use `O(m³)` numbers per series.
Direct products of two orders use at most `O(m⁴)` scalar operations;
`O(m²)` order pairs give `O(m⁶)` setup. One evaluation of all orders
uses `O(m³)` arithmetic, or `O(m²)` after collecting equal slots once.
The CLI prints all prefixes separately. With Go 1.24.1 on Apple M4 Pro,
`GOMAXPROCS=1`, five compiled runs including startup and output at `t=1`
gave median elapsed times `0.29 s` (0.15–0.55) for degree 48 and
`1.15 s` (0.82–2.62) for degree 64. Peak RSS across runs was
6,291,456 and 9,273,344 bytes respectively (`/usr/bin/time -l`).
These measurements do not establish a certified speedup. Exact field
operations still cost bits, and a verified evaluator would need to
enclose the logarithm and control cancellation and absolute error.

## Sharper bounds and faster products (TB-25)

The same unit launch and the same power-log coefficients admit a
larger **proved** deformation disk. We also changed how the Go code
multiplies coefficients. These improvements address different costs.
See the [comparison with earlier work](PRIOR_WORK.md#tb-25--sharper-bounds-and-faster-products).

### Truncation

[DeformDisk](ThreeBody/DeformDisk.lean) now takes `w=2z/3`, `|z|<2`
and `target=3/2`. The velocity errors about the free launch are at
most `9/20,3/4`. As above put `r=t/(1+t)`, `a=1+4r`, `d=2wr`.
Charging both center norms `a+|d|` lost too much in the first search.
Instead `|a±d|≤a±Re d+3r/4` by squaring, since `|d|≤8r/3` and
`0≤r≤1`. Combining these signed bounds with
`Re(d²)=2(Re d)²−|d|²` and completing a square gives

```text
Re(X²+Y²) ≥ 2 + (27/2)r + 5r² = q,    |X| ≥ 1 + (53/60)r.
```

For the inverse cube use `|L|³ ≥ q(1.41+3.1r)`, keeping the quadratic
factor. The base contribution `1/(4|X|²)` is at most `0.3/(1+r)²`;
each leg ratio `|X|/|L|³, |Y|/|L|³` is at most `(3/8)/(1+r)²`.
Including the coupling, the physical acceleration bounds are
`(9/10,3/2)/(1+2t)²`. Integrating recovers the asserted velocity
radii. This works uniformly through infinity without subdividing time.

[DeformFlow](ThreeBody/DeformFlow.lean) identifies the same endpoint
and gives the new Cauchy factor `4(3/4)^N`. After `N` terms (degree
`N−1`), [distance and scattering_tail](ThreeBody/DeformReadout.lean)
bound absolute errors by `(3/4)^N` times `8(1+10t)` for the base,
`40` for velocity, `4` for pull and `384004` for offset. At degree 48
the speed allowance drops from over 19 to about `3.02·10⁻⁵`.

For `1+t≤2^k`, `Deform.query` checks `320·2^(k+p)·3^N ≤ 4^N`.
If the finite sum for the base is evaluated within `2^(−p−2)`, the
interval of radius `2^(−p−1)` about that evaluation encloses every
solution's base on the specified launch at the requested time.
Sufficient counts for `p=64`:

| k | TB-24 | TB-25 | TB-23 (integral coefficients) |
|---:|---:|---:|---:|
| 1 | 1,076 | 177 | 73 |
| 120 | 2,767 | 464 | 192 |
| 500 | 8,165 | 1,379 | 572 |

[Play.lean](Play.lean) checks both 464 and the failure of 463 for
the middle TB-25 test. Failure only means this sufficient rule does
not apply. The CLI stops at degree 128 and does not meet the finite
arithmetic hypothesis for these examples.

### Packed Fourier products

For requested degree `m`, round the stride `M` up to the next integer
with no prime factors other than 2, 3 and 5. Encode slot `(j,k)` at
`M(j−k)+k`. Products for force order `n` combine orders `a+b=n<m`.
Both nonnegative output digits sum to at most `n`, so neither carries,
and the index is below `M²`. This is why a single length-`M²` cyclic
transform suffices. [Grid.no_wrap and Grid.product](ThreeBody/PowerLogDFT.lean)
prove the slot correspondence and equality to direct convolution for
arbitrary finite input tables using exact complex arithmetic.

[Go](cmd/powerlog/fft.go) transforms both positions at each order,
stores the real-input half spectra, computes the squares, inverse
powers and forces there, and inverse-transforms both forces before
the triangular solves. Gonum's inverse requires division by `M²`.
The `O(m)` transforms cost `O(m³ log m)` arithmetic and `O(m²)`
order pairs each cost `O(m²)` pointwise arithmetic. Total setup is
`O(m⁴)` with `O(m³)` storage; the order dependence remains sequential.
These counts assume fixed-cost arithmetic. Lean proves the product
identity, not the operation counts, the FFT library or its rounding.

```sh
go run ./cmd/powerlog -method fft -degree 64 -time 1
go test -count=1 -v ./cmd/powerlog
go test -run '^$' -bench '^BenchmarkExpand$' -benchmem -benchtime=300ms -count=5 -cpu=1 ./cmd/powerlog
```

Go 1.24.1, darwin/arm64, Apple M4 Pro. Five samples per method,
median and range in ms. Each operation constructs fresh tables including
FFT setup. Timing excludes CLI startup, queries and printing. Allocation
is total bytes per operation, not peak RSS.

| Degree | Direct ms | FFT ms | Direct / FFT | Direct bytes | FFT bytes |
|---:|---:|---:|---:|---:|---:|
| 12 | 0.079 (0.077–0.083) | 0.147 (0.146–0.149) | 0.54 | 53,616 | 123,920 |
| 24 | 1.76 (1.67–1.84) | 1.53 (1.46–1.64) | 1.15 | 305,136 | 859,408 |
| 32 | 7.64 (7.40–7.99) | 4.13 (3.60–4.35) | 1.85 | 664,176 | 2,147,600 |
| 48 | 59.16 (56.47–59.88) | 18.25 (16.99–19.15) | 3.24 | 1,998,960 | 6,429,968 |
| 64 | 329.24 (320.34–339.41) | 58.42 (57.56–59.21) | 5.64 | 4,464,240 | 17,760,528 |

The direct method remains the default. At degree 48 both methods
printed identical final values for `c,d,D,A,B(1)`, within `3·10⁻¹⁵`
of the independent TB-21/22 interval endpoints. At degree 64 the
relative difference of the two order-64 coefficient tables (combined
L1 norm divided by the direct norm) was `3.48·10⁻¹³`. Cancellation
can amplify discrepancies: with degree 48, the normalized horizontal
order-48 contribution at `t=1` was `1.63·10⁻²²` direct versus
`7.05·10⁻²²` by FFT. The comparison does not determine which is more
accurate. This is a speedup in float64 setup at equal degree, not a
comparison of certified physical-time queries at equal width.

## Checked power-log predictions (TB-26)

The input is the same unit isosceles launch, with base `2x`. The
[Go producer](cmd/powercert/main.go) makes one formula, independent of
the query. [Lean](ThreeBody/PowerCertificate.lean) validates that formula
against the physical equations. The result is a **partial evaluator**:
if both `inspect` and `query` succeed, every solution on `[0,t]` has
its base in the printed interval of width at most `2⁻ᵖ`. There exists
a global solution of the launch. The theorem takes arbitrary integer
tables; its assumptions do not mention Go, a convergence rate, or the
accuracy of the coefficients. This bypasses the finite-sum evaluation
hypothesis of TB-25 rather than proving it term by term.

### One check for the whole forward ray

Go uses direct products in TB-24's recurrence. With degree `m` and
work setting `w` it uses scale `Q·2^(m+2)`, `Q=5·2^w`, truncating
integer quotients toward zero. It accumulates the binomial shift with
an additional denominator `2^m` before reducing to scale `Q`. A file
contains `Q`, then three integer tables, each preceded by its row count.
Row `i` lists the coefficients of `h^i` in ascending powers of `l`.
Trailing zeros can be omitted. The CLI limits are `1≤m≤160`,
`1≤w≤4096`, and `0≤p≤4096`. They are not feasibility guarantees.

For `U=1+5t`, put `h=2/U−1`, `l=2 log(U)/U`. For all real `t≥0`,
`|h|≤1`, `0≤l≤1`. Therefore the sum of absolute coefficients bounds
the absolute value of any table. [PowerTable](ThreeBody/PowerTable.lean)
also proves the exact chain rule for `D=d/d log U`:

```text
D = −(1+h) ∂h + (1+h−l) ∂l.
```

In real units, the first two tables `P` give `2q/U=a+b l+(1+h)P`
for `q=x,y`. Lean reconstructs `a,b` to impose `q(0)=1` and the
respective speeds 3 and 7 **exactly**, even for rounded tables.
With `W=b+DP` we have `2q'/5=a+(1+h)W`, `U²q''=25(DW−W)`.
Write `X=2x/U`, `Y=2y/U`, `A=U²x''`, `B=U²y''` for the candidate,
and `z` for its proposed inverse normalized leg. The checker forms
all signed products before taking norms, without dropping high orders:

```text
R = z²(X²+Y²)−1
F = X²(A+4Xz³)+1
G = B+12Yz³
```

The file supplies neither a tolerance nor an answer. `inspect` computes
an integer `d` bounding each coefficient norm by `d/Q`, checks the
normalization and verifies `1≤X,Y≤16`, `0≤z≤2` and candidate speeds
at least 2. [PowerCurve](ThreeBody/PowerCurve.lean) reuses TB-21's
inverse-length residual and scaled forces. The physical acceleration
defects are bounded by `2048(d/Q)/(1+2t)²`. Both true and proposed
coordinates are at least `1+2t`. [PowerStability](ThreeBody/PowerStability.lean)
controls the maximum weighted velocity error on each compact interval
using `exp(12t/(1+2t))≤4096`. The resulting **base** error is at most
`2²⁴ t d/Q`, with no time mesh. This single allowance includes launch
correction, deformation truncation and all coefficient arithmetic.

For natural time `t`, [PowerRead](ThreeBody/PowerRead.lean) evaluates
the log using `s=⌊log₂ U⌋+1`, `n=p+32` and the first `n` terms of
`−log(1−x)` at `1/2` and `1−U/2^s`. Mathlib gives an error at most
`2⁻ⁿ` at either argument. The rounded `l` must be in `[0,1]`; its
error is at most `e=2(s+1)/(U·2^n)+1/Q`. Exact rational Horner
evaluation and one final rounding give total radius

```text
2²⁴ t d/Q + U ‖∂l X‖₁ e + 1/Q.
```

The proof is for the parsed data and printed rational expressions.
Check the query header. In particular a small observed residual or
a plausible decimal estimate alone is not a passing width check.

### Cancellation and cost

```sh
go build -o ./powercert ./cmd/powercert
go build -o ./flight ./cmd/flight
lake build checkPower checkFlight
export GOMAXPROCS=1 LEAN_NUM_THREADS=1
./powercert -degree 48 -work 96 -time 1 > power.txt
.lake/build/bin/checkPower --timing power.txt 1 8
./flight -first 1 -bits 8 -work 96 -cert seq.txt
.lake/build/bin/checkFlight seq.txt
```

The optional `-time` reports the unshifted fixed-point series on stderr.
At `t=1`, both `w=96` and `160` gave normalized horizontal order 48
of `−1.76875249523·10⁻²⁴` versus an absolute term sum `3.40829·10⁻¹⁵`
(ratio `1.93·10⁹`). Both TB-25 float64 values had the opposite sign.
Agreement between the higher precisions is a diagnostic, not a proof
of this coefficient. At degrees 16, 24, 32 and 48 a `w=128` pilot
gave about `12.0,18.0,24.0,36.2` bits in `−log₂(d/Q)`. Degree 24
failed `t=1,p=8`. The stability allowance alone costs 24 bits of
radius at `t=1`, before converting radius to width.

Direct setup needs `O(m⁶)` integer arithmetic operations and `O(m³)`
coefficient slots. Inspecting a dense formula by ordinary bivariate
products takes `O(m⁴)` integer operations; support after rounding
can be much smaller. Readout uses `O(m²)` rational Horner operations
plus log series and width checks. Operand sizes matter: powers in the
log sum and denominators during Horner evaluation grow with the time
encoding and precision. These are arithmetic counts, not bit bounds.
No proved stopping rule relates `(m,w)` to acceptance for all `(t,p)`.

### Matched physical queries

Apple M4 Pro, darwin/arm64, Go 1.24.1, Lean 4.36.0, one worker each.
For the following pilot use `t=2^j−1`, the indicated `p`, power-log
`-degree m -work 96`, and sequential `-first j -bits p -work w`
without a jump. Timing omits compilation and the optional Go diagnostic.
Both methods must enclose the **same physical distance** to the same
absolute tolerance. Actual widths can differ. All five pairs passed
an independent exact rational check for width and overlap.

| `t` | `p` | `m` | Power width | `w` sequential | Sequential width | Certificate bytes, power / sequential |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 8 | 48 | 4.258e−4 | 44 | 1.749e−3 | 18,937 / 6,400 |
| 3 | 12 | 56 | 1.892e−5 | 56 | 2.264e−4 | 18,835 / 17,018 |
| 15 | 16 | 64 | 1.383e−6 | 71 | 1.120e−5 | 18,516 / 45,967 |
| 1 | 32 | 80 | 1.941e−11 | 70 | 1.638e−10 | 18,332 / 13,668 |
| 1,048,575 | 12 | 80 | 2.036e−5 | 90 | 2.351e−4 | 18,332 / 293,019 |

Wall seconds for separate producer and checker processes, including
startup and file I/O. Peak resident memory in decimal MB by
`/usr/bin/time -l`, producer / checker. For the first power row and
all sequential rows use medians of five runs; other power rows are
single observations. The last two rows charge the same generation to
each query. Work settings were selected in pilots; these timings are
for successful replays, not a search for sufficient precision.

| `t,p` | Power Go + Lean (s) | Sequential Go + Lean (s) | Power peak MB | Sequential peak MB |
|---|---:|---:|---:|---:|
| 1,8 | 3.412 + 6.753 | 0.0084 + 0.0203 | 27.3 / 97.1 | 6.4 / 4.6 |
| 3,12 | 8.223 + 7.055 | 0.0139 + 0.0441 | 40.3 / 103.0 | 8.8 / 5.0 |
| 15,16 | 18.157 + 6.950 | 0.0255 + 0.1080 | 54.3 / 101.0 | 9.4 / 5.7 |
| 1,32 | 65.644 + 6.461 | 0.0128 + 0.0458 | 108.2 / 96.1 | 8.3 / 5.5 |
| 1048575,12 | 65.644 + 6.505 | 0.1391 + 0.6180 | 108.2 / 96.1 | 11.0 / 7.7 |

At `t=1,p=8` power-log median combined time was 10.161 s
(10.121–10.223), against 0.0285 s (0.0277–0.0336). Even at
`-work 96` for both, sequential took 0.103 s (0.102–0.109) and
returned a much narrower interval. At the largest time, sequential
took 0.757 s (0.748–0.766) against about 72 s for power-log.
Higher-work sequential replays (`w=96` for the first three,
`160` for the last two) produced intervals inside the power-log ones.

For **reused** queries, pass several `TIME BITS` pairs after the file.
With `--timing`, `inspect_ns` includes parsing and validating once;
`query_ns` includes rational evaluation and width checking, excluding
printing. Repeating each pair five times in one process gave median
query times of 1.59, 1.61, 1.70, 1.69 and 1.72 ms respectively
(overall range 1.55–1.85 ms). Inspection took 6.44–7.15 s. The
degree-80 proposal has `d=229178353325`, `Q=5·2^96`. Its three
trimmed tables have only 1,624 entries, versus 1,698 at degree 48:
support after summation and rounding need not increase with degree.

```sh
./powercert -degree 80 -work 96 > far.txt
.lake/build/bin/checkPower --timing far.txt 1 32 1048575 12
./flight -first 20 -bits 12 -work 90 -cert seq.txt
.lake/build/bin/checkFlight seq.txt
```

SHA-256 of `far.txt`:
`1bb4c7c30c726c8b566e73615a3c834d92ed881e76de965eddd769c83b7f1395`.
One inspected formula can answer multiple requests without walking
the intervening orbit. This does not establish a batch speedup over a
sequential solver that also shares work. These five cases do not
measure asymptotic scaling or meet the full TB-16 protocol.

## Shooting from infinity (TB-27)

**Question.** Can we pay for a single power-log table instead of the
whole deformation history? The outgoing velocities and offsets are
not inputs. The [Go solver](cmd/powercert/shoot.go) guesses them from
the free launch and fits the four initial conditions. The same Lean
residual check as TB-26 decides whether the proposal works.

### Four parameters and one table

Use `U=1+5t`, `s=log U`, `Z=(x,y)/U`. Write a trial through row `m`
as `Z=Σ U^(−j) Pⱼ(s)` with `deg Pⱼ≤j`. Since the physical force `F`
is homogeneous of degree `−2`, the equation for a row is

```text
(∂s−j)(∂s+1−j) Pⱼ = [U^(−j+1)] F(Z) / 25,   j≥1.
P₀ = A,   P₁ = C − s F(A)/25.
```

This is the Chazy recurrence in the shifted clock, grouped by total
degree; see [prior work](PRIOR_WORK.md#tb-27--fitting-one-expansion-at-infinity-to-launch).
The right side uses only earlier rows. For `j≥2` solve both factors
from highest log degree down. Compute inverse powers from
`q b′=α q′ b` in the formal inverse-power variable at fixed `s`.
For each trial we start from `A,C` and compute all higher rows, with
no time integration. In particular one must divide by the **trial**
leading squared length in the inverse-power recurrence.

At `U=1`, each coordinate has position `Σ Pⱼ(0)` and velocity
`5 Σ ((1−j)Pⱼ(0)+Pⱼ′(0))`. The fit starts from
`(A,C)=(3/5,7/5,2/5,−2/5)` in coordinate pairs. Let `v` be the two
velocity discrepancies divided by five and `r` the two position
discrepancies. The residual vector `(v,r−v)` has identity Jacobian for
free motion. Use inverse Broyden updates starting with that identity;
increase degree from 12 by doubling, capped at `m`. Retain the inverse
approximation but start a new secant sequence at each degree. At most
32 trial tables per stage; a singular update, an out-of-range trial or
failure to meet the fitting tolerance can stop generation. The tolerance
uses a fixed-point bit-length gap of `min(w,degree+8)`; this is only
a heuristic. The final independent check is what matters.

`-method raw` uses the truncated trial directly. For `-method shoot`,
average partial sums of that trial with cutoff `1+Binomial(m−1,3/4)`.
In other words, rows 0 and 1 are unchanged and each higher row `j`
gets the exact weight

```text
Σ_{i=j−1}^{m−1} choose(m−1,i) 3^i / 4^(m−1).
```

The mean is computed deterministically, never by sampling. Apply the
weights after generating the rows, also to the final inverse-length
table generated from the **unaveraged** trial. This distinction matters
because the force is nonlinear. Shooting uses `Q=5·2^w` and 16 extra
working bits. The default `-method deform` retains TB-26's `m+2`
guard bits. No method passes its fitted constants to Lean.

Dense convolution for one trial uses `O(m⁴)` arithmetic operations:
row pairs `i+j≤m` cost `O((i+1)(j+1))` each. The same bound holds
after summing the geometrically increasing stages with the fixed
iteration cap; live tables use `O(m²)` slots. This compares with
`O(m⁶)` and `O(m³)` for direct deformation. It prices **attempts**,
not guaranteed accepted answers, and does not bound bit complexity.

### What Lean certifies

[Proposal.trajectory](ThreeBody/PowerCurve.lean) gives errors at most
`2²³ d/Q` in **each velocity** on the whole ray, where `d` is the
inspection defect. The nonconstant part of the trial velocity is a
bounded polynomial times `2/U`, so it vanishes. For either displacement
table `P` in integer units, the corresponding limiting velocity is in
the interval with center `5(Q−P(1,0))/Q` and radius `2²³ d/Q`.
[Proposal.verify_speeds](ThreeBody/PowerCertificate.lean) proves this
for every `Flight 1`, including existence of the two limits. It works
for any accepted file, even if no time query is requested.

`Proposal.horizon` proves the following necessary condition on every
successful query, independent of the number of log terms:

```text
2²⁵ t d 2^p ≤ Q.
```

`checkPower` rejects a violation before rational evaluation. Passing
this screen is insufficient: the log and rounding terms also count.
It bounds this checker's reach, not the actual error of the formula.

### Replays

```sh
go build -o ./powercert ./cmd/powercert
lake build checkPower checkFlight
export GOMAXPROCS=1 LEAN_NUM_THREADS=1
./powercert -method shoot -degree 64 -work 80 > medium.txt
.lake/build/bin/checkPower --timing medium.txt --speeds 1 32 1048575 12
./powercert -method shoot -degree 96 -work 112 > high.txt
.lake/build/bin/checkPower --timing high.txt --speeds 1 64 1048575 44
```

Single serial measurements on the TB-26 machine. Fit includes all
attempts, final inverse length, conversion and writing. Inspection
includes parsing. Reused time is the range of three evaluations of
each printed request in one process, excluding I/O. Peak RSS is in
decimal MB for producer / checker. Both the exact TB-22 speed intervals
and the `w=160` TB-21 distance intervals were contained in the new ones.

| Degree / work | Fit s | Inspect s | Reused ms | Peak MB | File bytes | `−log₂(d/Q)` |
|---|---:|---:|---:|---:|---:|---:|
| 40 / 56 | 0.101 | 0.864 | 0.76–0.80 | 9.4 / 18.9 | 3,881 | 36.97 |
| 64 / 80 | 0.562 | 4.275 | 1.73–1.81 | 10.0 / 52.2 | 10,794 | 59.22 |
| 96 / 112 | 3.496 | 18.357 | 3.82–4.03 | 13.3 / 159.8 | 28,857 | 89.06 |

| Degree | Base width at 1 | Base width at 1,048,575 | Width of each speed |
|---:|---:|---:|---:|
| 40 | 2.496e−4 | — | 1.248e−4 |
| 64 | 5.012e−11 | 5.255e−5 | 2.506e−11 |
| 96 | 5.213e−20 | 5.466e−14 | 2.606e−20 |

`high.txt` SHA-256:
`a547fb146b63aa5420fdd0846721709db27fd5f316b41f7d61a1d0f668153982`.
Here `d=40331010` and `Q=5·2^112`. The residual budget rules out
`p=65` at time 1 and `p=45` at `2²⁰−1`. An earlier pilot with 98
extra bits produced the same file. Under concurrent load two pilot
sweeps hit their overall limits (450 s during raw degree 80, 240 s
during averaged degree 104); neither interrupted check is evidence of
acceptance or mathematical rejection.

At `m=40,w=56`, raw and deformation reached only 20.82 and 30.10
bits in `−log₂(d/Q)`, respectively. Both failed `t=1,p=8`, while
the averaged fit passed. A small launch mismatch alone is insufficient.

### What got faster?

Five interleaved runs at `t=1,p=8`, with both direct methods set to
`-degree 48 -work 64` and the sequential reference at `-first 1
-bits 8 -work 44`. Same requested width, different internal guard
bits and actual widths. Medians in seconds, total range in parentheses;
each run includes generating a file and checking one answer.

| Method | Go | Lean | Total | Width |
|---|---:|---:|---:|---:|
| `deform` | 4.501 | 1.590 | 6.088 (6.049–6.130) | 4.265e−4 |
| `shoot` | 0.196 | 1.597 | 1.792 (1.780–1.803) | 1.829e−6 |
| `flight` | 0.009 | 0.027 | 0.036 (0.034–0.040) | 1.749e−3 |

The new producer was **22.9× faster** than deformation here, or
**3.4× including Lean**. Verification is now the largest cost. The
degree-64 shooting table above also answers both of TB-26's degree-80
requests. Its roughly 4.84 s setup compares with about 72 s there;
that is a comparison across runs with different degrees and work
settings, not an isolated algorithmic speed ratio.

For the degree-96 targets the sequential baseline had median total
0.171 s (0.167–0.172) at `-first 1 -bits 64 -work 104` and 2.150 s
(2.136–2.171) at `-first 20 -bits 44 -work 124`, five runs each.
The widths, `3.294e−20` and `3.399e−14`, met the same tolerances
and the intervals overlapped their shooting counterparts exactly
as checked with rational arithmetic. Even charging the 21.85 s
setup only once, the direct formula took longer than these two
separate sequential runs combined. Reuse beyond that pair needs a
comparison against a baseline sharing its own prefixes.

## Spatial truncation (TB-29)

This is an analytic order estimate. It answers a question that the
shot fits leave open: for a specified set of launches, how many
terms suffice **before** constructing any coefficients?

Use the [three launch tests](README.md#how-many-terms-for-a-spatial-launch)
in the given frame. For rational data one can even avoid searching
for a scale: let `g` be the minimum over pairs of their largest absolute
coordinate gap, `b = max |V−5P|`, and `M` the mass sum. A real `R`
exists exactly when `100b < g` and `64M < g³` for positive masses.
Indeed `max(100b, (64M)^(1/3)) < R < g` is the required open interval.
An upper bound on `g t` therefore suffices to choose the order. This
elimination is a paper observation; the Lean theorem takes `R` explicitly.

### Why the estimate holds

Write `U=1+5t`. At parameter `z`, use velocity `5P+z(V−5P)` at launch
and multiply the Newtonian force by `z`. The unknown `u` is velocity
minus `5P`. For each `|z|<2` solve a single integral equation:

```text
Y(t) = P + (∫₀ᵗ u(s) ds)/U(t)
u(t) = z(V−5P) + ∫₀ᵗ z F(Y(s))/U(s)² ds
```

* [SpatialForce](ThreeBody/SpatialForce.lean): extend the squared
  lengths by sums of squares without conjugation. In the maximum-norm
  ball `‖Y−P‖ ≤ R/16` their real parts stay at least `R²/2`.
  This keeps the square root analytic and gives `‖F(Y)‖ ≤ R/16`.
  In the smaller ball `R/80`, apply Schwarz on radius `R/32` about
  either point. The force changes by at most `R/8` on that larger
  ball, hence its Lipschitz constant on the smaller one is at most 4.
* [SpatialFlow](ThreeBody/SpatialFlow.lean): `‖u‖ ≤ R/16` implies
  `‖Y−P‖ ≤ R/80` since `t/U ≤ 1/5`. The impulse bound uses
  `∫₀^∞ U⁻² dt = 1/5`. Thus the next velocity correction has norm
  at most `2R/100+R/40 < R/16`. The Lipschitz factor is at most
  `2·4/25 < 1/2`. The iterates converge uniformly on the product
  of the disk and the whole future ray.
* [SpatialNewton](ThreeBody/SpatialNewton.lean): at `z=1` the limit
  is real and gives a collision-free solution with the prescribed
  initial state. [Gram uniqueness](ThreeBody/EscapeCertificate.lean)
  transfers the distance estimates to any ordinary solution on `[0,t]`.
* [SpatialPrediction](ThreeBody/SpatialPrediction.lean): keep `UP`
  exact. Approximate the displacement `∫₀ᵗ u(s) ds` at `z=1` by the
  Taylor terms of indices `0,…,n−1` about zero and take real parts.
  Cauchy's estimate on the disk bounds the omitted part in each
  coordinate by `Rt/(8·2ⁿ)`. Taking a difference of two positions and
  then the Euclidean norm costs at most a factor four. Twice the
  resulting radius gives full width at most `Rt/2ⁿ`.

Hence `n=p+k` for any natural `k` with `Rt ≤ 2ᵏ`. For a fixed
admitted launch this is `O(p+log(1+t))` terms. A fixed order does
not give uniform absolute error at arbitrarily late times. Nor does
the bound price computation of the derivatives of the integral
solution. The next section eliminates those integrals. TB-30 asks
about behavior beyond the test; TB-16 tracks the cost comparison.

## Finite spatial recurrence (TB-31)

`Spatial.Input.predict n t i j` uses no previous states. At fixed `n`
all coefficients can be prepared without knowing `t`. The formula is
over exact reals; `Admits.finite_query` bounds truncation only.

### From the launch to the coefficients

Put `S = log U`. Write `Y_r` for the **r-th derivative** at `z=0`
of normalized position `Y` from TB-29. Start with `Y₀=P`. For each
distinct pair form `q = ∑ₖ (Y[j,k]−Y[i,k])²` by Leibniz's rule.
Its constant term `q₀` is the squared launch distance, positive and
independent of time. For `w=q^c`, `c=1/2` or `−3/2`, use the initial
distance or its inverse cube as `w₀`. The identity `q w′ = c q′ w`
in the **parameter** gives the [finite rule](ThreeBody/SpatialJets.lean):

```text
q₀ wᵣ₊₁ = c ∑_{b=0}^r binom(r,b) q_{b+1} w_{r−b}
            − ∑_{b=1}^r binom(r,b) q_b w_{r+1−b}.
```

Only the inverse cubes are needed for the [forces](ThreeBody/SpatialPairs.lean).
Form `F_r` by multiplying each inverse cube by its edge and the other
body's mass, then summing. Given the rows through order `r`, set

```text
u_{r+1} = [r=0] · (V−5P) + (r+1) kick(F_r)
Y_{r+1} = drift(u_{r+1}).
```

Here `kick` represents integration from zero after division by `U²`,
and `drift` represents integration from zero followed by division by
`U`. Both are [finite operations on monomials](ThreeBody/SpatialRows.lean).
For example, `drift(1/U)=S/(5U)` and `drift(1)=(1−1/U)/5`.
For a primitive `I(j,l)` of `S^l/U^(j+2)` with zero initial value, use

```text
5(j+1) I(j,l) = 5l I(j,l−1) − S^l/U^(j+1) + [l=0],
```

omitting the first term when `l=0`. This decreases log degree.
`Admits.generated` [identifies the resulting rows](ThreeBody/SpatialRecurrence.lean)
with the analytic solution. `Admits.length_rows` gives the pair-length
jets separately. To preserve the TB-29 bound, the [readout](ThreeBody/SpatialReadout.lean)
uses the length of the truncated edge, **not** a truncation of the
length series.

### What the size bound counts

At derivative order `r` each normalized position uses only `S^l/U^j`
with `0 ≤ l ≤ j ≤ r`. For velocity corrections the nonconstant rows
have `l < j`. Divide each position derivative by `r!`, add through
`r=n−1`, collect equal terms and multiply by `U`. For `n=0` the free
position `UP` is retained. `Poly.Good.collect` proves the collected
sum equals the original expression. `Admits.coefficients` places its
entries in the field generated by the launch and initial distances.
For rational data this field has degree at most eight over the rationals
by adjoining three square roots (a paper observation).

For `n ≥ 1` there are at most `n(n+1)/2` slots per coordinate **after
collection**, or 3,828 at `n=87`. One value of `log(1+5t)` serves all
coordinates. This is a bound on the size of the final table. The Lean
definition is a specification using expression trees, and `slot` can
traverse a large tree for every entry. The count does not bound setup
work, coefficient bit lengths, cancellation, or the precision needed
for a rounded enclosure. There is no spatial timing result here.

## Boundaries of the spatial expansion (TB-30)

### A sufficient test with a free choice of rate

For `s > 0` use TB-31 with `(m/s², P, V/s)` at time `τ=st`.
Differentiating twice in physical time restores the original
acceleration. [AtRate.solution and AtRate.query](ThreeBody/SpatialRate.lean)
construct the physical orbit and transfer the estimate to any solution
of the launch on `[0,t]`. The order test becomes `Rst ≤ 2^k`. The
dilation is now `1+5st` and the intermediate physical velocities are
`5sP + z(V−5sP)`.

Consider the [two-speed family](ThreeBody/SpatialBoundary.lean)

```text
m = (1,2,5)/256
P = ((−1,−1,0), (1,−1,0), (−1,1,0))
V = ((−d,−d,−w), (d,−d,−w), (−d,d,w)).
```

The relative velocity of body 2 has scalar triple product `8w` with
the initial edges. At a fixed rate some `R` passes **exactly** when

```text
s > 1/2,    |d−5s| < s/50,    |w| < s/50.
```

Indeed the upper limit on `R` is 2, and all lower tests are strict.
The interval of admissible rates is
`max(1/2, 50|w|, 50d/251) < s < 50d/249`.
Thus `Slice.optimized` gives the exact boundary of this sufficient
test over all positive time scales: **`d > 249/100` and `249|w| < d`**.
Axes, origin and inertial frame are held fixed.

### A necessary condition independent of the sufficient test

[Disk](ThreeBody/SpatialDisk.lean) assumes normalized positions `Y(τ,z)`
holomorphic for `|z|<1` and uniformly bounded over **all** `τ ≥ 0` on
each smaller disk. At `z=0` they are the distinct launch positions.
For each real `0<r<1` they must represent an ordinary forward solution
divided by `1+5τ`, with masses `r m/s²` and velocities
`5P+r(V/s−5P)` at launch. We assume neither an ODE at complex
parameters nor convergence at `z=1`. `Admits.disk` proves these
requirements in the sufficient region. `Disk.of_series` also obtains
the disk from a series representing those real solutions with a common
bound on its normalized coefficients in both order and time: each
smaller disk then has a geometric majorant.

**Every intermediate energy and the target energy must be nonnegative.**
Here is the argument in [SpatialObstruction](ThreeBody/SpatialObstruction.lean).

1. Take a common large-time limit along an ultrafilter. Compactness
   gives pointwise limits in the finite-dimensional state space.
   Schwarz gives a uniform local continuity estimate on smaller balls,
   so convergence is locally uniform and the limit `g(z)` holomorphic.
2. At a negative-energy real parameter, if all three limiting squared
   lengths were nonzero, every physical distance would tend to infinity
   along that filter. The three binding terms would go to zero, so
   conservation and nonnegative kinetic energy would force `E ≥ 0`.
3. Negative energy persists on an interval of real parameters.
   The product of the three squared lengths of `g` must vanish there,
   even if the short pair changes labels. Use sums of squares without
   conjugation. The identity theorem forces that product to vanish at
   zero, contradicting the distinct free positions. Continuity extends
   the energy inequality to `r=1`.

Two consequences distinguish this obstruction from a physical outcome:

* **Every** launch with positive masses and distinct positions fails
  the disk requirement at all sufficiently small rates (`slow_clocks`).
  Set `r=s`. Velocities `5(1−s)P+V` remain bounded, but the intermediate
  masses are `m/s`. Multiplying energy by `s²` leaves a term of order
  `s` minus the strictly positive initial binding sum. For `d=3,w=0.01`
  the same launch fails this way at `s=10⁻⁶` and passes the sufficient
  test at `s=3/5`. [Play.lean](Play.lean) checks both.
* Put `C=(7+5√2)/2048`. The intermediate energy multiplied by `64s⁴`
  is `r(2(5s(1−r)+rd)²+(rw)²−rC)`. Thus `2d²+w²<C` excludes every
  rate by target energy. For `d<0, w²<C`, choosing `r=5s/(5s−d)`
  cancels the radial term and gives negative energy **at every choice
  of rate**, even for arbitrarily fast inward motion. The example
  `d=−3,w=0.01` has positive target energy.

These are not complementary classifications. For example, `d=1,w=0.01`
misses the optimized test and has positive energy. The check does not
map the full convergence domain, estimate conditioning, classify final
motion, prove a collision, or imply divergence at a fixed time. No
numerical simulation or runtime inference enters these results.

## Rounded spatial distances (TB-32)

The [spatial generator](cmd/powercert/spatial.go) uses TB-31's collected
power-log rows and ordinary series coefficients (derivatives divided
by factorials). At order `n`, each pair contributes its squared-length
row `Sₙ` and a weight `Wₙ` for `S^(−3/2)`. The recurrence for `n>0` is

```text
2 n S₀ Wₙ = ∑_{j=1}^n (−j−2n) Sⱼ W_{n−j}.
```

Convolve each weight with the three edge coordinates, distribute the
forces with the opposite body's mass and integrate the monomials twice
algebraically. Only the first correction uses `V−5P`. The producer uses
fixed-point integers, with `degree+16` extra binary digits before the
basis change. It may round, truncate or fail. Its optional `-time`
output is a diagnostic, not the certified answer.

### What the checker proves

The [executable tests](ThreeBody/SpatialCheck.lean) use TB-26's
`U=1+5t`, `h=2/U−1`, `l=2 log(U)/U`. For each coordinate the generator
supplies the polynomial `p` in

```text
x/U = (2a + b l + (1+h) p(h,l)) / Q.
```

The checker reconstructs `a,b` so `x(0)=P, x′(0)=V`, and computes
`U² x″` by exact polynomial differentiation. [SpatialTrial](ThreeBody/SpatialTrial.lean)
proves these identities. On the whole forward ray `|h|≤1, 0≤l≤1`.
Sum absolute coefficients **after** multiplying and subtracting, without
dropping high degrees. Require all nine coordinates of `x/U−P` to
stay within `R/80`. Check three nonnegative inverse-cube tables `W`,
one per unordered pair, and all nine acceleration components:

```text
S = squared length of the corresponding edge of x/U
|S³ W² − 1| ≤ 1/N
|U² x″ − force using W on x/U| ≤ 1/N.
```

Since `S^(3/2) W ≥ 0`, its difference from 1 is at most `1/N` in
absolute value. The TB-29 bound on the sum of absolute pair forces
then gives [scaled acceleration error](ThreeBody/SpatialResidual.lean)
at most `d=(1+R)/N` including errors in the weights. This residual
accounts jointly for omitted rows, coefficient rounding and all other
producer errors; the TB-29 Taylor tail need not be added again.

[SpatialStability](ThreeBody/SpatialStability.lean) bounds the maximum
coordinate velocity error `M` up to any finite horizon. The normalized
position error is at most `Mt/U ≤ M/5`. The Lipschitz constant 4 on
the tube bounds physical acceleration error by `(M+d)/U²`. Since
`(t/U)′=1/U²`, integration gives `M ≤ (M+d)/5`, in particular `M ≤ d`.
Hence the physical coordinate error is at most `td` for every `t≥0`.

At integer time `T`, let `e` bound error in `l` from the range-reduced
logarithm and rounding to `1/Q`, and `J` be the sum of coefficient norms
of the nine unscaled position numerator derivatives with respect to `l`.
Check that the rounded `l` belongs to `[0,1]`. Exact rational Horner
evaluation followed by coordinate rounding gives the coordinate radius
`E=T d + U J e/Q + 1/Q`. For the rounded edge square `s`, check
`0≤y`, `y²≤s≤(y+1/Q)²`. The returned distance has center `y` and
radius `4E+1/Q`. [Plan.verify](ThreeBody/SpatialCertificate.lean)
proves global existence, inclusion for every ordinary solution of the
given launch through `T`, and **twice** this radius at most `2⁻ᵖ` on
acceptance. The proof concerns the two executable tests on parsed data;
file I/O and running the compiled checker are outside the theorem.

### Replay

The launch file uses decimal integers separated by single spaces.
Line 1 is `D Rnum`, line 2 the three masses, then three position rows
and three velocity rows in label order. Divide the radius and all 21
launch entries by `D>0`. The launch is supplied independently to the
checker. The certificate starts with `g N` where `g=2^work`,
`Q=10gD`, `N=2^accuracy`, then nine position tails in body/axis order
and weights `01,02,12`, all scaled by `Q`. Each table starts with its
height, followed by one row per increasing power of `h`, coefficients
in increasing powers of `l`. Trailing zeros may be omitted.

Run the [README commands](README.md#certify-a-spatial-distance). For
`spatial.txt` the degree-12 proposal (orders 0 through 12) was 15,251
bytes, SHA-256 `0db2b7194eead3a7749c366254bc84036abcc3681b9dc20f570ed05a2ff5826c`.
At `T=1048575`, `p=64`, each rational width was about `9.52912×10⁻²²`.
These endpoints are widened to 21 fractional decimal places:

| Pair | Lower | Upper |
|---|---:|---:|
| 0,1 | 52420818.666448529388271034138 | 52420818.666448529388271034140 |
| 0,2 | 62959821.641769948010747866337 | 62959821.641769948010747866339 |
| 1,2 | 81929885.860992255054024038861 | 81929885.860992255054024038863 |

The second input is the TB-30 tilted example in the `s=3/5` units:

```sh
input=cmd/powercert/testdata/tilted.txt
go run ./cmd/powercert -spatial "$input" -degree 18 -work 144 -accuracy 96 > tilted.cert
.lake/build/bin/checkSpatial "$input" tilted.cert 0 2 629145 64
go test ./cmd/powercert -run TestSpatialCertificate -count=1
```

The [regression](cmd/powercert/spatial_test.go) checks the irrational
initial distance `√244`, all three far intervals and both launches.
For the first input, pair 1,2 passes 69 bits but fails 70 at the far
time. Degree 9/work 128 fails inspection at the same `N`; replacing a
mass by another admissible one also invalidates the original proposal.
These checks establish neither a general stopping rule for the rounded
producer nor a timing advantage over validated integration.

## Direct flybys (TB-33)

This is a second exact-arithmetic construction. The earlier deformation
started from a dilation so the normalized initial force denominators
were constant in time. Replacing the dilation by free lines destroys
that property. Instead, approximate the inverse cube over an interval
**before** taking primitives. This makes each iteration a finite
power-log calculation, at substantial cost.

### A moving center from launch data

Write `U=1+5t`, `L=(P+tV)/U`. For `R>0`, `B≥R`, require positive
masses of sum less than `R³/64`. For each oriented edge find `d` with
`∑ |dₖ| ≤ 1`, `d·ΔP > R`, `d·ΔV > 5R`; reversing the edge negates `d`.
Also bound the components of `ΔP` and `ΔV/5` in absolute value by `B/4`.
These are finite linear constraints on the supports for fixed launch
and scales. Because `L` traces the segment from `P` toward `V/5`,
each normalized edge has at least one component larger than `R` in
absolute value at every time. The component can change with time.

In [FlybyFlow](ThreeBody/FlybyFlow.lean) take continuous velocity
corrections `u` with component sup norm at most `R/16`. Write `A` for
Newtonian acceleration. The exact map is

```text
Y[u](t) = L(t) + U(t)⁻¹ ∫₀ᵗ u(s) ds
F[u](t) = ∫₀ᵗ A(Y[u](s)) / U(s)² ds .
```

The normalized offset is at most `R/80`. Apply the TB-29 force bounds
at the moving center with the same masses. Since `t/U ≤ 1/5` and
`∫₀ᵗ U⁻² ≤ 1/5`, `F` maps into radius `R/80` and contracts by at most
`1/2`. [FlybyNewton](ThreeBody/FlybyNewton.lean) identifies the fixed
point with a global physical solution, including both initial derivatives,
and proves distance clearance `RU/2`. Pair uniqueness transfers query
bounds to every solution of that launch on the requested interval.

### Error and finite evaluation

All trial edge lengths `l` in the tube are in `[R/2,B]`. Starting at
`y=1/B`, perform `m` updates `y ← y(3−l²y²)/2`. Then `0 ≤ z=ly ≤ 1`
and `e=1−z²` updates to `e²(3+e)/4 ≤ e²`. Hence

```text
|1−l³y³| ≤ 3(1−(R/(2B))²)^(2^m).
```

Choose `n=p+k` with `Rt ≤ 2^k`, then increase `m` until the right
side is at most `1/(8·2ⁿ)`. This test terminates and uses only rational
comparisons for rational `R,B`. Replace `l⁻³` by `y³` in each Picard
round, starting with zero correction. The relative force-weight bound
from TB-32 prices the one-round velocity error at `R/(40·2ⁿ)`. This
keeps every round inside the tube. Contraction of the **exact** map
gives total velocity error at most `R/(16·2ⁿ) + 2R/(40·2ⁿ) ≤ R/(8·2ⁿ)`.
After integrating the correction and taking an edge length the distance
radius is at most `Rt/(2·2ⁿ)`. See [FlybyWeights](ThreeBody/FlybyWeights.lean)
and [FlybyError](ThreeBody/FlybyError.lean).

[FlybyRows](ThreeBody/FlybyRows.lean) and [FlybyPrediction](ThreeBody/FlybyPrediction.lean)
replace both primitives by TB-31's `kick` and `drift` on finite rows.
`Contains.coefficients` requires only a field containing `P,V,masses,B`.
`Corridor.finite_query` proves full width `≤ 2⁻ᵖ` in exact arithmetic.
Once generated, the same table works for all times with `Rt ≤ 2^k`.
The only non-arithmetic operations at readout are a shared logarithm
and the final Euclidean square root. No rounded checker is claimed here.

### Why this is expensive

From normalized degree bound `D`, a squared edge has bound `2D`.
The inverse-root bounds start at zero and update by `l ← 3l+2D`.
The force has bound `D+3l`, and `kick` followed by `drift` adds one.
Thus the table's degree parameter starts at `D₀=1` and satisfies
`Dᵢ₊₁=(3^(m+1)−2)Dᵢ+1`. Collection allows at most `(D+1)(D+2)/2`
slots per coordinate. This bounds the readout index set, not the
number of nonzero entries, generation work or coefficient bit sizes.

For the [example family](ThreeBody/FlybyExample.lean), `B=16R`.
The exact integer order test is `24·2ⁿ·1023^(2^m) ≤ 1024^(2^m)`.
At `n=1`, `m=12` suffices and `D₁=1,594,322` (checked in [Play.lean](Play.lean)).
At `n=64`, `m=16` suffices but `D₆₄` already has 520 decimal digits
by integer arithmetic. These are bounds, not timings or lower bounds.
The TB-16 measurements do not carry over to flybys.

## Whole-curve guards (TB-36)

The earlier constructions prove global existence under sufficient
launch tests. Here we remove the small-force and free-line restrictions.
TB-36 first derived the estimates for any classical solution on the
requested interval. TB-37 proves that a passing guard supplies one.
All simultaneous guard checks refer to a single formula, never to an
earlier computed state. The following are exact-real bounds.

### Integer search and query

Write `U=1+5t`. Search positive integers `H,N,d,n,M`:

1. Check `Ready`: total mass and all `|V−5P|` components are below
   `H`. Check each launch distance strictly between `1/H` and `H`.
2. Put `K=H(12H⁵+2(H³+1))`, `B=H+4H³2ᴺ`. Require
   `N ≥ 2(K+1)`, `d ≥ (3H⁵B²2ⁿ)²`, `M ≥ 4H⁴`.
   The distance radius is `tρ`, with `ρ=4H³2ᴺ/2ⁿ`. Require `ρ ≤ 1/H`.
3. Generate the polynomial-force approximation below. For each
   `j=0,…,M−1`, put `tⱼ=((1−j/M)⁻²−1)/5`. Check all three predicted
   distances divided by `U(tⱼ)` strictly between `3/H` and `H−2/H`.
   For a finite horizon `T`, omit nodes after `T`. Also require
   `2Tρ ≤ 2⁻ᵖ` if using this same plan for a `p`-bit query.
4. For a reusable all-forward guard, check **all** nodes once.
   For future queries keep `H` and use any valid `N,d,n` with
   `2Tρ ≤ 2⁻ᵖ`. The new table need not pass the node tests again.

For rational launch and horizon the parameter inequalities are
rational. The strict tests involving radicals and logarithms can be
recognized with refining enclosures. Dovetail candidates and precision:
reject on a proved violation, accept on strict success, and never
wait indefinitely for a comparison at equality. For an arbitrary
real-query promise use the exact-real interpretation. Lean proves
existence of successful finite parameters, formula correctness and
guard soundness. The dovetail and its rounded arithmetic are a paper
algorithm, not a verified executable. To round the final answer, reserve
slack (e.g. request one extra bit before outward rounding).

### Why the search works

For `Y=x/U` call `1/H ≤ |ΔY| ≤ H` the band. No such bound on trial
curves is assumed. [ClippedWeight](ThreeBody/ClippedWeight.lean) builds
the degree-`d` Bernstein polynomial of `max(1/H,B√s)⁻³` on `[0,1]`,
evaluated at squared trial length divided by `B²`. The function is
`3H⁵B²`-Lipschitz; the binomial variance gives error at most `2⁻ⁿ`.
This polynomial is defined even at zero. Starting at the free lines,
update the velocity by integrating the model acceleration divided by
`U²` and update normalized position by integrating velocity and dividing
by `U`. [ClippedRows](ThreeBody/ClippedRows.lean) evaluates both
operations by finite power-log algebra. No orbit samples enter the rows.

While the true solution stays in band, [ClippedError](ThreeBody/ClippedError.lean)
bounds the velocity error after `i ≤ n` rounds by
`H³ exp(Nt/U)/2ⁱ` per coordinate. This also bounds normalized position
error and keeps trial edges below `B`, since `exp(Nt/U) ≤ 2ᴺ`.
The scaled force error is at most `K` times that bound plus `H²/2ⁿ`.
The exponential weight has derivative `N exp(Nt/U)/U²`, so the next
round halves the weighted bound. Taking the length of an edge costs a
factor four in coordinate error.

The band is self-verifying. `(Uv−5x)′=Ua` and `|a| ≤ H³/U²`
componentwise imply `|Uv−5x| ≤ 2H³√U`. Thus normalized distances
vary by at most `4H³` times the change in `1−1/√U`. From the preceding
node the variation is at most `1/H`, even in the final infinite cell.
The normalized prediction error there costs at most another `1/H`.
[Continuous induction](ThreeBody/ClippedGuard.lean) rules out a first
exit. [Completeness](ThreeBody/ClippedComplete.lean) follows on a
compact arc from positivity and continuity of all normalized distances.
If they tend to positive finite limits, one `H` works on the whole ray.
Conversely an accepted all-ray test gives Cauchy convergence in the
compact clock, and the band excludes zero limits.

### Existence from a passing test (TB-37)

[ClippedExistence](ThreeBody/ClippedExistence.lean) uses a bounded
auxiliary field on all 18 phase coordinates. In each denominator
replace the distance by the larger of the distance and `max(1,U)/H`.
Cap each component of the position derivative at `±(‖V‖∞+H³)`.
These operations give a locally Lipschitz field with a global bound;
`bounded_flow` supplies a solution with ordinary derivatives even at
zero. On the forward ray, its acceleration is at most `H³/U²` per
component. The velocity change is thus at most `H³t/U` and the speed
cap is inactive. On every prefix in band the denominator is also
unchanged, so the prefix satisfies Newton's equations. `Guard.bootstrap`
uses only such prefixes to prove the band for the entire horizon.
The same auxiliary path works for every horizon under `AllGuard`.

For positive masses this proves existence directly from the finite
test. Two ordinary solutions of the same launch must agree: refine
one common guard to arbitrarily small error and compare both to the
same positions and velocities. The auxiliary flow never enters the
certificate or the readout. Failure of one candidate proves nothing
about existence.

### Signed full-state query (TB-38)

[Ticket](ThreeBody/ClippedState.lean) stores `H,N,d,n,M` as naturals.
For `T < 0`, negate the launch velocities, test the horizon `|T|`,
read at `−t` and negate the output velocities. For either orientation
use the stronger budget `(2|T|+1)ρ ≤ 2⁻ᵖ`. The final velocity array
is the launch velocity plus the last integrated force row, before
the position integral. It uses the same degree bound but no outside
factor `U`. No differentiation of approximate position data is needed.
Lemma `Ticket.Accept.bound` gives absolute error at most `2⁻ᵖ/2` in
every coordinate of both arrays for every `t` between zero and `T`.
This is a simultaneous componentwise guarantee, not a bound of that
size on the Euclidean norm of the 18-dimensional error.

[ClippedDomain](ThreeBody/ClippedDomain.lean) proves that the set of
admissible horizons is the maximal ordinary interval. A guard remains
valid until the next unchecked node, so every admitted endpoint has
room for extension; the precision budget may need refinement. Uniqueness
on overlaps glues the solutions. At launch the two one-sided derivatives
agree, giving ordinary derivatives there too. `general_prediction`
identifies the exact trajectory with the uniform limit of any family of
successful tables indexed by precision on each arc. `global_iff` needs
certificates at all signed integer horizons, not a single certificate
for an arbitrary bounded orbit. The benchmark below still charges for
one distance on the restricted spatial launch.

### Cost boundary

At fixed `H,N` take `n` growing as `p+log₂(1+T)` plus a launch-dependent
constant, then `d` of order `4ⁿ` times a launch-dependent constant.
The readout degree parameter starts at `D₀=1` and obeys
`Dᵢ₊₁=(2d+1)Dᵢ+1`. Even the dense triangular index set can therefore
be enormous. In fact, [Guard.order_floor](ThreeBody/ClippedGuard.lean)
shows that **every passing integer-scale guard** at a nonnegative
horizon has `N ≥ 17834` and `d > 2^107004`. At node zero the open
interval must be nonempty, so `H² > 5` and integer `H ≥ 3`. Substitute
into `2(K+1)`, use `B > 2ᴺ` and `2ⁿ ≥ 2ᴺ` from the rate test, and
obtain `d > 2^(6N)`. This concerns the prescribed Bernstein order,
not the degree after cancellations or an intrinsic cost of prediction.

The test uses up to `3M` distinct pair checks, plus search
and verification. For a general finite arc, the successful `H` itself
can depend on `T` and on close encounters. Counting only `n` omits
precisely these costs. No implementation speed or complexity separation
is implied.

## Replay protocol (TB-16)

1. Publish exact launch inputs, source revision, toolchain, hardware,
   worker count and memory/time limits. Include the tagged parabolic
   control and a separate changing-shape launch with a justified horizon.
2. Run `T = 0, 1, 2, 4, …, 2^j` up to the promised limit, initially at
   `p = 64`, then repeat selected times at `p = 32, 128, 256`. Use the
   same inputs and required interval widths for both methods.
3. Compare against a validated sequential baseline, e.g. interval Taylor
   integration with local remainder and roundoff enclosures. Check both
   certificates and interval overlap. Record failures and the last
   certified time; do not substitute a floating-point run for a missing bound.
4. Use Go on one CPU worker for the reference. Report cold and reused
   setup, median and range over at least five timed runs, per-query and
   verification times, peak memory, maximum working precision, step or
   comparison counts, certificate sizes and widths. Separate batch throughput
   from single-query latency. Include transfers if testing a GPU backend.
   Timings and the number of intervening events are not complexity proofs.

## Matched spatial horizons (TB-16)

**Question.** Starting from the same 21 rational launch entries, which
implementation returns one checked distance sooner? Use pair 0–1 of
[spatial.txt](cmd/powercert/testdata/spatial.txt), the TB-32 launch
with masses `(1,2,3)`, `R=8`, positions `(0,0,0),(10,0,0),(0,12,0)`
and velocities `(0,0,0),(50,0,0),(0,1201/20,1/20)`. This is not a
similarity motion: at zero the fractional rates of length change of
edges 01 and 02 are `5` and `5+1/240` respectively, and the relative
velocity of body 2 leaves the plane. TB-29 gives separation at least
`4(1+5t)` for every `t≥0`. The timing experiment is forward only.
The separate TB-19 control uses the same masses but the unit-periapsis
parabolic Lagrange launch. It tests a solvable input class, not another
solver for the spatial data.

### Sequential certificate

[Go](cmd/powercert/chain.go) proposes local Taylor polynomials for the
normalized positions `Y=x/U` and physical velocities `V`, with `U=1+5t`.
One tick is `1/40`. On a step starting at tick `n` with positive span `s`,
let `0≤z≤1`, `t=(n+sz)/40`, `B=40U`. Primes below are with respect to `z`.
With `F` the ordinary Newtonian acceleration evaluated on `Y`, advance

```text
B Y′ = s(V−5Y)                 B² V′ = 40s F(Y).
```

The step size in ticks is `floor((40+5n)/40)`, clipped to land at 1
and each successive power of two, and at the final target. Thus the
relative change in `U` per step is at most `1/8`. [Mesh.horizon](ThreeBody/ChainMesh.lean)
proves **19 + 6j** steps for `T=2^j`: 19 to reach tick 40 and exactly
six per subsequent doubling. This counts the specified mesh, independent
of acceptance. It makes the sequential reference logarithmic in horizon
in step count, without a clock inversion.

The certificate starts with `g N` and uses scale `Q=gD`, where `D` is
the launch denominator. Each step supplies a span, nine rows for `Y`,
nine for `V` and three for the inverse cubes `W` in order 01,02,12.
Rows are integer numerators in ascending powers of `z`, one row per
line. [The checker](ThreeBody/ChainCheck.lean) requires exact initial
values and continuity of `Y,V` (sum of one row = next constant). On
each closed step, full integer polynomial products and coefficient
bounds check the same tube and weight tests as TB-32, and

```text
|B Y′/s + 5Y − V| ≤ 1/N       |B² V′/(40s) − force using W| ≤ 1/N.
```

These are componentwise tests. The [residual proof](ThreeBody/ChainResidual.lean)
charges the weight errors too. Set `d=4(1+R)/N`. Then the physical
position derivative error relative to trial `V` is at most `d/4` and
the physical velocity derivative error relative to gravity at trial
`UY` is at most `d/(4U²)`. [Propagation](ThreeBody/ChainStability.lean)
preserves the bounds `dt` for physical position error and `3dt/U` for
velocity error. In brief, if `M` is the step's maximum velocity error,
the normalized position error is at most `(M+d)/5`. The gravity estimate
and `(t/U)′=1/U²` in physical time give `M≤max(3d,M+2d)/5`, hence
`M≤3d/4`, enough to close both bounds. There is no per-step reset of
the accumulated error.

[Chain.verify](ThreeBody/ChainCertificate.lean) proves global existence,
inclusion for **every** solution with this launch on `[0,T]`, and the
full width bound on acceptance. The final tick must equal `40T`. The
coordinates `UY` are rational; the same square-root test as TB-32
gives a distance radius `4dT+1/Q`. For either method `Cert.dyadic`
justifies the final rational comparisons: round outward to denominator
`2^(p+4)`, require containment and numerator gap at most 16. As for
TB-32, these are theorems about the parsed data and tests. They do not
verify the parser, compiler, Go code, clock or recorded measurements.

### Reproduce the experiment

[Benchmark source](https://github.com/stefan-ernst/three-body/tree/8c83ec2b912fbe55f99fa627b8974631a4799109)
on an Apple M4 Pro (14 cores, 48 GiB), macOS 26.6.2 arm64, Go 1.24.1,
Lean and Mathlib 4.36.0. One child at a time, `GOMAXPROCS=1` and
`LEAN_NUM_THREADS=1`, no CPU affinity, no separate memory cap. The
host was shared with development and checks. Five repetitions alternate
the order of the two methods. Each child has a 20 s wall limit. Cold
means a new process and a new certificate, not a flushed filesystem cache.

```sh
lake build
lake env lean Play.lean
go build -o .lake/build/bin/powercert ./cmd/powercert
go build -o .lake/build/bin/parabolic ./cmd/parabolic
go test ./...
GOMAXPROCS=1 go run ./cmd/horizon -runs 5 -limit 20s > horizon.csv
```

Use `-short -runs 1` for a smoke test. To inspect the far checks alone:

```sh
input=cmd/powercert/testdata/spatial.txt
.lake/build/bin/powercert -spatial "$input" -degree 13 -work 128 -accuracy 92 > direct.cert
.lake/build/bin/checkSpatial --timing "$input" direct.cert 0 1 1048576 64
.lake/build/bin/powercert -spatial "$input" -chain 1048576 -degree 37 -work 138 -accuracy 94 > chain.cert
.lake/build/bin/checkChain "$input" chain.cert 64 1048576
```

* Cold `p=64`: `0,1,2,4,…,256` and `2²⁰`. Batch: **all 22** times
  from 0 through `2²⁰` on the powers-of-two grid. Direct generates and
  inspects once; sequential integrates and checks each step **once**,
  reading the requested endpoints on the way. The same final precision
  is used throughout the batch. The single-time precision sweep is at 1.
* For `j=log₂ T` (use 0 at time 0), `A=p+j+8`. Direct uses
  `accuracy=A`, degree `floor((A+14)/8)`, work `A+36`. Chain uses
  `accuracy=A+2`, degree `floor((A+20)/3)`, work `A+26+j`.
  `N=2^accuracy`, `g=2^work`. Two extra chain bits equalize the
  physical position error budgets. These are pilot-based choices,
  not optimal orders or guaranteed stopping rules. The zero-time
  direct run pays for the generic formula even though the launch
  alone suffices; the chain has zero steps.
* Direct generation uses scale `10D·2^(work+degree+16)` before
  conversion, chain `D·2^work`. The direct readout uses `p+32` terms
  for each range-reduced logarithm series; the chain uses no logarithm.
  Beyond fixed-point generation, integer products and rational operations
  have arbitrary precision. `work` is not a maximum operand length.
  For example the squared weight times cubed edge square has scale `Q⁸`;
  exact log sums and Horner denominators can be much larger. No maximum
  temporary bit length was instrumented.
* [The driver](cmd/horizon/main.go) includes Go startup, generation,
  certificate write, checker startup, parsing, verification, readout,
  rational output and final dyadic conversion in total time. `inspect_ns`
  and `query_ns` are subsets of `checker_ns`, summed across a batch.
  `output_ns` covers the driver's parsing and outward conversion for
  spatial answers. The control includes cubic inversion in generation;
  the driver times the adjacent-integer cubic check including parsing
  as `checker_ns`. `steps` counts cubic comparisons or chain steps.
  RSS is the larger child peak in bytes, excluding the driver, which
  also buffers the certificate. Hashing, cross-method overlap comparisons
  and writing benchmark metadata are outside the totals.
* `max_width` is a display approximation to the largest **rational**
  width before outward rounding. `dyadic_p_plus_4` gives the exact
  signed `lo:hi` numerators in time order, separated by semicolons.
  Compare original rational intervals for overlap before rounding.
  `sha256` hashes the producer stdout; `cert_bytes` is its byte count.
  On timeout there is no answer; zero width and absent timing fields
  encoded as zeros in such rows are not measurements.

### Measurements

[All 220 observations](cmd/horizon/horizon.csv), 2026-12-16. Median
total seconds [minimum, maximum] over five runs. The last column counts
steps of the sequential method. Both spatial methods passed every
64-bit request; all the corresponding rational intervals overlapped.

| Physical time, `p=64` | Direct | Sequential | Steps |
|---:|---:|---:|---:|
| 0 | 0.767 [0.762, 1.828] | 0.009 [0.009, 0.042] | 0 |
| 1 | 0.787 [0.764, 1.776] | 0.830 [0.819, 1.855] | 19 |
| 2 | 0.799 [0.793, 1.829] | 1.147 [1.144, 2.869] | 25 |
| 4 | 0.851 [0.837, 1.658] | 1.465 [1.451, 2.855] | 31 |
| 8 | 0.869 [0.860, 1.558] | 1.795 [1.790, 4.136] | 37 |
| 16 | 0.884 [0.877, 1.786] | 2.213 [2.199, 4.564] | 43 |
| 32 | 0.900 [0.894, 1.568] | 2.566 [2.539, 5.650] | 49 |
| 64 | 0.927 [0.919, 1.692] | 2.938 [2.919, 5.541] | 55 |
| 128 | 0.953 [0.941, 1.748] | 3.448 [3.407, 7.337] | 61 |
| 256 | 1.002 [0.989, 1.450] | 3.845 [3.832, 6.011] | 67 |
| 1,048,576 | 1.434 [1.418, 2.094] | 10.479 [10.449, 14.427] | 139 |
| 22 times through 1,048,576 | 1.556 [1.539, 2.225] | 10.503 [10.480, 16.747] | 139 |

At the far time, both cold and batch, **both methods returned**

```text
[15471909572348963189877079957, 15471909572348963189877079962] / 2^68.
```

That width is `5/2⁶⁸` after rounding, from rational widths about
`1.524659·10⁻²⁰` before rounding. All five copies of each certificate
had the same hash, including between the far single and batch cases
for each method. This is an implementation speed ratio of **7.30**
for the far single and **6.75** for the batch (sequential median
divided by direct median). The ranges overlap at short horizons;
the data do not locate a reliable crossover there.

Far cases, median milliseconds except peak child RSS (maximum MiB)
and file size (bytes). Medians of parts need not sum to the median
total. Inspection and readout are **inside** checker wall time.

| Method | Generate | Checker | Inspect | Readout, sum | Total / answer | RSS | Bytes |
|---|---:|---:|---:|---:|---:|---:|---:|
| Direct, one | 24.6 | 1,410 | 1,397 | 6.108 | 1,434.5 | 11.02 | 11,058 |
| Chain, one | 141.5 | 10,339 | 10,069 | 0.071 | 10,478.6 | 8.81 | 2,287,317 |
| Direct, 22 | 24.5 | 1,532 | 1,395 | 122.051 | 70.7 | 11.09 | 11,058 |
| Chain, 22 | 143.2 | 10,359 | 10,086 | 1.436 | 477.4 | 8.81 | 2,287,317 |

**Where time went.** Most of the difference is verification. After
inspection, reading out an endpoint already on the mesh is cheaper
than evaluating the formula: 0.065 vs 5.55 ms per answer in the batch.
That does not price a new off-mesh time. Conversely, direct inspection
is reused across queries, not free on a cold call. Increasing `T` from
1 to `2²⁰` at 64 bits multiplied the median total by about 1.82 for
direct and 12.62 for sequential. Both used more precision and higher
degree. The direct count of zero time steps does not imply constant cost.

| `T=1`, absolute bits | Direct, seconds | Sequential, seconds |
|---:|---:|---:|
| 32 | 0.191 [0.186, 0.259] | 0.348 [0.344, 0.480] |
| 64 | 0.787 [0.764, 1.776] | 0.830 [0.819, 1.855] |
| 128 | 4.767 [4.752, 6.584] | 2.544 [2.516, 3.543] |
| 256 | 5/5 checker timeouts | 8.989 [8.928, 9.161] |

**Timeout diagnosis, separate from the five runs.** One replay with
a 150 s checker limit reproduced the two 256-bit certificate hashes.
Both passed, their rational intervals overlapped, and they rounded to
the same dyadic interval of width `6/2²⁶⁰`. Direct inspection alone
took 45.44 s. This explains the five missing answers without converting
the timeouts into successful measurements. Replay with the commands
above, changing direct `(degree,work,accuracy)` to `(34,300,264)`,
chain to `(94,290,266)`, `-chain 1`, and checker arguments after the
certificate to `0 1 1 256` and `256 1` respectively.

The control passed every run. From 1 to `2²⁰` at 64 bits its exact
cubic search rose from 66 to 80 comparisons. Median total times were
3.94 [3.34, 8.99] and 4.15 [4.11, 5.49] **ms**, including process
startup, with median independent checks of 0.020 and 0.021 ms. Width
was exactly `2⁻⁶⁴`. This is a control for inversion, not evidence that
the spatial IVP admits a comparable cubic.

The [chain regression](cmd/powercert/chain_test.go) also rejects a
one-unit discontinuity at the second step, insufficient degree, extra
steps after the requested endpoint and a tighter width. The [driver
regression](cmd/horizon/main_test.go) checks outward rounding and a
case where the rational interval fits but its rounded width fails.
These results apply to the stated launch, horizons, orders and
implementations. They give no lower bound on validated integration,
general complexity upper bound for rounded generation, or comparison
with an optimized external solver.

## Single-arc full-state check (TB-39)

For rational launch data and nonzero signed rational `h`, the
[producer](cmd/powercert/arc.go) expands positions `P` in `u=t/h`
directly from launch. It uses fixed-point convolutions and the identity
`2s w′ = −3s′ w` for `s` a squared distance and `w=s^(−3/2)`.
The scale is `launch denominator × denominator(h) × 2^work`. At degree
`D` this takes `O(D²)` integer operations for a fixed number of bodies;
operand lengths, square roots, encoding and checking still matter.
The `-spatial` file's radius field is unused. The `-arc` argument takes
a reduced integer or fraction. Time zero needs only the launch.

The [checker](foundation/CheckArc.lean) reads the launch, horizon and
target bits separately. It tests nine position and three inverse-cube
integer polynomials via the pinned `Newton` checker, including clearance
and `‖h² A(P) − P″‖ ≤ δ` throughout the interval. No sampled residual
or assumption about the series tail enters the theorem. For gap floors
`dᵢⱼ`, put `K = maxᵢ 4G Σⱼ≠ᵢ mⱼ/dᵢⱼ³`. The [comparison](foundation/Envelope.lean)
uses `B(u) = δ(1+u)^(n+2)` and `(n+2)(n+1) ≥ 4(1+h²K)`.
The launch position error must be strictly below `δ`. The bounds on
position and physical velocity are `δ2^(n+2)` and `δ(n+2)2^(n+1)/|h|`,
respectively, in the maximum of three Euclidean norms. Each radius must
be at most `2^(−p−1)`. [WholeArc.sound](foundation/WholeArc.lean) proves
the implication from Boolean acceptance; file parsing, Lean runtime
execution and display are outside the proof.

### Bounded comparison

Unit angular speed, three masses `4/5`, positions `−1,0,1` on the x-axis
with velocities given by a quarter turn. The motion has fixed shape.
At `h=8`, `p=64` both methods enclosed all 18 coordinates with rational
overlap on every run. The sequential baseline uses upstream `Newton.walk`
with 64 steps of `1/8`, gap `7/8`, position radius doubling each step
and `|step| dv = 15 dq/32`. It feeds each outgoing state to the next
step. The single polynomial has no intermediate states.

| Method | Degree | Work | Bytes | Generate ms | Check ms | Total s [min, max] |
|---|---:|---:|---:|---:|---:|---:|
| Single | 84 | 200 | 10,137 | 1.40 | 48.04 | 2.558 [2.413, 6.219] |
| Walk | 26 | 160 | 244,013 | 17.34 | 777.93 | 3.304 [3.165, 3.874] |

[Five alternating runs](cmd/powercert/arc.csv), medians, Apple M4 Pro,
Go 1.24.1, Lean 4.36.0. Generation includes reading launch and writing
the certificate; checker timing includes parsing and rational output.
Total includes Lake/Lean startup, elaboration and parsing answers in Go.
Builds, parameter selection and cross-method overlap tests are outside
the totals. The orders were selected by hand: a single degree 32 trial
at work 320 failed, and 96/320 also passed. This is not a measured
end-to-end search advantage. Reproduce after building `foundation/`:

```sh
GOMAXPROCS=1 TB_ARC_RUNS=5 go test -count=1 -run '^TestArcCertificate$' -v ./cmd/powercert
```

The unequal-mass spatial input passed at `−1/64` with 44/320. The
regression rejects the wrong sign, a corrupted inverse-cube coefficient
and a trial for `+1`. At `+1`, even 96/320 failed on this known escape.

### Why stop here?

* `clearance_ceiling` proves each trial squared separation must stay
  below twice its initial value. `Trial.diameter` bounds the **actual**
  diameter by `1.5 × launch diameter + 5 dq`. Increasing degree or
  changing the producer cannot make this checker complete.
* Even with a different clearance test, `Tube.budget` proves
  `(n+2)(n+1) ≥ 4(1+h²K₀)` and `δ ≤ 2^(−p−n−3)` with `K₀` computed
  from the actual launch distances. For this rotation `K₀=32/5`, so
  `h=8` requires `n≥40` and `δ≤2^−107` for 64-bit output. The chosen
  floors give `n=48`. At fixed launch the required tolerance shrinks
  exponentially in `|h|`. This argument needs no assumption of orbital
  stability. It applies to this comparison, not to all prediction or
  even all residual methods. It does not lower-bound the working
  precision needed to generate a particular trial.

## Compressed return clock (TB-42)

**Question.** For one fixed launch, can we access a distant physical
date without computing the states at all earlier returns? The following
is a conditional reduction. The launch is not an arbitrary real oracle.
Any algorithm claiming a result under TB-10 must derive the code and
its guarantees from the stated input, or explicitly charge additional
data. The [prior-work comparison](PRIOR_WORK.md#tb-42--a-fixed-launch-a-binary-date-and-a-variable-return-clock)
distinguishes this question from varying the rational launch and from
placing a hard language in a computable real velocity.

### What is proved

* Take a forward ordinary spatial solution, with every Cartesian velocity
  component bounded in absolute value by `2^b/4`. Let the true section
  dates `τ₀=0 < τ₁ < …` divide its future into segments. At phase
  `u ∈ [0,1]` in segment `n`, the date is
  `τₙ + u(τₙ₊₁−τₙ)`. Only rational phases are read.
* The symbolic sequence is a two-sided fixed point of a length-two
  substitution: `s(2n)=left(s(n))`, `s(2n+1)=right(s(n))`.
  There are `a` symbols; the three symbols around zero seed the query.
  One step doubles the number of segments, not their physical duration.
* [ReturnWindow](ThreeBody/ReturnWindow.lean) encodes the radius-`L`
  context at each segment using `a³ L` possible types for `L=2^k`.
  Three ancestor symbols cover the previous, current and next blocks;
  the offset selects the center. [ReturnPrefix](ThreeBody/ReturnPrefix.lean)
  shows how to certify a constant `B` for this word: every triple at a
  center in `[0,2B)` already occurs in `[0,B)`. Such a `B` exists by
  finiteness. Doubling preserves coverage; every relevant window has
  a representative centered in `[0,B L)`. The symbolic halo extends
  `L` places on either side. No negative-time dynamics is required.
* Supply approximate positive rational durations and a rational
  phase-to-distance evaluator **only for the first `B L` segments**.
  Let `μ>0` bound the approximate durations below. For rational
  `0 ≤ t ≤ μ 2^d`, set `e = 2^−(p+d+b+3)`. Require each initial
  duration and distance error to be at most `e`. Require that any
  two matching windows have true durations within `e` and true
  distances within `e` at equal phases. The last condition is about
  the dynamics, not just the word.
* The rational lookup therefore errs by at most `2e` per segment.
  [ReturnClock](ThreeBody/ReturnClock.lean) stores exact sums of
  approximate durations in a vector at each level. It visits one
  child per level, subtracting the left total when moving right.
  `Tracks.locate` finds a true instant at the selected phase within
  `2^d · 2e` of the target, even when rounding changes the selected
  segment. The pair distance changes at rate at most `2^b` by the
  Cartesian speed bound. `Rule.Fixed.fromPrefix` proves a rational
  answer with absolute error at most `2^−(p+1)`, hence interval width
  at most `2^−p`. For dyadic output one can request one extra bit,
  then round the two endpoints outwards on the `2^−(p+2)` grid.
  The theorem ends at the rational error bound.

### Cost and scope

For fixed `μ`, choose `d = O(1+log(1+t))`, charging the input time
denominator too. **If** a radius `n = O(p+d+b+1)` suffices for the
variation test (for instance, uniform exponential decay with known
constants), `Rule.size` allows `n < L ≤ 2n`. Thus only `O(B n)`
initial segments are needed. This uses previous dynamics over a short
prefix, not a whole-orbit approximation on the requested horizon.
There is no such cost conclusion for arbitrary slow decay.

With `w=a³L`, table setup uses `wd` rational additions and storage for
`w(d+1)` rational totals. Descent takes `d` comparisons, at most `d`
subtractions and one phase division. If all initial durations have
`q`-bit numerators and a common `q`-bit denominator, totals need
`O(q+d)` bits; subtraction and final division also pay the input
time length. Unrelated denominators can instead require `O(B L q)`
bits for a common scale. The simple lookup scans at most `B L`
contexts per type, each of `2L+1` symbols with `O(k+1)` transitions
per generated symbol. These are algorithm counts, not a formal
bit-complexity theorem. Charge the finite triple test, prefix generation,
local evaluator, precision refinements and proofs of coding and variation
separately. An arbitrary supplied phase function could itself hide the
prediction cost.

**Regression.** The artificial rule `A→AB, B→AA`, with a third symbol
padding the left, has approximate lengths 1 and 2. At even depth 100
the total is `(4·2^100−1)/3`. Tests in [Play.lean](Play.lean) query
the final quarter-offset, the endpoint, an out-of-bounds date and a tie.
With `B=7`, `L=2` the lookup selects early center 3 for the final
window `BAAAB`. The deliberately index-dependent readout checks which
representative was used. These are exact arithmetic tests, not an
observed three-body speedup. The theorem neither produces the coding
for a given rational launch nor proves that its motion has small
variation. Orientation recovery and full-state prediction would also
require more than this one rotation-invariant observable.

## Uniform sampling obstruction (TB-43)

Can one choose a step `h > 0` once and let each launch choose its own
finite code for the segments `[nh,(n+1)h]`? **No**, if the code must
meet TB-42's uniform locality premise to arbitrary accuracy. This already
fails for two periodic ordinary orbits.

### Exact launches and clocks

In [EulerClock](foundation/EulerClock.lean), `G=1`, each mass is `4/5`,
and the middle body is stationary at the origin. The outer bodies start
at `±(r,0,0)` with velocities `±(0,2,0)` respectively. Opposite positions
give an effective Kepler parameter `4/5 + (4/5)/4 = 1`. Using the pinned
`Ellipse.binary` and `Foundation.solves_iff`, `Scale.solves` proves the
three-body equations on all real dates. For `1 ≤ K` and `K² ≤ 2`,
`Scale.launch` gives `r = 2/(4+K²)`. The endpoint radius stays in `[r,2]`;
every velocity component has absolute value at most 4.

| `K` | `r` | eccentricity `e` | period `P` | tested discrepancy `δ` |
|---|---|---|---|---|
| `1` | `2/5` | `3/5` | `2π` | `1/2` |
| `√2` | `1/3` | `1/3` | `2π/(2√2)` | `1/8` |

At physical time `t` the radius is `(1−e cos E)/K²`, where
`E−e sin E = K³t`. During the middle half of the period `cos E ≤ 0`,
so the change from launch is at least `e/K²`. `Scale.criterion` holds
for every `0 ≤ δ < e/K²`, not just the two thresholds shown.

### What a finite state can remember

Let `c(n)` take finitely many values and require that appending the
same binary digit to equal states preserves equality. The readout sees
`c(n)` and fractional phase `u`, not `n` or the absolute date.
`Rule.Fixed.binaryStates` and `windowGap` in
[ReturnWindow](ThreeBody/ReturnWindow.lean) apply the shared
[ReturnGap](ThreeBody/ReturnGap.lean) argument to all TB-42 windows.
For each orbit and positive real `h`:

* If `h/P` is irrational, **every** such state map has equal states at
  two indices where the distances at the same rational `u ∈ [0,1]`
  differ by more than `δ`. Even an arbitrary real-valued readout must
  err by more than `δ/2` somewhere (`Gap.noReadout`). In particular
  every positive rational mesh fails for the first launch.
* If `h/P = m/q` in lowest terms, `n mod q` suffices: the full segment
  repeats after `q` steps. `residue` proves equality at all real phases.
  One period per step needs just one state. The two periods have
  irrational ratio, so no common positive real step works for both.

**Proof mechanism.** Choose equal states at distinct indices. Appending
all suffixes of a given length produces two blocks with identical states
at corresponding offsets. Start with blocks longer than a period. Their
relative phase in cycles is irrational. Subtract the nearest integer,
then double until the absolute remainder first reaches `1/4`; it is
at most `1/2` at that point. One block contains a periapsis while the
other is in its middle half-cycle at the same offset. Continuity gives
a rational offset still witnessing the strict gap. No orbit fitting,
distribution hypothesis on digits of π or simulated returns enter.

**Costs and limits.** The witness indices are unbounded. This does not
exclude codes built for a finite horizon, variable return times or
methods carrying a continuous phase. A `q`-state table can be exponential
in the bit length of `q`. For this family the exact launch determines
`K² = 2/r−4`, hence the period; no future measurements are needed.
The positive case proves agreement, not rounded evaluation. A practical
period clock must charge the precision of `P`, phase reduction and
inversion of Kepler time. TB-42 permits rational approximations of
**true** periods with error shrinking with the horizon; treating a
rounded period as the exact mesh forever is a different hypothesis.
Neither a bounded nonperiodic launch nor general fixed-launch hardness
follows from these controls.

## Launch-dependent clock (TB-44)

### Input and identification

Let `x,v` solve the spatial Newtonian equations for the given three
positive masses at all `t ≥ 0`. Fix `H ≥ 1` with masses at least `1/H`,
sum at most `H`, all pair distances in `[1/H,H]` and Cartesian speed
components at most `H` in absolute value. These are the hypotheses of
[`Safe`](ThreeBody/PhaseDrift.lean), not a test of boundedness from input.
Translations of the center of mass need not be bounded for the velocity
result. No periodicity, invariant torus or small mass ratio is assumed.

Newtonian similarity for `a > 0` gives ordinary solutions

```
x_a(t) = x(a³t) / a²,      v_a(t) = a v(a³t).
```

Given reference launch `x(0),v(0)` and candidate positions `p` and
velocities `w` at the same masses, take `a` to be the square root of
the reference 01 distance divided by the candidate 01 distance.
[`member`](ThreeBody/PhaseScale.lean) proves an iff: check `a>0` and
**all** the positions and velocities after scaling. This fixes the
labels and inertial orientation. No unknown rotation is recovered from
one distance. For rational launches a nonzero reference velocity
component gives a candidate rational `a` by division. If all vanish,
a nonzero reference position component gives a candidate `a²` instead.
Check positivity and the remaining rational equalities. These are
constant counts of scalar operations with input-dependent bit costs.
Deciding equality for arbitrary real inputs is not assumed effective.

### Which precision is needed?

Put `A = 1/(8H⁵)`, `d = 1/(16H²)` and `Δ = b−a`. Suppose
`1 ≤ a < b ≤ 2`, `T ≥ 1`, `A T ≥ H` and `12 Δ T ≤ d`.
`Safe.sensitivity` proves in the maximum coordinate norm

```
A Δ T ≤ ‖v_b(T) − v_a(T)‖ ≤ (H + 24H³) Δ T.
```

At every date, the separation of bodies 0 and 1 implies a projected
gap of at least `1/(2H)` on some axis. The third projection leaves
one extreme isolated by at least `1/(4H)`. During the next `d` units
of time each body moves by at most `1/(16H)` on that axis. The isolated
body therefore has a signed acceleration of magnitude at least `A`
throughout. Applying the mean value theorem to that coordinate gives
the lower bound on the **reference** velocity change. The two
reference dates differ by between `2 Δ T` and `12 Δ T`; the change
in velocity multiplier costs at most `H Δ`. This proves the lower
estimate even for nonperiodic motion. It need not hold for a particular
pair distance, which can be constant on a rotating solution.

For one reference evaluation at `b³T` with maximum errors `ε` in both
positions and velocities, rescale the result by `1/b²` and `b`.
If `‖x(a³T)‖ ≤ R`, `Safe.readout` proves the following simultaneous
error bounds for the desired launch `a` (also allowing `b=a`):

```
position: ε + (4R + 12H) Δ T,     velocity: 2ε + (H + 24H³) Δ T.
```

For example, take `ε = 2^−(p+3)` and round `a` up in `[1,2]` with
`Δ T ≤ min(d/12, 2^−(p+2)/max(4R+12H,H+24H³))`.
Then each absolute error is at most `2^−(p+1)`. For fixed bounds,
`p + log₂ T + O(1)` fractional bits for scale suffice. The lower
estimate requires this order to use one common answer for two
indistinguishable scales in the indicated range. It is **not** a
precision bound for perturbations in other directions. Forming the
time argument costs a cube and a product, with the bit length of
`T` and up to three times the scale length. Charge identification,
one full reference evaluation at up to `8T`, and output arithmetic.
The error inequalities are formal; this bit accounting and the
rounding prescription are not an implementation.

### Why initializing a fixed rotation fails

[`Safe.schedule`](ThreeBody/PhasePacking.lean) permits rational `L ≥ 1`
and arbitrarily small positive rational `D ≤ 1` with `A L ≥ H` and
`12 D L ≤ d`. On the grid `a_i = 1 + i D/N`, `0 ≤ i ≤ N`, each
pair `i < j` has a distinguishing **rational** date `L N/(j−i)`
between `L` and `L N`. Their velocity arrays differ by at least
`g = A D L`. The witness date can depend on the pair.

* `Schedule.count`: a reusable summary that is the only launch input
  to a time query needs at least `N+1` distinct values for error
  strictly below `g/2` throughout that horizon. That is logarithmic in
  horizon in **bits**, not linear running time.
* `Schedule.noFixedPhase`: take any compact metric phase space, any
  launch-independent isometry for each rational date, any fixed
  continuous velocity decoder and any initialization, even discontinuous.
  Some rational scale in `[1,1+D]` and rational date `≥ L` give error
  greater than `g/4`. Otherwise uniform continuity and a finite net of
  phases give a fixed finite summary at error below `g/2` for every `N`.
  Fixed torus translations are included. Changing frequencies with
  launch or using a horizon-dependent decoder is outside this argument.

**Regression.** [Rotation](ThreeBody/PhaseExample.lean) uses masses `4/5`,
stationary center, outer positions `±(1/a²,0,0)` and velocities
`±(0,a,0)`. All inputs on the rational scale grid are rational. The
reference `a=1` satisfies `Safe` with `H=3`. With `L=5832`, `D=2^−24`,
`g=3·2^−24`, [Play.lean](Play.lean) excludes a summary of `2^32` values
for `N=2^32` at error below `g/2`. This is a symbolic proof, not that
many integrations. These constants are sufficient, not optimized.

## Bounded motion approaching Euler rotation (TB-45)

**Which launch?** One real initial state `(X(0),V(0))` specified below,
with `G=1` and masses `(20/7,2/7,20/7)`. The ordering matters. The
solution is for physical times `t ≥ 0`. All vector errors use the
maximum over the three bodies of the Euclidean norm in space, so each
coordinate satisfies the same bound.

### Direct readout

Set `e=(cos t,sin t,0)`, `f=(−sin t,cos t,0)` and

```
λ = √(2+√69)                  c = 2λ/(λ²+5)
a = 10⁻⁶ exp(−λt)             q = a(e+c f)
q' = a(f−c e) − λq
trial = (−e+q, −20q, e+q)    speed = (−f+q', −20q', f+q')
```

These are inertial coordinates. The [mode calculation](foundation/EulerMode.lean)
gives the linearized solution and bounds the nonlinear acceleration
residual. The exact state differs from the formula. With `R=10⁻⁷`,
`W(t)=exp(−6t)`, [EulerTail.forecast](foundation/EulerTail.lean) proves

```
‖X(t)−trial(t)‖ ≤ R W(t)       ‖V(t)−speed(t)‖ ≤ 6R W(t).
```

`late` gives both errors at most `2^−p` for `6t ≥ p`.
[Check.lean](foundation/Check.lean) instantiates `t=2^100, p=256`.
This is an error theorem, not a table of rounded outputs. For a rounded
answer one could use `6t ≥ p+1` and reserve `2^−(p+1)` for evaluation.
The formula takes a fixed number of real operations; trigonometric
argument reduction, the input length of `t`, evaluation of the exponential
or a certified cutoff, and rounding still cost bits.

### Construction and launch cost

Write `F(y,t)` for Newtonian acceleration at `trial(t)+W(t)y(t)` minus
the derivative of `speed`. For `t<0` extend the forcing by its value
at zero, only to obtain the derivative at launch. Let `J` integrate
from the query date to infinity. The correction solves

```
y = W⁻¹ J J F(y)              X = trial + W y
V = speed − J F(y).
```

On the closed sup-norm ball `‖y‖ ≤ R` of bounded continuous functions,
all future distances are at least `19/20`. The pinned force bound
`4·6/(19/20)³ < 30` and the residual `≤6R W` give `‖F‖ ≤ 36R W`
pointwise. Each `J` divides an exponential envelope by six. Thus the
[weighted map](foundation/FutureIntegral.lean) preserves the ball and
contracts by at most `30/36`. `EulerTail.solves` verifies the nonlinear
equations through the foundation bridge, including at zero.

Starting from zero or any ball element, after `n` exact iterations
`launch` bounds the position error by `2R(5/6)^n` and the velocity
error by `10R(5/6)^n` using one further force integral. This counts
iterations, **not** finite arithmetic. Nested improper integrals still
need certified truncation and quadrature or a different representation.
The construction neither decides membership of arbitrary input data
nor proves the launch rational. The uncorrected trial launch is not
certified to have the same future.

### Physical content

`bounded` gives `‖X‖,‖V‖ ≤ 2`. The [shape proof](foundation/EulerShape.lean)
uses `⟨e,q⟩=a`: the trial's two adjacent edges are `e−21q` and `e+21q`.
Their lengths lie below `1−a` and above `1+a`, respectively. Each
length changes by at most `2R W ≤ a/5` under the correction. The exact
long-to-short ratio is therefore strictly above 1 at every finite
forward date and tends to 1. A positive period on any tail would repeat
one of these values arbitrarily late, contradicting that limit. This
is a forward-bounded, asymptotically periodic example. There is no
claim about negative times, recurrent nonperiodic dynamics, or nearby
launches.

## Finite backward recovery (TB-46)

For the **specific TB-45 solution**, choose a physical query time
`t ≥ 0`, precision `p ∈ ℕ` and lookahead `D ∈ ℕ` with `6t+D ≥ p`.
Use `D=p` without a time comparison, or, for rational `t`, take
`D=max(0,⌈p−6t⌉)`. [EulerBack.lean](foundation/EulerBack.lean) proves
that the following finite calculation has absolute error at most
`2^−p` for the whole state. Norms are maxima over bodies and over the
position and velocity blocks, with Euclidean norms within each vector.

```
B = 10⁶ · 4^(p+5D)       h = 1/B       N = D B
(P,U) = (trial(t+D), speed(t+D))
repeat N times:
    (P,U) = (P − h U, U − h M.accel(P))     # simultaneous update
```

`Back.read_error` proves this formula in exact real arithmetic.
`Back.launch_error` sets `t=0, D=p`. The elementary seed is computed
from the fixed constants in TB-45; it uses no measured future state.
The calculation reconstructs a short **future** interval of length
`D` relative to the requested date. It does not march from launch to
`t`. The launch case itself is an integration from `p` back to zero.
The comparison is with the exact TB-45 solution at every step, so it
selects that branch even though the numerical seed need not lie on it.

### Why the terminal uncertainty shrinks

If position error is at most `0.001`, the new gap estimate puts the
numerical state above `0.99` in all three distances. The pinned
acceleration Lipschitz constant there is `24/0.99³ < 25`. Use the
larger of position error and **one fifth** of velocity error for `r`.
Then a step amplifies existing error by at most `1+5h`. A unit-weight
estimate with exponent 25 would lose the benefit of terminal decay.

True speed and acceleration are bounded by 2. The mean value theorem
gives local position and velocity defects at most `2h²` and `50h²`.
Allowing an extra `h²` per numerical step, `Back.advance` gives

```
r_next ≤ (1+5h) r + 12h².
```

By TB-45, the exact seed error is at most `6·10⁻⁷ exp(−6(t+D))`.
Since `6(t+D) ≥ p+5D`, an initial numerical error up to `h` still
fits the following bound, preserved inductively by `Back.track`:

```
r_k ≤ exp(−p−5D+5kh)/1000 − 3h       (0 ≤ k ≤ N).
```

This bound stays below `0.001`, justifying every use of the gap
estimate. At `Nh=D` both errors are at most `2^−p`.

### Rounding and cost

`Back.certify` checks the mathematical implications of a finite trace;
`Back.rounded` allows any encoded state type and update. Supply a seed
within `h`, and an update within `h²` of the exact simultaneous step
**at its decoded input**, for decoded inputs of norm at most 3 with
gaps at least `0.99`. The proof establishes that every input used
meets those conditions. More generally the mesh only needs `Nh=D`
and `0 < h ≤ exp(−p−5D)/10⁶`.

For example, an implementation could enclose each Cartesian component
of the seed to error `h/2` and each step to `h²/2`, since `√3 < 2`.
The latter is a total update budget, including force evaluation and
rounding. These absolute budgets require order `p+5D` fractional bits.
Also charge the bit length of the time, argument reduction and
elementary function enclosures. No rounded primitive implementation
or bit-runtime theorem is supplied by this real-arithmetic proof.

The explicit formula uses `N` force calls, a constant number of state
arrays if streamed, and one elementary seed. A stored trace would have
`N+1` states. For `D=0` there are zero steps. For `D=p=64` the
sufficient count is `64·10⁶·2^768 ≈ 9.94·10^238`. This is an upper
bound for this choice of mesh, not a lower bound on prediction.
[Check.lean](foundation/Check.lean) verifies the shortened `t=10,p=64,D=4`
and zero-step `t=2^100,p=256` cases symbolically. The count rules out
this mesh for practical launch recovery. A high-order expansion in the
decaying amplitude is the next candidate.

## An unavoidable precision cost (TB-48)

**Input model.** Fix the exact masses `(20,2,20)/7` and an integer
date `n ≥ 0`. The initial position and velocity vectors are supplied
only through an approximation oracle. A query `k` returns an estimate
of each vector with Euclidean error at most `2^−k`. Any answer meeting
that tolerance is legal; no exact equality flag or correctly rounded
digit convention is assumed. The promise is an ordinary solution on
`[0,n]`, individual position and velocity norms at most 2, and pair
distances at least `19/20`. The output is just the 01 distance at `n`.

**Two indistinguishable inputs.** For the whole transcript, return
positions `(−A,0,A)` and velocities `(B,0,−B)` with `A=(1,0,0)` and
`B=(0,1,0)`. These integer answers are exact on a clockwise Euler
circle; `Precision.constant` proves the requested distance is 1.
Let `u=2π⌈n/(2π)⌉`. For the second input use the solution
`x(t)=X(u−t), v(t)=−V(u−t)` from TB-45. This input depends on `n`.
Time reversal preserves the equations and `0 ≤ u−n < 2π`. At `u`
the reference axes align exactly. Since `λ>3`, both initial errors
are bounded by `201·10^−6 exp(−λu) ≤ 2^(−3n)`. Thus the integer
answers remain legal for the second input at every `k ≤ 3n`.

The output on the second input is the short edge at `s=u−n`.
`EulerTail.margin` puts it below `1−10^−6 exp(−λs)/2`. Since
`s<8`, `λ<4` and `exp(1)≤4`, the discrepancy exceeds `2·2^−88`.
The same answer cannot have absolute error at most `2^−88` for both.

**Quantifiers.** [Precision.required](foundation/EulerPrecision.lean)
formalizes the stopping condition: for any set of requested precisions
and any proposed answer correct for every promised launch consistent
with those integer replies, the set contains a `k>3n`. This covers
adaptive deterministic queries because identical replies cause the
same next query and stopping decision. A finite prefix of legal replies
can be extended by finer approximations for either input. The Lean
statement concerns compatible inputs, not an implementation of an
oracle machine.

If requesting `k` places costs at least `k` bit operations (for example
unary precision requests), the cost on this transcript is `Ω(n)`,
exponential in the binary length of `n`. This does **not** require
`Ω(n)` separate calls, operations on the dynamics, or stored states.
It gives no such lower bound with unit-cost arbitrary precision, an
exact rational encoding, or a promise of the circular solution.
The second input is real, not proved rational or bounded beyond `n`.
This is independent of the large sufficient mesh count in TB-46.

## Finite exact formulas (TB-49)

**Model.** Fix the launch. Allow any complex constants and a finite
tower of differential fields in real physical time. At each step
adjoin an element `x` algebraic over the preceding field, or with `x′`
or `x′/x` in that field. Field arithmetic is available throughout.
Time is itself a primitive of 1. This includes exponentials, logarithms,
sines and cosines on regular branches: for example `exp(i f)` has
logarithmic derivative `i f′`, and `log f` has derivative `f′/f`.
Integration means a primitive in the same variable; arbitrary integrals
with a free parameter are not such an operation.

[Tower](foundation/KeplerTower.lean) starts with all constants of the
ambient field. [LiouvillianAt](foundation/KeplerInverse.lean) quantifies
over complex differential fields represented by function germs on a
right neighborhood of `t`. Each element and its derivative have
representatives obeying the ordinary derivative rule there. Equality of
germs means agreement on some `(t,t+δ)`, `δ>0`; a pole at the endpoint is
allowed. The tower, constants and interval may all depend on the launch
and date. There is no length or preprocessing budget. This is a semantic
definition of formulas, not a parser or a cost bound.

**Physical reduction.** `Inverse.obstruction` gives a witness in three
dimensions with `G=1`, masses `(4/5,4/5,4/5)`, x-coordinates
`(−2/5,0,2/5)`, y-velocities `(−2,0,2)` and all other components zero.
This planar Euler motion is ordinary for all real times. The 12 distance
is `r=1−(3/5)cos E`, where `E−(3/5)sin E=t`. In particular `r≥2/5`
and `E′=1/r`. For `s=r²`, direct differentiation and the circle identity
give

```
s′ = (6/5) sin E
z  = exp(i E) = (5/6) (34/25 − s − (s′)²/4 + i s′)
(a z² + b z + a) z′ = z²,    a = 3i/10,  b = −i.
```

Every tower stage is closed under differentiation, including algebraic
extensions by separability. Thus a readout of `s` would supply `z`.
Either `r` or the two position vectors would supply `s` by arithmetic.

**Why the phase is impossible.** `Rate.transcendental` proves the
stronger algebraic statement for `(a z²+b z+c)z′=z²` with `z≠0`
and constant coefficients `a,b,c` satisfying `a b≠0` in characteristic
zero. Suppose `z` is transcendental over the current stage `F`.

1. On `F(z)`, [freeze the coefficients](foundation/KeplerJet.lean)
   and differentiate with `δz=z′`. This commutes with physical
   differentiation since the rate is autonomous with constant
   coefficients. The kernel of `δ` is `F`.
2. For a primitive `y` over `F` in `F(z)`, `δy` is constant. If nonzero,
   the rational derivative `dy/dz` would be a nonzero constant times
   `a+b/z+c/z²`. Subtracting the derivative of a multiple of `az−c/z`
   leaves a nonzero multiple of `1/z`, impossible by coefficient
   comparison. For an exponential step `δy/y` is constant; a nonzero
   value would force a rational logarithmic derivative with nonzero
   constant part at infinity, impossible by degree. Hence in both
   cases [the element already belongs to F](foundation/KeplerRate.lean).
3. An algebraic step preserves transcendence. If a transcendental
   generator `x` made `z` algebraic over `F(x)`, exchange makes `x`
   algebraic over `F(z)`. Differentiate its monic minimal polynomial.
   In the primitive case the negative next-to-leading coefficient divided
   by the degree `n` gives `y` with `y′=x′`. In the exponential case
   the constant coefficient gives `y` with `y′/y=(xⁿ)′/xⁿ`. Step 2
   puts `y` in `F`. Since `x−y` or `xⁿ/y` is constant, `x` would
   already be algebraic over `F`, a contradiction.

**Interpretation.** This excludes universal finite Liouvillian readouts,
even tailored to the launch and even locally. It does not exclude other
special functions, implicit inversion, precision-dependent algorithms,
or a rule required only at isolated dates. For this witness `E` lies
between `t−3/5` and `t+3/5` with strictly increasing mean anomaly;
ordinary bisection illustrates why nonexpressibility does not imply
computational hardness. See the [prior-work comparison](PRIOR_WORK.md#tb-49--which-general-formulas-can-be-excluded)
for the classical results and the scope of the formal proof.
