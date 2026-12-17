# One unstable Euler ellipse: return bound and Cartesian check

How long does a small vertical speed take to become visible if energy,
angular momentum and initial positions agree exactly? In five observed
departures, reducing the perturbation by a factor of 256 delayed the
first sampled crossing by **101 reference periods** each time. The
vertical return predicts about 100.92 periods per factor of 256.

[Protocol and stopping rules](../../PRIOR_WORK.md#tb-56--finite-check-of-the-euler-separation-mechanism)
· [Raw output](results.txt) · [Rejected initial run](failed-fma.txt)
· [Theory, §§6–7](../../paper/launch-rows.pdf) · [R13, §9](../../paper/restart-tube.pdf)

## Measurements

`n` sets the rational perturbation `s=2^−n`. At whole reference
periods compare the vertical vector `(z/k, ż)` against the linear
prediction. Stop at norm ≥0.001 or 512 periods. The last two columns
use 32,768 steps per period. The error is the Euclidean difference
divided by the linear norm at the stopping sample.

| n | Linear crossing | 16,384 steps | 32,768 steps | Peak sampled norm | Relative vector error |
|---:|---:|---:|---:|---:|---:|
| 16 | 75 | 75 | 75 | 1.0240e−3 | 7.86e−6 |
| 24 | 176 | 176 | 176 | 1.0282e−3 | 7.93e−6 |
| 32 | 277 | 277 | 277 | 1.0325e−3 | 7.98e−6 |
| 40 | 378 | 378 | 378 | 1.0368e−3 | 8.02e−6 |
| 48 | 479 | 479 | 479 | 1.0412e−3 | 8.05e−6 |
| 56 | >512 | >512 | >512 | 2.4931e−5 | 1.67e−7 |
| 64 | >512 | >512 | >512 | 9.7386e−8 | 1.74e−7 |
| 16, elliptic control | >512 | >512 | >512 | 3.2959e−5 | 2.88e−7 |

**The all-seven crossing requirement failed.** `>512` means no
crossing was seen at the sampled times through the cap. There was
no extension. The control uses a different mass ratio, not another
member of the unstable same-level family.

Across both step sizes, maximum sampled absolute deviations in specific
energy and normalized spin were 7.07e−11 and 1.80e−11. Step halving
changed the terminal vertical vector by at most 5.28e−6 relative to
the fine result. These diagnostics are not rigorous trajectory bounds.

## Physical launch and comparison

Take `G=1`, eccentricity `e=4/5`, `β=59/500` (control `13/250`),
`k=1/β`, `m=k−1`, `μ=m/(8+m)`. Give the two masses 4 positions
`(±k,0,0)` and the third mass `m` the origin. The respective velocities
are `(±v,±1,μw)` and `(0,0,−(1−μ)w)` with

```
v=e(1−μs²)/(1+μs²),   w=2es/(1+μs²).
```

Thus `v²+μw²=e²` exactly ([Lean conic identity](../../ThreeBody/LaunchRows.lean)).
For each fixed β, specific energy is `−9/50`, specific spin is
`(0,0,k)`, and `1/2 < k² · 9/50 < k²/2` puts the family on the
compact collision-free level of the paper. The unperturbed launch
`s=0` is a planar Kepler ellipse at true anomaly π/2; the initial
planar radial speed is `e`. Its physical period is `2πk/(1−e²)^(3/2)`.
`z` is one base body's height minus the axial body's height.

[main.go](main.go) divides both time and positions by `k`, so the
speeds are unchanged and the three force weights are `4β,4β,1−β`.
Classical RK4 advances all 18 Cartesian entries using pairwise forces.
Spin and energy are measured per unit base mass in the scaled units.
The linear calculation supplies no force or state to the integration.
It uses a floating midpoint of the enclosure below, iterated at whole
periods. The two calculations share the initial vertical speed only
as perturbation data. Binary64 rounds the conic, including the tiny
radial correction for large `n`; exact equality refers to the rational
inputs. The small vertical speeds are stored directly.

## Why the linear classification has an error bound

With `r` the planar half-base length and `θ` true anomaly, the vertical
linearization has `z̈=−(8+m)z/r³`. Write `y=z/r`. The Kepler identities
`r=k/(1+e cos θ)` and `θ̇=k/r²` give

```
y″ + [1 + 7β/(1+e cos θ)] y = 0,  primes in θ.
```

Compare [Hu et al. (7.12)](https://arxiv.org/abs/2308.00338).
At each reference period `(y,y′)=(z/k,ż−e z/k)`. The screening grid
selects `b=1000β` by approximate trace only. [return.go](return.go)
recomputes the two selected returns from scratch with integer arithmetic.

1. In a quadrant starting at `θ₀` set `(c,s₀)=(cos θ₀,sin θ₀)`,
   `a=64`, `q=j+x`, `0≤x≤1`, `j=0,…,63`, and
   `tan((θ−θ₀)/2)=q/a`. Write `U=a²+q²`,
   `V=5U+4[c(a²−q²)−2s₀aq]`. Then `V=5U(1+e cos θ)≥U`.
   The local transfer matrix satisfies `H P′=BP` (now in `x`),
   `P(0)=Id`, with

   ```
   H=1000UV, B₁₂=2a·1000V, B₂₁=−2a(1000V+35bU), B₁₁=B₂₂=0.
   ```

2. Use scale `S=2^96`. A truncated recurrence gives a degree-16
   integer matrix polynomial `Q` starting at `S·Id`. Recompute
   **every** coefficient of `BQ−HQ′` through degree 19. Let `D` be
   the largest sum of absolute coefficients of any one entry.
   `H≥1000a⁴` and `‖B/H‖∞≤2(1+7·0.32/0.2)/64<1/2`. Variation of
   constants for each column therefore bounds the entrywise error
   of `Q(1)/S` by `2D/(1000a⁴S)`, since `exp(1/2)<2`.
   No recurrence accuracy assumption enters this bound. Polynomial
   factors and derivative multipliers fit int64: the coefficient
   absolute sums of `U,V` are at most `2a²,18a²`, respectively,
   and `16·1000·36a⁴ < 2^44`. Products with `Q` use `big.Int`.
3. Compose all 256 enclosures. For entries `x/S,y/S` with errors
   `d/S,f/S`, add `|x|f+|y|d+df` per product in units `1/S²`.
   After summing, shift by 96 bits and add two integer units to cover
   truncation of the nominal product and the error bound. The final
   comparisons use integers, before any decimal output.

The trace is in `(−2.003019618210,−2.003019618209)` and the
upper-right entry is in `(0.036189986515,0.036189986517)`.
The Wronskian is constant, so the determinant is one. The return has
an expanding eigenvalue ≈−1.056481599447; a pure vertical speed is
not its stable eigenvector because the upper-right entry is nonzero.
The control trace is in `(−0.002354,−0.002353)`. This is a
computer-assisted bound on the **linear** return, not a Lean proof.
The ellipse has extra Kepler identities, so it is not an example of
hyperbolicity surviving all polynomial identities in [R13](../../research/R13.md).

## Reproduce

From the repository root (recorded with Go 1.24.1, darwin/arm64):

```sh
go test ./cmd/eulercheck
go run ./cmd/eulercheck
```

The command deliberately exits **1** after printing the rows because
two required crossings were absent. `linear_until` and `cartesian_until`
are stopping periods, not event indicators at the cap. The comparison
uses the fine result as denominator in `relative_step_change`; the
coarse rows have zero in that field by definition.

In the rejected first run the two opposite in-plane forces on the
axial body did not cancel. An arm64 fused multiply-add retained an
unrounded product against a rounded one. `TestSymmetricForce` reproduced
the error independently with x-acceleration `−7.07e−18` instead of
zero. Explicit `float64` product rounding before both accumulations
restores cancellation. The replay checks mirror symmetry after every
step without projecting onto it. No experimental parameters changed.
The first run demonstrates why small energy drift alone cannot validate
this comparison.
