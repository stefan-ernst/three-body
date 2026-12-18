# R16-block · A spatial forecast from one launch expansion

**TB-86 · Version 1 · 18 December 2026** · [Register](../RESEARCH.md) ·
[Prior work](../PRIOR_WORK.md#tb-86--one-affordable-spatial-block) ·
[Exact calculation](r16_block.py)

Can one pay for **both** the state and the certificate of an appreciable
turn, using only the launch? **Yes for the query below**, by a finite
integer calculation. The key is to construct the two-time polynomial
directly from its source derivative and diagonal. One block suffices;
there are no intermediate initial conditions, numerical orbit samples
or learned parameters. The certificate includes an enclosure argument
for the whole interval even though only the endpoint is requested.

This is a paper derivation with a reproducible arithmetic witness.
[BlockCheck.sound](../ThreeBody/BlockCheck.lean#L154-L174) is proved in
Lean. The specialization and execution below are **not a Lean replay**
of this instance. TB-85 needs an efficient equivalent evaluation of the
same Boolean for portable replay. TB-88 needs the bounded Go producer
and independent comparison. Neither an R16c grid membership test nor
a speed advantage over numerical propagation follows.

## 1. Query and physical scale

Use inertial Cartesian coordinates, time origin zero and units satisfying
`G=1` (time unit `sqrt(length unit³ / (G physical × mass unit))`).
Choose the rows in this order; no recentering.

| body | mass | position | velocity |
| --- | ---: | --- | --- |
| 0 | 1/2 | (0,0,0) | (0,0,0) |
| 1 | 1/16 | (1,0,0) | (0,0,3/4) |
| 2 | 1/16 | (0,4,0) | (−3/8,0,0) |

Request **`T=+1`, `p=32`**, all nine positions then all nine velocities,
body major, `x,y,z` within body. The error target is `2⁻³²` for the
Euclidean norm of this entire vector. The two relative radii and the
first relative velocity have scalar triple product 3. In isolation the
two inner bodies would have circular relative speed `sqrt(9/16)=3/4`
and period `8π/3`. The outer speed is the circular two-body scale at
radius four in a perpendicular plane. These are choices at launch,
not Kepler orbits used for prediction. For instance the outer body's
contribution to the inner **relative** x-acceleration is
`−1/(16·17^(3/2))` at zero, and body 0 accelerates in both x and y.

The [predeclared check](../PRIOR_WORK.md#tb-86--one-affordable-spatial-block)
(Windshift TB-86, comment 6678) required the actual relative z at the
date to exceed `3/5`. The result in §4 encloses the relative coordinates
in `(0.731,0.732) × (−0.001,0) × (0.681,0.682)`, using even `2·2⁻³²`
per difference. That is about 43° from the launch direction. In
particular `z > (9/10)x > 0` gives a lower bound on the turn without
using an angle in the acceptance test.

## 2. A finite proposal

Use [R16-check's coordinates](../ThreeBody/BlockArc.lean#L21-L48).
Append the three positive inverse lengths `w` in order **01,12,02**.
For an edge `i,j` let `x=xⱼ−xᵢ`, `v=vⱼ−vᵢ`. The field `f` has
position derivative equal to velocity, acceleration contributions
`mⱼ x w³, −mᵢ x w³` for the two bodies, and `w′=−w³(x·v)`.
The query sign is positive. For a negative query the proposal would
use `σ f` and its signed derivative throughout, keeping physical
velocities at launch and readout.

Set `n=d=0`: `2ⁿ=1` cell, rate `2ᵈ=1`, horizon `H=1`, normalized
source `v` and target `u` in `[0,1]` (hereafter `v` is a time variable).
Each scalar `c` uses a width-one [Column](../ThreeBody/BlockColumns.lean)
with row `[c]`, no steps, column `[1]`. Include **all** powers specified
below exactly once, even zeros. Put `S=2¹¹²`, `F(x)=floor(Sx)/S`;
floor means toward minus infinity. Use exact intermediate products.

1. **State `Y`, degree 96.** Use the physical launch exactly, and
   `isqrt(floor(S²/g))/S` for squared gaps `g=1,17,16`. For
   `h=0,…,95`, set
   `Y[h+1]=F([v^h] f(Y[0:h])/(h+1))`, with inclusive prefix.
   Products use ordinary convolutions of normalized Taylor coefficients.
   The three reciprocal components are independent coordinates.
2. **Matrix `A`, degree 48.** Set `A[h]=F([v^h] Df(Y))` entrywise,
   `0≤h≤48`, with all 441 entries present. The edge derivatives
   before multiplying by masses and signs are
   `w³ dx + 3w² x dw` and
   `−w³(dx·vrel+x·dvrel) − 3w²(x·vrel)dw`.
   Differentiate on the full 21-space, not just along physical data.
3. **Kernel `K`, total degree 36.** Seek
   `∂ᵥK = −K A` with `K(u,u)=I`. Write `K[i,j]` for the matrix of
   `u^i v^j`. For `i=0,…,36`, in increasing order, set

   ```
   K[i,0]   = (if i=0 then I else 0) − ∑_{t<i} K[t,i−t]
   K[i,j+1] = F(−(∑_{b=0}^j K[i,b] A[j−b])/(j+1)),  0 ≤ j < 36−i.
   ```

   Each strip depends only on earlier coefficients. The first line
   forces the diagonal exactly even after flooring the other terms.
   The second makes the source residual below total degree 36 at most
   `36/S` per coefficient. **Keep the entire product** through total
   degree 84 when testing. This replaces 21 perturbed launches,
   adjugation and multiplication of two one-time factors.
4. **Readout.** The right endpoint uses cell zero at fraction one.
   Floor each physical component of `∑ Y[h]` to 36 fractional bits.
   No kernel or inverse length enters the readout.

Use the [Candidate](../ThreeBody/BlockCheck.lean#L32-L81) scalars

```
r=2⁻⁴⁶,   δ=2⁻¹¹²,   M=2¹⁷,   ε=1/8,   B=2⁻⁶⁶.
```

Here is the budget logic. There are 703 kernel keys; even coefficient
magnitude 8 costs `21·703·8 < M`. Give `ε` and `MB/r` each `1/8`.
The defect loses fewer than 15 bits to key count (§3); quadratic terms
of size `r²` then have seven bits to spare before reaching `B`.
The state residual needs about `66+15=81` bits, its linearization
`81−46=35`, and the backward residual `3+5+12=20`. Orders 96, 48 and
36 allow extra terms relative to these targets at a planning rate of
one bit per order; the grid adds 16 bits beyond 96. This **does not
assume** such decay. These fixed choices are paid for by checking the
finite polynomials themselves. No continuation or Taylor convergence
estimate for the true orbit is a premise.

## 3. Exact decision without the expanded lists

At `n=0` the word type has one element.
[Net.read_empty and energy_eq](../ThreeBody/BlockTrain.lean#L175-L199)
give order mask 1, neighbor mask 0 and energy equal to the square of
the scalar read. Thus both join tests always pass. The definitions of
`read_plus`, `read_times` and [Poly.coeff](../ThreeBody/BlockPolynomial.lean#L29-L52)
give ordinary addition and multiplication **with multiplicity**.
For `b≥0` the remaining `Poly.test` is exactly

```
L · max_e |c_e| ≤ b,    L = number of distinct syntactic powers,
```

with maximum zero for empty support. This follows by taking the
nonnegative square root in each test. It is essential to retain the
support of a polynomial whose coefficients cancel. For example the
diagonal has 37 keys, although its value is zero.

For a direct replay of [Arrays.passes](../ThreeBody/BlockColumns.lean#L143-L159):

* In `f(Y+rX)−Y′−A(rX)`, use a sorted multiset of error indices for
  the `X` monomial and a dense source line per multiset. Each input
  source support for one such key starts at zero and is contiguous.
  Products add the upper degrees, unions take the maximum, and the
  differentiated full state has powers `0,…,95`. These rules follow
  from Cartesian product, append and `derivV` in `Poly`. They remain
  valid for zero lines. The extra constant zero from the self force
  already has a key. In particular, the exact counts per output are:

  ```
  position      97 + 21·49                                      =  1126
  acceleration  385 + 2(289+193+97) + 3·289
                    + 4(193+97+1) + 16·49                       =  4358
  reciprocal    (481+385+289+193) + 12(385+289+193+97)
                    + 12(289+193+97+1) + 8·49                  = 20268
  ```

  For acceleration, choose one of two edges for a positive power
  of its error in `w`; there are three distinct position errors
  without that power and four edge/position choices with it.
  For a reciprocal there are 12 single position or velocity choices
  and 12 same-axis position/velocity pairs. Each remaining singleton
  from the dense `A` contributes 49 powers. `expanded` computes these
  unions by multiplication, independently of the Jacobian formula.
* Each `K` entry has `37·38/2=703` keys. In `∂ᵥK+KA`, strip `i` has
  source powers `0,…,36−i+48`, covering the derivative, so
  `L=703+37·48=2479`. A zero `A` line may skip arithmetic **after**
  allocating these keys. For `I−K(v,v)` collect by `i+j`.
* Check every entry on the whole square, including above the time
  diagonal. In integer units the common denominators for defect,
  kernel, backward and diagonal are respectively `16 S⁵, S, S², S`.
  Compare by cross multiplication. No magnitude is estimated by
  evaluating a polynomial at selected times.

These identities explain how to decide the original checker for this
shape. In particular no tolerance, test or key is relaxed. A Lean
fast path can prove the singleton reduction first and commute
collection through append and multiplication using
[BlockRepair](../ThreeBody/BlockRepair.lean#L83-L103) and
[BlockForm](../ThreeBody/BlockForm.lean). The high-cost step to avoid
is allocating `Poly.mul` before collecting, even at depth zero.

## 4. Finite witness

From the repository root, with Python 3.11+ on Unix:

```
/usr/bin/time -l python3 research/r16_block.py   # macOS
```

`propose()` packs only the coefficients and answer. `check(data)`
reads fresh arrays, recomputes the launch and rounding tests, expands
the perturbed field and checks the four maxima. It does not call the
proposal or read its work arrays. This is a separate arithmetic check
in the same script, sharing query, shape and constants. The following
are the `L`-weighted maxima across entries; the script prints their
integer numerators at the denominators of §3.

| Test | Witness | Required |
| --- | ---: | ---: |
| defect | numerator has 488 bits, hence `<2⁻⁷⁶` | `≤2⁻⁶⁶` |
| kernel | `18981/16` | `≤131072/21` |
| backward | numerator has 173 bits, hence `<2⁻⁵¹` | `≤1/168` |
| diagonal | `0` | `≤1/42` |

The launch reciprocal floor brackets the positive root within `δ`
by the integer square-root inequalities. Physical launch discrepancies
are zero. Both `r` and the rounding error `≤2⁻³⁶` are at most
`1/(10·2³²)`. The strict budget is

```
2(Mδ + H(εr + MB))/r = 1/2 + 2⁻⁴⁸ < 1.
```

Thus the calculation supplies the tests for `check q c = some c.answer`.
The exact answer numerators, common denominator **`2³⁶`**, are:

```
x0     2044579357      134042208      522117887
x1    52295445398      120477763    47355213911
x2   -25702407298   273685091515        7450539
v0     3891134337      267699527     1537212346
v1   -31300737125      239734684    39219694936
v2   -25598141355    -2381330903       22213847
```

Only the masses, launch, date and precision are inputs. The numbers
above are for comparing outputs. The conclusion of `BlockCheck.sound`
is existence and uniqueness on the signed segment and the Euclidean
bound, conditional solely on the checker equality. Here that equality
rests on §3 and external integer execution, not a new kernel proof.

## 5. Resource ledger and Go handoff

Ceilings fixed before verification: **120 s** for proposal plus its
check, **300 s** for separate replay, **2 GiB** peak per process,
**32 MiB** certificate. Exactly one attempt, no rejected prefix.
Rejection can cost the whole attempt. Stop on the first rejection,
resource exhaustion or mismatch; return inconclusive. No rerun with
changed parameters. The single macOS arm64 calculation took **2.379 s**
for proposal and **9.064 s** for checking, **11.49 s** wall overall,
**50,593,792 bytes** peak RSS. A 120 s alarm covered both. The shell
refused the virtual-memory limit, so the memory comparison uses
measured RSS. This times neither Go nor Lean.

* **Transport.** `21·97 + 441·49 + 441·703 + 18 = 333687` signed
  integers at scale `S`, **5,338,992 bytes** at 16 bytes each. Order
  is `Y[l,h]`, `A[l,b,h]`, `K[l,i,b,j]`, answer, last index fastest,
  big-endian two's complement. The local witness fixes the query,
  scalar budgets and support by construction. TB-85 must bind those
  in the portable record. Even [TB-70's wire](../ThreeBody/BlockWire.lean#L145-L177)
  fits when bit packed: `|z|≤8S` gives `Bits 115`, hence ≤467 bits per
  rational, 7 for the unit boundary. Allow 97 bits for unary powers
  (kernel pair ≤38), two for width, one list bit: ≤574 per term.
  `333669·574 + 903 + 4 + 23·467 < 192000000` bits including list
  terminators, `n,d`, budgets and answer. Avoid a heap list of Bools.
* **Products.** Cache `w²,w³,x·vrel` by order. At most
  `3·19·96·97/2=265392` integer multiply-adds for the proposal's scalar
  convolutions. At most `9+9·5+3·13=93` Jacobian lines can be nonzero.
  The kernel recurrence therefore costs at most
  `21·93·36·37·38/6=16475508` multiply-adds (sum `j+1` over strips).
  One full backward check costs at most
  `21·93·703·49=67274991`; even dense replay costs `319013667`.
  The defect uses at most
  `3(98²+291·98+3(99²+99·580)+1369·580)=3101415` convolution pairs
  by the retained sizes of trial, square, cube, differences and
  radial product. Thus under 90 million convolution pairs including
  construction and check; under 71 million for separate sparse replay.
  These counts exclude additions, scans, divisions, packing and I/O.
  At these ceilings the corresponding overall rates to budget are
  750000 and 237000 pairs/s respectively. The Python timing establishes
  plausibility; enforce the real deadlines in each client.
* **Heights.** Check `|z|≤8S` on stored coefficients. For early abort
  in Go enforce this on each write. The worst expanded reciprocal
  component has `12·98⁵ < 2³⁷` raw field summands, each at most `8⁵`
  in real units. With scale `16S⁵=2⁵⁶⁴`, derivative and linear terms
  and a further factor `<2¹⁵` for support, even the absolute partial
  sums and weighted maxima fit in 640 magnitude bits. The same bound
  covers the shorter proposal convolutions. Kernel products use at
  most `21·37` terms of size `64S²` per coefficient, plus `36·8S²`
  for the derivative. Floor divisions reset the grid; no iterated
  factorial denominators. Use signed wide accumulators or reusable
  `big.Int` scratch, and **floor** division for negative numerators.
* **Live storage.** Keep the packed buffer, one decoded set, one
  `21×85` residual strip and the defect lines. The latter total
  `9·1126+9·4358+3·20268 < 111000` scalar slots. A flat implementation
  can use 500000 slots for the coefficients and residuals together
  (333687 + 111000 + 1785, leaving over 50000 for edge caches,
  temporary convolutions and row sums). At 256 bytes/slot plus two
  32 MiB transport buffers this is below 200 MiB before runtime and
  allocator overhead. Reuse scratch; do not keep per-product histories.
  Separate replay has the same array bound without generation.

For TB-88 build the untrusted proposal from the parsed launch every
time. Validate domain, dimensions and resource bounds before allocation.
For other dates inside a unit block use the fraction `|T|`, exact
rational evaluation, and price its denominator separately. For other
launches recompute squared gaps and coefficient scales; the fixed
sixteenths/eighths in the witness are only for this query. Always
recheck the full candidate on the actual query. No general success
rate or cost follows for arbitrary inputs.

## 6. Why the proved search is a different price

[Search.scheduled](../ThreeBody/BlockSchedule.lean#L108-L118) uses four
levels of pairing: a sufficient tuple with all fields ≤`W` is reached
in at most `(W+1)^16` attempts. [Scale](../ThreeBody/BlockAttempt.lean#L85-L90)
alone requires `k≥36`, `10u≥6k+5`, hence `u≥23`, `D=16u≥368`.
Even inserting just `W=36` gives `37^16 > 10²⁵` for the envelope.
This is neither a sufficient tuple nor a lower bound on rejections.
The hypotheses of [R16-learn §5](R16-learn.md#5-finite-quantitative-theorem)
are not established here. Its [§14](R16-learn.md#14-the-launch-only-machine)
charges every prior attempt including compilation at 22 starts.

Two **representation-specific lower bounds** are stronger evidence:

1. With feature degree parameter `d≥1` (not the cell exponent),
   `b=(d+l d+1)^21 ≥ 2²¹`. [Setup.cap](../ThreeBody/BlockCompile.lean#L19)
   is `b²+ab+1 > 2⁴²`. Even a single explicit terminal vector of that
   many bits is over 512 GiB. This applies to that padded branch; it
   says nothing about reachable rank or a possible `d=0` trial.
2. In [Flat.repair, fixed, times, outer](../ThreeBody/BlockRepair.lean)
   all repaired lines are nonempty, `fixed 0` has length one,
   and multiplication multiplies lengths. Consequently
   [laplace](../ThreeBody/BlockCofactor.lean#L14-L41) on the substituted
   21-row matrix has length at least `21!` by induction, even with
   zero entries. The weight is nonempty and the kernel flat-maps 21
   outer products. **One kernel entry** already exceeds the certificate
   ceiling on the list-length prefix alone in `Wire.list`. This affects
   even the first fully materialized trial. A lazy budget rejection
   need not construct it; a returned literal certificate must encode it.

There is a corresponding pitfall even with the new small certificate:
one literal reciprocal defect in `Poly.mul` has `12·98⁵=108470495616`
field terms before collection. Paying a byte per term would exceed
memory. Section 3 gives a direct replacement for that execution order.
The savings are from a different proposal and exact early collection,
not a smaller constant in the TM2 polynomial. The proof of soundness
applies to either proposal. The uniform long-horizon theorem of
[R16-integration](R16-integration.md) applies to its own algorithm.
