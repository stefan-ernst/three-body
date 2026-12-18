# Archived cost analyses

[Research index](README.md) · [Current record](../COST.md)

## Single-arc full-state check (TB-39)

For rational launch data and nonzero signed rational `h`, the
[producer](../cmd/powercert/arc.go) expands positions `P` in `u=t/h`
directly from launch. It uses fixed-point convolutions and the identity
`2s w′ = −3s′ w` for `s` a squared distance and `w=s^(−3/2)`.
The scale is `launch denominator × denominator(h) × 2^work`. At degree
`D` this takes `O(D²)` integer operations for a fixed number of bodies;
operand lengths, square roots, encoding and checking still matter.
The `-spatial` file's radius field is unused. The `-arc` argument takes
a reduced integer or fraction. Time zero needs only the launch.

The [checker](../foundation/CheckArc.lean) reads the launch, horizon and
target bits separately. It tests nine position and three inverse-cube
integer polynomials via the pinned `Newton` checker, including clearance
and `‖h² A(P) − P″‖ ≤ δ` throughout the interval. No sampled residual
or assumption about the series tail enters the theorem. For gap floors
`dᵢⱼ`, put `K = maxᵢ 4G Σⱼ≠ᵢ mⱼ/dᵢⱼ³`. The [comparison](../foundation/Envelope.lean)
uses `B(u) = δ(1+u)^(n+2)` and `(n+2)(n+1) ≥ 4(1+h²K)`.
The launch position error must be strictly below `δ`. The bounds on
position and physical velocity are `δ2^(n+2)` and `δ(n+2)2^(n+1)/|h|`,
respectively, in the maximum of three Euclidean norms. Each radius must
be at most `2^(−p−1)`. [WholeArc.sound](../foundation/WholeArc.lean) proves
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

[Five alternating runs](../cmd/powercert/arc.csv), medians, Apple M4 Pro,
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

## Uniform sampling obstruction (TB-43)

Can one choose a step `h > 0` once and let each launch choose its own
finite code for the segments `[nh,(n+1)h]`? **No**, if the code must
meet TB-42's uniform locality premise to arbitrary accuracy. This already
fails for two periodic ordinary orbits.

### Exact launches and clocks

In [EulerClock](../foundation/EulerClock.lean), `G=1`, each mass is `4/5`,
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
[ReturnWindow](../ThreeBody/ReturnWindow.lean) apply the shared
[ReturnGap](../ThreeBody/ReturnGap.lean) argument to all TB-42 windows.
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
[`Safe`](../ThreeBody/PhaseDrift.lean), not a test of boundedness from input.
Translations of the center of mass need not be bounded for the velocity
result. No periodicity, invariant torus or small mass ratio is assumed.

Newtonian similarity for `a > 0` gives ordinary solutions

```
x_a(t) = x(a³t) / a²,      v_a(t) = a v(a³t).
```

Given reference launch `x(0),v(0)` and candidate positions `p` and
velocities `w` at the same masses, take `a` to be the square root of
the reference 01 distance divided by the candidate 01 distance.
[`member`](../ThreeBody/PhaseScale.lean) proves an iff: check `a>0` and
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

[`Safe.schedule`](../ThreeBody/PhasePacking.lean) permits rational `L ≥ 1`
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

**Regression.** [Rotation](../ThreeBody/Examples/PhaseExample.lean) uses masses `4/5`,
stationary center, outer positions `±(1/a²,0,0)` and velocities
`±(0,a,0)`. All inputs on the rational scale grid are rational. The
reference `a=1` satisfies `Safe` with `H=3`. With `L=5832`, `D=2^−24`,
`g=3·2^−24`, [Play.lean](../Play.lean) excludes a summary of `2^32` values
for `N=2^32` at error below `g/2`. This is a symbolic proof, not that
many integrations. These constants are sufficient, not optimized.

## Finite backward recovery (TB-46)

For the **specific TB-45 solution**, choose a physical query time
`t ≥ 0`, precision `p ∈ ℕ` and lookahead `D ∈ ℕ` with `6t+D ≥ p`.
Use `D=p` without a time comparison, or, for rational `t`, take
`D=max(0,⌈p−6t⌉)`. [EulerBack.lean](../foundation/EulerBack.lean) proves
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
[Check.lean](../foundation/Check.lean) verifies the shortened `t=10,p=64,D=4`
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

**Quantifiers.** [Precision.required](../foundation/EulerPrecision.lean)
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

[Tower](../foundation/KeplerTower.lean) starts with all constants of the
ambient field. [LiouvillianAt](../foundation/KeplerInverse.lean) quantifies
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

1. On `F(z)`, [freeze the coefficients](../foundation/KeplerJet.lean)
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
   cases [the element already belongs to F](../foundation/KeplerRate.lean).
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
