# R8-A · What is left after paying for the endpoint?

Version 1 · 24 December 2026 · TB-242 · [General question](../ACTIVE.md#the-open-question-for-tb-1)
· [Comparison](../PRIOR_WORK.md#tb-242--a-fixed-integer-sign-and-the-cost-of-writing-an-endpoint)
· [Lean](../ThreeBody/EndpointSign.lean) · [Contract](../scripts/contracts/EndpointSign.lean)

**Paper equivalence.** For the uniform rational question it suffices
to settle two problems at **time one on integer launches**. The
second asks for one bit, even with the promise that all final distances
are at least one. Neither problem supplies an orbit, a stability bound
or a return schedule. The first concerns the number of bits required
just to write the answer. The second can already carry the known
conditional hardness when all the distances stay above one.

## 1. The two questions

Use `G=1`, positive rational masses, distinct rational positions in
three dimensions, arbitrary rational velocities and signed rational
date `T`, total explicit binary length `L`. Include denominators.
Promise ordinary motion throughout the closed segment joining zero
and `T`. Return 18 explicit rationals within joint Euclidean error
`2⁻ᵖ`, charging `p` in unary. Let

```
r = min_{i<j} |x_i(T)−x_j(T)|₂,       g = max(0,⌈log₂(1/r)⌉).
```

Use the following integer input format for **both** questions:
all masses, positions and velocities are integers in binary, body 0
starts at the origin, and the motion is ordinary through time one.
Write `n` for this input length. Mass ratios may vary.

* **Size.** Is there a single polynomial `G` such that `g ≤ G(n)`
  for every such input at one?
* **Side.** Additionally promise `r≥1` at one and `|x₀₁(1)|≥1`
  (first Cartesian coordinate of body 0). Can one decide its sign
  in deterministic polynomial bit time?

**Theorem.** Uniform polynomial-time full prediction on ordinary
rational inputs is equivalent to **Size and Side together**. For a
direct evaluator, require the sign algorithm to be direct as well:
the reduction uses positions at only the requested date and at most
one nearby date, never a chain of advances. All probes at either date
are independent changes of units and frame of the original launch.
The thresholds can depend on earlier comparison bits.

There are two conventions for verification. With the stated ordinary
promise, comparison programs need be correct only on their promises;
the deterministic computation can be checked by replay. For the
stronger [R20i](R20i.md) convention, require full prediction to halt
exactly on ordinary inputs. In **Side** then require that returning a
bit also certifies ordinary existence: on nonordinary launches it must
never return a bit. On ordinary inputs outside the extra numerical
promises it may behave arbitrarily. The equivalence holds separately
under this convention. A plain promise solver alone gives no
certificate of the domain.

**Output-sensitive variant.** Drop only the `r≥1` promise from Side.
Such a solver gives full prediction in `poly(L+p+g+1)` without Size,
without knowing `g` and without any earlier minimum separation in
the price. This does not say that an output-sensitive state solver
would answer every one-bit question in polynomial input time.

## 2. Exactly what can be too large to write

Put `I=Σ mᵢ |xᵢ|²`, `K=Σ mᵢ |vᵢ|²/2`, `U=Σ_{i<j} mᵢmⱼ/rᵢⱼ`,
`E=K−U`. No centering is needed. Lagrange–Jacobi gives `I″=4E+2U`.
Consequently

```
(I − t I′ + 2t² E)′ = −2t U,
Σ mᵢ |xᵢ(T)−T vᵢ(T)|² ≤ I(0) + 2T² U(T).                 (1)
```

Indeed the differentiated expression at `T` is no greater than at
zero for **either** sign of `T`. Complete the square using `K=E+U`.
This avoids bounding the displacement by elapsed time times the
largest speed on the intervening orbit.

For example take `B=2^(L+1)`. Masses lie in `[1/B,B]`, and all
launch entries and `|T|` are at most `B` in absolute value. At least
one coordinate of each initial difference has magnitude `≥B⁻²` by
cross multiplication. Thus `|E|≤8B⁴`, `I(0)≤9B³`, and at the end

```
 B⁻²/r ≤ U(T) ≤ 3B²/r,          K(T) = U(T)+E.
```

For `V=max |vᵢₖ(T)|`, `V²/(2B) ≤ K(T) ≤ 9BV²/2`. It follows that
`|2 log₂(1+V)−g| = O(L+1)`: bound `V²` by `2B(U+|E|)` in one
direction and `1/r` by `B²(K+|E|)` in the other. Equation (1) gives the upper
bound `g/2+O(L+1)` on `log₂(1+max |xᵢₖ(T)|)`. These estimates are
uniform over launches. The integer parts of an explicit unit-error
answer therefore need at least `g/2−O(L+1)` bits even with arbitrary
positive denominators. Conversely, dyadic rounding at `p+4` places
allows `O(L+p+g+1)` bits for the whole answer. This is an existence
bound on representation size, not an algorithm for rounding the
unknown state.

This proves necessity of Size already at `p=0`. Necessity of Side
follows by requesting `p=2` on its input and reading the coordinate.
In the exact-domain convention this also certifies ordinariness.

## 3. A rational comparison is an integer launch

For any signed nonzero rational date `τ` on the segment, test one
coordinate `xᵢₖ(τ)` against a rational `c` with dyadic tolerance
`δ>0`. Write `π,σ` for permutations taking the first body and axis
to `i,k`. For new time `s` use

```
m′ⱼ = S³ τ² m_{πj},
yⱼₗ(s) = S [x_{πj,σl}(τs) − x_{i,σl}(0)
              + s (x_{i,σl}(0) − c)].
```

The second derivative scales by `Sτ²`; the inverse-square force
scales by precisely that factor. The map has an inverse on solutions
since `S>0, τ≠0`, so ordinariness is equivalent. Body 0 starts at
zero and its first final coordinate is `z=S(xᵢₖ(τ)−c)`. Common boosts
do not affect distances. The initial velocities are
`S(τv_{πj,σl}(0)+x_{i,σl}(0)−c)`.

Take `S` a positive integer multiple of the product of denominators
of all launch entries, `τ` and `c`. This clears even the `τ²` in
the masses. Enlarge by a power of two to ensure `Sδ≥2`. When the
terminal distance promise is used, also require `S r(τ)≥1` as
explained below. A zero date is read directly.

First apply this construction with `τ=T`, `c=0`, `δ=2` and just
the product of denominators, without making a sign call. It has
`n=O(L+1)`, and its final minimum is `S r`. Hence Size on integer
inputs implies `g≤G(n)+⌈log₂ S⌉` for the **original** rational
input. At `T=0` use initial separation. Majorize by a fixed
nondecreasing polynomial `P(L)` with nonnegative integer coefficients.
For Side calls at `T` include `2^P(L)` in `S`. This is an existence
implication between uniform algorithms: the finitely many coefficients
are part of one program, not input-dependent advice. At the second
date we will have a computed lower bound. For the output-sensitive
variant neither enlargement is needed.

**No unpriced off-promise calls.** Run two tests in alternating
steps with common velocity shifts `−1,+1` in the first axis, so
the observed coordinates are `z−1,z+1`. At least one has absolute
value at least one. Take the first returned bit. When `z≥2` both
must say positive; when `z≤−2` both must say negative. Thus a positive
bit implies `xᵢₖ(τ)≥c−δ`, and a negative bit implies
`xᵢₖ(τ)≤c+δ`. Either is safe even if the faster program answered
arbitrarily inside its strip. No timeout constant is required.
In the exact-domain convention both transformed launches fail to
be ordinary if the original date is nonordinary. Begin with a
comparison at `T` before using any answer. If this returns, the whole
closed segment is certified.

## 4. Two dates, no clearance input

For a coordinate `X`, try `M=1,2,4,…`, testing at `−M,M` with
`δ=1`. A positive lower and negative upper answer give the bracket
`[−M−1,M+1]`. It succeeds for `M>|X|+1`. From a bracket of width
`w`, test the midpoint with `δ=w/8`, keeping the indicated half
plus the tolerance. Each step multiplies the width by `5/8` and
adds at most three denominator bits. Midpoints and radii are dyadic.

At `T`, refine all nine positions together with common error bound
`e` (maximum half-width). Let `d` be the minimum over the three pairs
of the largest absolute **estimated coordinate difference**. Stop
when `d>4e`. Then `b=min(1,d/2)` is a lower bound for one absolute
coordinate difference per pair; choose its observed maximizing axis
and sign. The signed true difference is at least `d−2e>b` before
capping. This succeeds as soon as `6e<r/√3`, since the true minimum
in maximum norm is at least `r/√3`. At success `b` is at least
`min(1,r/(3√3))`, because the true minimum in maximum norm is
at most `d+2e<3d/2`. Neither a square root nor the true `r` is
needed to run the test.

Take `η=2^(−p−4)`. While all selected signed differences exceed
`b/2`, each coordinate speed and acceleration is bounded respectively by

```
V₀ = 1 + 2B(8B⁴ + 6B²/b),          A₀ = 8B/b² .
```

Indeed `U≤6B²/b` there; use energy and the two force terms of
size at most `4B/b²`. Choose the first `q≥0` for which

```
Δ=2⁻ᑫ ≤ min(1, |T|/2, b/(8V₀), η/(2A₀)).
```

Set `h=−sign(T)Δ`. The three selected signed projections along
`T+s h`, `0≤s≤1`, start at least `b`. Before a first exit their
derivatives in `s` are at least `−2ΔV₀≥−b/4`. The mean value
theorem excludes that exit, including at `s=1`. In particular the
second date has minimum gap at least `b/2`; for Side use `S≥2/b`
there. This reasoning neither continues past an ordinary endpoint
nor assumes a uniform margin on the past.

Refine the position brackets at `T` and obtain new ones at `T+h`
to coordinate error `ε=ηΔ/4`. The signed difference quotient has
coordinate error at most

```
                 2ε/Δ + Δ A₀ ≤ η.
```

The first term is rounding of the two positions, the second follows
by two applications of the mean value theorem. Return the final
positions at `T` and these velocities. The joint error is at most
`√18 η < 2⁻ᵖ`.

## 5. Cost and the two unresolved implications

Write `N=L+p+g+1`. By (1) the initial bracket searches take `O(N)`
tests, including all failures. This holds at the second date too:
the certified interval changes a coordinate by at most `ΔV₀`.
The first clearance test succeeds after `O(N)` refinements per
coordinate; keep refining the same brackets. Since `|T|≥1/B` when
nonzero and `log₂(1/b)=O(g+1)`, `q=O(N)` and so is the total number
of midpoint steps. There are **`O(N)` sign calls**, each of length
`O(N)` in the output-sensitive version or `O(N+P(L))` with Side.
These estimates include the second date denominator, scales, boosts
and cubic mass multiplier. All rational thresholds, stopping tests
and answers use `O(N+P(L))`-bit operands (omit `P` in the variant).
Use exact shifts, comparisons, schoolbook products, division and gcd;
even charging a cubic cost per operation is polynomial. Store just
the brackets, rational parameters and current pair of simulations.
Checking by replay doubles the computation up to polynomial machine
overhead; a recorded transcript costs at most polynomial space and
time in the same budget. This includes discovery, all failed tests,
both sides of the race, return and verification. With Size, `N` is
polynomial in `L+p+1`.

In particular if `F(n)` bounds the running time on promised sign
inputs of length at most `n`, a fixed multitape composition costs at
most `O(N)·(F(CD)+O(D³))` for a constant `C` and `D=N+P(L)` (or
`D=N` without the distance promise). The two programs run on
separate tapes, one transition apiece; erase or abandon their visited
cells within the same time order. One can use binary long division
and Euclid with `O(D)` divisions on `O(D)`-bit operands per rational
operation. This bound prices the sign calls rather than treating
them as free.

For an exact-domain solver the domain issue itself is explicit:
polynomial prediction with that guarantee implies a polynomial
ordinary-domain decision by running for its uniform time bound.
Conversely a polynomial domain decision and promise predictor give
the guarantee by first deciding and looping on rejection. The same
decision suffices just on integer launches at one, by §3. No
decidability assertion is needed for the promise equivalence.

**Hardness comparison.** Taking [Doron-Arad–Mossel v1, Lemma F.2
(481)–(482), (490)–(491)](https://arxiv.org/pdf/2612.22767v1) as
external inputs, Side in polynomial time would imply `P=PSPACE`
**without assuming Size**. Their explicit rational launches at fixed
date `10⁹` have bounded speeds throughout. With `B` as above this
gives `K≤9B/2`, hence `U≤13B⁴` and every gap at least `1/(13B⁶)`
throughout. Include `16B⁶` in every comparison scale. Thus **all**
distances on each integer probe stay above one for the entire arc.
The positions have `O(L+1)` integer bits by the speed bound. For
their polynomial-bit positive threshold `r_*`, the two answers for
the measured distance are `<r_*/2` and `>2r_*` for sufficiently
large padded lengths. Recover the two positions by §3 and midpoint
refinement to coordinate error at most `r_*/32` and compare their
squared distance with `r_*²`. The distance error is at most
`2√3 r_*/32`. This is an adaptive polynomial-time use of a promise
solver, with arbitrary answers tolerated inside the sign strip;
it is not a claim of a single many-one query. The extra paper
construction of [R15-A](R15-A.md) would give a single sign probe
using its own speed and sign margins. [R31-A](R31-A.md) concerns
computable-real launches and does not give this rational obstruction.

**Boundary.** The [independent Lean contract](../scripts/contracts/EndpointSign.lean)
checks (1) against the Cartesian equations, the transformed Newtonian
solution and its readout, the two comparison margins, the first-exit
argument given conditional rates, and the noisy inward secant given
the derivative bounds. The integer encoding, energy estimates,
adaptive algorithm, costs and hardness transfer are paper arguments.
[R20j](R20j.md) rules out a uniform clock for the particular R20i
schedule. Here the comparison algorithm may exploit the exact integer
input and need not certify a ball of real starts. [R32-B](R32-B.md)
can reject, and [R30-I](R30-I.md)
requires growth and width hypotheses. An endpoint gap bound does
not supply those hypotheses. To resolve the positive uniform question
one still needs both the integer size bound and a fast sign algorithm;
to refute it, one superpolynomial size sequence or a general sign
lower bound suffices. No separation of complexity classes follows here.
