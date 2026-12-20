# R7-burrau · Which point on a very elongated binary?

Version 1 · TB-144 · [Comparison](../PRIOR_WORK.md#tb-144--burrau-from-a-finite-escape-state)
· [Reproduce](#4-checks-and-price) · [Results](#5-two-prescribed-dates)

**Question.** For spatial escape with a separated elliptic pair, can
one use a single outgoing state to predict the separation at a supplied
physical date, retaining the first tidal frequency shift without a fixed
eccentricity cutoff? How much time does that buy at Burrau's escape?
This tests the phase needed for the long flights in [R18](R18.md).
Unlike [R7](R7.md), there is no compressed turn history after handoff.

**Worked example with external arithmetic.** Starting from rest in
Burrau's triangle, the calculation
encloses the distance of masses 4 and 5 at time 1,000 in
`[0.736547,0.749320]`. The same test misses its width target at 10,000.
The time-72 frequency allowance exceeds the computed shift (§5).
The physical estimates are outside Lean. Independently, Lean
checks a uniform conversion from mean error to radius error for every
Kepler eccentricity up to and including one.

## 1. An instantaneous energy correction

Paper argument. Use `G=1`, `x=C−B`, `u=x'`, `Y=A−(mB B+mC C)/μ`,
`μ=mB+mC`, `m=mA`, `α=mC/μ`, `β=mB/μ`, `r=|x|`, `R=|Y|`.
Time `s` starts at handoff. On an ordinary interval let

```
f(Y)=1/R,   D=m[(f(Y+αx)−f(Y))/α + (f(Y−βx)−f(Y))/β],
H=|u|²/2−μ/r,   W=∂x D,    u'=−μx/r³+W,
L=(m/2) Hess f(Y),     N=D−L:xx.
```

Juxtaposed vectors denote outer products, `S(A,B)=AB+BA`; colon is
contraction. Since `H'=u·W`, `(H−D)'=−L':xx−Y'·∂Y N`.
For `H<0` put `k=√(−2H)`, `a=μ/k²`, `ν=k³/μ`. Use the
[pinned frame](../foundation/three-body-lean/ThreeBody/SpatialKeplerFrame.lean):

```
A=x/r−(x·u)u/μ,  B=kr u/μ,   p=k(x·u)/μ,   q=1−r/a,
E=qA−pB,    x=a(A−E),    P=AA+BB.
```

Here `A,B` now denote frame vectors, not bodies. `(A,p),(B,q)` are
orthonormal, `|E|²=p²+q²=1−k²|x×u|²/μ²`. Write derivatives as
`ω ∂ + δ`, where `ω=k/r`, and `∂` rotates `(A,B,p,q)` to
`(B,−A,q,−p)` with `k` fixed. Then `∂E=∂P=0`, `ω(1−q)=ν`.
Define

```
M=a²(P/2+2EE),
F=(a²/ν)[−S(A,B)/4 + (4/3)S(B,E) + p EE
          + (p/2)S(A,E) + (p/6)AA + (p/2)BB].
```

Differentiate the bracket: the result is exactly
`(1−q)[(A−E)(A−E)−P/2−2EE]`, using `qA−pB=E`.
Thus `F'=xx−M+δF`. The factor `1−q` converts anomaly to **physical**
time. With `L'` evaluated from `Y,Y'`, the computable energy is

```
J=H−D+L:M+L':F,
J'=−Y'·∂Y N + L:M' + L'':F + L':δF.                 (1)
```

No average of an unknown trajectory appears. For bounded `a,1/a`,
bounded outer speed and linear recession `R≥R₀+vs`, `v>0` fixed,
`δA,δB,δp,δq,δk=O(R⁻³)` even as the inner angular momentum
shrinks: `(r|u|)²=2μr−k²r²≤μ²/k²` absorbs the velocity.
Here `Y''=O(R⁻²)` by Newton and `∂Y N=O(R⁻⁵)` by Taylor.
Thus `J'=O(R⁻⁵)`
and `|H(s)−J(0)|=O(R₀⁻⁴+R(s)⁻³)` for sufficiently large `R₀`.
This improves the secular part of the cubic bound by one power.
The assumptions here concern the ordinary arc; next we discharge
them for one launch. No uniform duration follows for arbitrary launches.

## 2. Bounds from the time-72 box

Use the [integer prefix](../foundation/three-body-lean/checks/burrau/README.md)
for the exact rest triangle, `m=3,μ=9,α=5/9,β=4/9`. Require at 72
`R>33, R'>2.32, |Y'|<2.34, .32<|x×u|<.34, 16.1<k²<16.5`.
Write `h=32+2s`. While `R≥33+2s, 16≤k²≤16.6`, we have
`r≤2a≤9/8`, both outer distances and the segments from `Y` exceed
`h`, `|Y''|≤12/h²`, `|W|≤6r/h³`. Then

```
|Y'(s)−Y'(0)|≤12/64,     |H'|≤13.5/h³,
|(x×u)'|≤8/h³,           ∫₀^∞ h^(−j) ds = 32^(1−j)/(2(j−1)).
```

Project on the original outer direction. These bounds strictly
improve the bootstrap, give `|Y'|≤2.53`, and keep `.31<|x×u|<.35`.
Since `|x×u|²≤18r`, continuation holds on the whole ray.

Use nuclear norms on the moment tensors, operator norms on `L` and
its derivatives. For `f`, `‖Dⁿf‖≤n!/R^(n+1)` through order five:
on the diagonal expand `1/|Y+tz|` for unit `z` (Legendre polynomials
bounded by one, from the integral average of
`(cos θ+i sin θ cos φ)^n` over `0≤φ≤π`). For a symmetric multilinear
form take a maximizing tuple for the absolute value with maximal norm
of the sum. Two unequal nonopposite vectors could be replaced by
two copies of their normalized sum with a common sign: expanding the
pair into normalized sum and difference gives a convex combination
of two signed values, so both attain the maximum in modulus. Choose
the sign to increase the norm of the sum. An opposite pair is even
easier by flipping one sign. Thus a diagonal maximizer exists.

Taylor expand `∂Y D` through the cubic in `x`, retaining the mass
difference. Then

```
|Y'·∂Y N| ≤ 2.53 m [4|α²−β²| r³/h⁵+5(α³+β³) r⁴/h⁶]
           ≤ 5/h⁵ + 16/h⁶,
‖L‖≤3/h³,    ‖L'‖≤23/h⁴,    ‖L''‖≤240/h⁵.
```

For the last estimate use `m(12·2.53²+3·12/h)`. From the
[frame rates](../foundation/three-body-lean/ThreeBody/SpatialKeplerRates.lean)
or direct differentiation, in units of `h⁻³`:

```
|k'/k| ≤ 13.5/16 < 1,           |a'/a| ≤ 2,     |ν'/ν| ≤ 3,
|δA| ≤ 2(r|u|) |W|/μ ≤ 4,      |δB|, |δp| ≤ |k'/k|+kr|W|/μ ≤ 5,
|δq| ≤ 2(r/a)|k'/k| ≤ 4,       |E'| ≤ 2r|u| |W|/μ ≤ 4.
```

The last follows from `E=u×(x×u)/μ−x/r`. In particular `‖M‖≤1`,
`‖M'‖≤12/h³` by `a²(4·3+4+5+16)≤12`.
For the primitive use `|B+pE|²=(1−|E|²)(1−p²)≤.17²`.
Combine `(4/3)S(B,E)+p EE=(4/3)S(B+pE,E)−(5/3)p EE`.
The bracket then costs at most `1/2+8·.17/3+5/3+1/2+1/6+1/2<4`
using `|p||A|≤1/2`. Thus `‖F‖≤.18` since `a²/ν≤(9/16)²·9/64`.
For `δF`, differentiate the original bracket termwise: in the same
units costs are at most `4.5,24,13,13,13/6,15/2` respectively,
plus `7·4` for scaling, giving `‖δF‖≤6/h³`.

Consequently with `I(j)=32^(1−j)/(2(j−1))` and
`b=49 I(5)+52 I(6)+138 I(7)`, (1) gives

```
|J(s)−J(0)| ≤ b,   |H(s)−J(0)| ≤ b + 8/h³.            (2)
```

Indeed `|D|≤3r²/h³` by Taylor, and `3r²+3+23·.18/h<8`.
The coefficients use outward rounding, not trajectory samples.

## 3. One physical date

Set `ν₀*=(−2J(0))^(3/2)/9`, `θ=∫₀ˢω dt` (proof only).
The input box must also give `16<−2J(0)<16.6`. Thus
`|dν/dH|=3k/9<1.37` throughout the comparison. Put
`P₀(z)=p₀ cos z+q₀ sin z`, `Q₀=P₀'`. Rotate `(p,q)` back through
`θ`; the speed is at most `√(5²+4²)/h³`, so both forward errors
are at most `7 I(3)`. Since `p'=ω−ν+δp`,

```
|θ−P₀(θ)−(ν₀* · s−p₀)| ≤ 12 I(3)+1.37(b s + 8 I(3)).    (3)
```

The inverse is monotone since
`|Q₀|≤|E₀|<1`. Bracket both ends of (3) directly. Over that angle
interval bound `Q₀` and add `±7 I(3)`. Use (2) for `a=−9/(2H)`,
then `r=a(1−q)`. No global `1/(1−e)` multiplier. If the bracket
crosses periapsis the output can still be wide. The claim for testing
is full width below 0.25 at both `T=1000,10000`, `s=T−72`, stopping
after those two evaluations regardless of outcome.

**Why the distance survives high eccentricity.** Even without a local
bracket, put `D₀=1−Q₀`, `m₀(z)=z−P₀(z)`. Since
`P₀²≤1−Q₀²≤2D₀`, one has
`|(D₀^(3/2))'|≤(3/√2)D₀=(3/√2)m₀'`. Integrate between any
two angles and use `|b−a|^(3/2)≤|b^(3/2)−a^(3/2)|` for `a,b≥0`:

```
|Q₀(z)−Q₀(w)|³ ≤ (9/2) |m₀(z)−m₀(w)|².
```

The constant is sharp uniformly up to the radial limit: take
`p₀=0,q₀→1,w=0`, then `z→0` and use `1−cos z∼z²/2`,
`z−sin z∼z³/6`. This is a radius estimate, not a bound on the
velocity or on derivatives of the phase inverse. In the general
regime of §1 the radius error from the scalar inverse is therefore
`O((R₀⁻²+s R₀⁻⁴)^(2/3))` for small total error, plus `O(R₀⁻²)`
for frame and scale. Indeed integrating the decaying terms costs
`O(R₀⁻²)` and differentiating `ν` on the compact energy range
costs a constant. This gives vanishing error through `s=O(R₀³)`
without a uniformly positive angular momentum.

## 4. Checks and price

Run `python3 -I -S -B research/r7_burrau.py` with the pinned submodule.
The [script](r7_burrau.py) wraps the final test of the unmodified
integer calculation. Its pair of error radii applies to each component
of `B−A,C−A` and their velocities **before** forming Jacobi variables.
The 3,895 Cartesian steps are part of the cost. Reuse the resulting
box for both dates. This is a paper proof with external arithmetic;
the coarser [kernel terminal box](../foundation/three-body-lean/ThreeBody/SpaceNewtonBurrauTest.lean)
is not the numerical input.

After 72 use rational intervals, square roots rounded out to 30 decimal
places and Machin's identity with alternating bounds. Subtract one
integer multiple of `2π` from both ends of the target band. For each
side use 40 bisections on `[−8,8]`, degree-40 sine and cosine with
Taylor remainder `|z|^41/41!`. Only the final outward signs are
required; an inconclusive intermediate comparison cannot certify a
false sign. Bound `Q₀` by its midpoint value plus half the angle width
since `|P₀|≤1`. The reduction integer need not count the actual orbits.
This charges two scalar inversions per date and no post-72 orbit steps.
The fixed arithmetic and fixed budget do not give arbitrary precision
or a uniform prediction theorem in date length.

The [Lean file](../ThreeBody/BinaryMoment.lean) checks the fast
derivative projected on an arbitrary direction (polarize for tensors),
the integrated cancellation from the work law and residual bound,
the scalar mean bound from the rates and final frame error, and the
uniform cubic inequality (`holder`) directly from `p²+q²≤1`.
See the [independent statements](../scripts/contracts/TidalClock.lean).
The Newtonian estimates, constants and numerical replay are outside
these implications.

## 5. Two prescribed dates

The run used the pin `dcfa48c` (Python 3.15.3). Position and speed
error numerators were `979784634271135904541531702` and
`5672541800828536163881057503` over `2^160`, as in the pin. The
osculating eccentricity at 72 lies in `[0.988702029,0.988702030]`.
The instantaneous and corrected rates are in
`[7.3051424221,7.3051424222]` and `[7.3051452132,7.3051452133]`.

| Physical date | Whole turns removed in angle reduction | Mean error bound (3) | Raw outward distance interval | Width < 0.25 |
| ---: | ---: | ---: | ---: | :---: |
| 1,000 | 1,079 | 0.01324245 | [0.736547, 0.749320] | yes |
| 10,000 | 11,543 | 0.08730799 | [−0.392551, 0.427671] | no |

The negative endpoint is an artifact of the midpoint Lipschitz bound.
By §2, `r>.31²/18>0.00533`, so at 10,000 we still have
`0.00533<r≤0.427671`. Both upper endpoints lie below the time-72
separation. No steps after handoff were used to find or check the
intervals. The second failure concerns this particular enclosure,
not the intrinsic loss of the distance observable. In particular an
angle interval around a radial minimum can be broad even though the
radius varies only to second order there.

**What limits the forecast?** The time-independent allowance in (3)
is below 0.00561. The coefficient of `s` is `1.37 b`, with
`b=64499/10737418240`, about `8.23·10⁻⁶` in **rate** after multiplying
by 1.37. It exceeds the difference between the two computed rates:
these estimates alone do not even prove that the limiting mean motion
differs from its value at 72. At `T=10¹²` this budget allows over
eight million radians. Increasing arithmetic precision cannot fix it.

**Open.** Can a launch-only sequence of higher corrections to (1)
bound both the limiting frequency to `O(ε/T)` and the constant phase
to `O(ε)` with a proved remainder and a price polynomial in
`log T+log(1/ε)` at this fixed launch? For uniform absolute radius
error `δ`, §3 suggests `ε=O(δ^(3/2))`; scale, shape and finite-time
tail errors also have to be paid. An expansion merely asymptotic in
`1/R₀` cannot be assumed to converge at the fixed handoff. Another
route is to compress a longer prefix and hand off later; charging
an ordinary step for every turn out to `R₀≈T^(1/4)` would already
cost a power of time. No such shortcut or return through a subsequent
close encounter has been demonstrated here.
