# R7-lock · Solving for the two clocks at a fixed launch

Version 1 · TB-136 · [Comparison](../PRIOR_WORK.md#tb-136--fixed-launch-two-unknown-frequencies) ·
[Lean](../ThreeBody/LockedClock.lean) · [Evaluator](../cmd/tidalclock/lock.go)

**Question.** [R7-spatial](R7-spatial.md) has a small but nonzero
frequency defect. Can we determine the frequencies to *every* order
instead of increasing the initial separation with the date?

**Yes for a tagged, relative-periodic family (paper theorem).** Choose
one integer `k ≥ 2^19` once and for all. For every signed rational
physical date `T` and integer `p ≥ 0`, the rule below returns 18 dyadics
within joint Euclidean distance `2^(−p)` of the same ordinary Newtonian
motion. Construction and replay take polynomial bit work in
`N=1+bits(k)+bits(T)+p`. There is no orbit integration, even to find a
first return. The force equation determines the two rates together with
the shape. The first harmonic, where the linear inverse fails, is
absent by symmetry.

This is a [restricted input class](../COST.md#contract-tb-10).
The tag fixes **positions and a rule for velocities**, not arbitrary
Cartesian data. The velocities are computable real numbers and are not
claimed rational. This is not a recognition algorithm for ordinary
rational launches. Moulton already constructed convergent series for
finite masses with prescribed mean motions. Here the actual conjunction
lengths are prescribed; neither motion, period nor rotation number is
given. We need a quantitative inverse, a launch name and a price for
refining the clocks as the date grows.

## 1. The tag and the endpoint

Work in the plane identified with the complex numbers, zero third
coordinate, `G=1`, masses `(1/2,1/2,1)`, center and boost zero. Set

```
q=1/k,     R=2k²,      ν=q³/2,     a=1+A,      b=ν(1+B),     ω=a−b.
```

Sections 2–4 specify rational coefficient recurrences for `A,B` and
two Laurent series `U=1+u`, `V=1+v` in `z` with coefficients depending
on `q`. They converge with explicit tails. Subscripts on Laurent
series denote harmonics and `D` multiplies harmonic `n` by `n`.
The tag maps to the following Jacobi launch (`x` inner difference,
`Y` third body minus inner midpoint):

```
x(0)=1,    x'(0)=i [a+ω Du(1)],
Y(0)=R,    Y'(0)=i R [b+ω Dv(1)].                            (1)
```

In particular this is a finite prescription for a Cauchy name of the
initial state, with no query date in its definition. All real
components in brackets can be read by rational arithmetic alone.
At time `T`, put `z=exp(iωT)`. Return

```
x=exp(iaT) U(z),        x'=i exp(iaT) (a+ωD)U(z),
Y=R exp(ibT) V(z),      Y'=i R exp(ibT) (b+ωD)V(z).          (2)
```

The positions are `(x−Y)/2, (−x−Y)/2, Y/2`; use the same linear
combinations for velocities. The triangle changes from collinear to
noncollinear in each relative cycle. Its body-frame shape repeats
after `2π/ω`, with a common rotation. No assertion of an inertial
period or of irrational frequency ratio is needed.

## 2. Exact force rows

Write `g(w)=w/|w|³`. The equations after subtraction and taking the
inner midpoint are

```
x''=−g(x)+g(Y−x/2)−g(Y+x/2),
Y''=−g(Y−x/2)−g(Y+x/2).
```

For `H` near 1 in the absolutely summable Laurent algebra define

```
H*(z)=H(1/z),      F(H)=H^(−1/2) (H*)^(−3/2),
h=q² z U/4,        G±=F(V±h),        S=(G+ + G−)/2.
```

Use binomial series about 1. Reversal is **linear**, including for
complex parameter values. For real Laurent coefficients on the unit
circle it implements conjugation, so `F(H)=g(H)` there. Impose only
even harmonics in `u,v`, and set `u₀=−Σ_{n≠0}u_n` and likewise for
`v`. Then `U(1)=V(1)=1`; `G−(z)=G+(−z)` so the equations preserve
the even harmonics. Substituting (2), with `R⁻²=q⁴/4` and `2/R³=ν²`,
gives

```
(a+nω)² U_n = F(U)_n + (q⁴/4) (G+ − G−)_{n+1},
(b+nω)² V_n = ν² S_n                          (n≠0),
(1+B)² V₀   = S₀.                                            (3)
```

The outer mean has been divided by `ν²` **before** going to `q=0`.
Without this step the frequency is not determined at the base point.

Let `E` denote left minus right and `X=(A,B,u_{≠0},v_{≠0})`. At
`(q,X)=0`, `E=0` and the derivative in `q` vanishes. Since
`F(1+w)=1−w/2−3w*/2+O(w²)`, the derivative `L` in `X` consists of

* for the inner pair `n,−n`, `n=2,4,…`, the matrix

  ```
  [ (1+n)²+1/2     3/2      ]
  [    3/2      (1−n)²+1/2  ];
  ```
* outer nonzero rows `n² v_n`;
* means `2A+3u₀`, `2B+3v₀`.

Thus one solves the two shapes first at each degree, then the two
means. This last operation removes the unbounded linear-in-time
response of a wrong mean motion. The determinant is `n²(n²−1)`.
The missing `n=1` is important: dropping a nonzero resonant force
and applying the following estimates would be invalid.

## 3. Uniform inverse and a numerical disk

Use the complex Banach space with norm

```
‖X‖ = max(|A|, |B|, Σ_{n≠0} n²|u_n|, Σ_{n≠0} n²|v_n|).
```

The row norm is the maximum of the two unweighted absolute sums,
including the means. Each shape correction has ordinary absolute sum
at most `‖X‖/2`, including its reconstructed constant. For the inner
block the inverse column sums multiplied by `n²` are at most
`((1+n)²+2)/(n²−1) ≤ 4`. [LockedClock.pair](../ThreeBody/LockedClock.lean)
checks the complex solve and norm gain. The outer inverse gains the
same two derivatives with constant 1. For row norm at most 1, the
reconstructed means have sizes at most `1,1/4` respectively, so
`|A|,|B|≤2`. Thus `‖L⁻¹‖≤4`.

Consider `P(q,X)=L⁻¹(LX−E(q,X))`. It vanishes to second order at
zero. Here is a bound in the joint max ball of radius `1/8`.

1. `‖U−1‖₁,‖V−1‖₁≤1/16` and `‖h‖₁≤17/4096`. For all three
   force arguments the perturbation has norm below `7/100`.
   Absolute binomial sums bound each force by `(1−7/100)⁻²<1.16`.
   The inner right side has norm below `1.17`; the outer one at
   most `1.16` since the nonzero rows are scaled down.
2. `|a|, |1+B|≤9/8`, `|b|≤9/8192`, `|ω|<1.13`. Both nonzero
   multipliers before squaring are bounded by `1.7|n|`. Thus
   each left side has norm at most `(9/8)²(1+1/32)+1.7²/8<1.7`.
3. The inner nonzero linear columns sum to at most `2.75 n²`,
   with a smaller bound outside. Each mean is at most `2/8+3/32`.
   Hence `‖LX‖<0.7` and `‖P‖≤4(1.17+1.7+0.7)<16`.

These are bounded linear maps, products and normally convergent
binomial series, so `P` is holomorphic on this ball. Let `ρ=2⁻¹⁸`.
Schwarz along complex lines gives `‖P‖≤16(32ρ)²=ρ/16` on radius
`4ρ`. For fixed `|q|≤ρ`, center a ball of radius `3ρ` at any iterate
of norm at most `ρ`. The image differs from its center image by at
most `ρ/8`. Ordinary Schwarz therefore gives Lipschitz constant at
most `1/24` between any two points of the radius-`ρ` ball.
[LockedClock.disk](../ThreeBody/LockedClock.lean) derives existence
and uniqueness there from the large-ball hypotheses, relaxing the
last constant to `1/2`.

Iteration starting at zero is uniformly convergent, giving a holomorphic
fixed point in `|q|<ρ` with norm at most `ρ`. Real `q` gives real
coefficients by conjugation. The weighted norm permits two termwise
time derivatives, and the force arguments are uniformly separated
from zero. Consequently (2) solves the exact Newtonian equations
ordinarily for **all real times** with launch (1). Local uniqueness
identifies it with the physical motion. This is not the flow of a
truncated averaged Hamiltonian. At angle `π/2` the two real Laurent
values `U(i),V(i)` are positive, so the Jacobi directions really are
perpendicular there.

## 4. Obtaining the coefficients from the tag

Start at `a=1`, `1+B=1`, `U=V=1`. At degree `j≥1` set the unknown
degree-`j` terms to zero, evaluate the coefficient of **right minus
left** in (3), and apply `L⁻¹`. This determines precisely the missing
terms because the derivative at the base point is `L`. No previously
solved coefficient changes. In each row it suffices to keep `|n|≤j`:
products add indices and degrees, star reflects, `h` costs two degrees
for a unit shift, and the other unit shift costs four. The inverse
only mixes opposite modes and restores the mean.

For `J=H^α`, `H(0)=1` in the `q` variable, `HJ'=αH'J` gives

```
J₀=1,   J_j=Σ_{i=1}^j (((α+1)i−j)/j) H_i J_{j−i}.
```

Products here are Laurent convolution. This rational recurrence,
not an unknown phase function or a trajectory, specifies every
coefficient used in (1). In [the program](../cmd/tidalclock/lock.go)
`rate` multiplies by the mode rate twice, using `1+B` on the outer
mean. `solveModes` performs the inverse. `lockedSeries` uses just
`G+` and its even and odd parts.

## 5. Absolute endpoint bounds and cost

Write `l=⌊log₂ k⌋`, `g=l−18≥1`, `H=bits(|numerator(T)|)` (zero
has length zero), `J=bits(R)`, and set

```
w=p+J+H+32,    m=ceil(w/g),    ε=2^(−w).
```

By Cauchy, the coefficient norms at degree `j` are at most `ρ^(1−j)`.
The norm lost after degree `m` is at most
`2ρ (q/ρ)^(m+1) ≤ ε`. This covers **both rates**, both shapes and
their first two angular derivatives. In particular a fixed degree
chosen from the requested precision alone would be wrong.

Evaluate the two truncated rates exactly at `q`. For each angle
`φ` given by a truncated rate times `T`, form a root by the
[squaring rule](R7-tide.md#5-arithmetic-and-cost) with
`M=8 ceil(w/2)+16` squarings and internal grid `δ=2^(−2M)`.
For clarity, `|φ|≤2^(H+1)`. Starting with the floored `1+iφ/2^M`
gives initial complex error at most `(φ²/2+1)δ`. The next error is
at most `2e+e²+2δ`. With `c=(φ²/2+3)δ`, induction gives
`e_j≤2·2^j c`: sum the normalized quadratic terms through step `j`
using `2·2^M c≤1`. Thus the final error is below `ε/2`. Flooring
the two components to `w+4` fractional bits keeps it below `ε`.

Form the difference root by multiplying the first root by the
conjugate second. Use ordinary powers and conjugation for negative
modes. All products after the root floors are exact. Against roots
of the **truncated** rates the factor for harmonic `n` uses at most
`1+2|n|` factors, and differs by at most `2(1+2|n|)ε` by telescoping,
since `|n|≤m≤w` and `(1+ε)^(2w+1)<2`. Against the true factors add
`(1+2|n|)|T|ε` by the unit-circle chord bound. Each rate multiplier
differs by at most `(1+2|n|)ε` and has size below `2(1+|n|)`.

For each shape the truncated sum of `(1+|n|)²` times absolute
coefficients is below 2 by the weighted norm and `|n|≥2` off the mean.
The corresponding tail is below `3ε`. First discard the shape tail
at the true rates, then change the rate multipliers and phases of
the retained terms. The preceding bounds give error less than
`64(1+|T|)ε` per normalized position or velocity. After multiplying
the outer pair by `R`, joining and flooring each coordinate to `p+8`
fractional bits, the joint error is bounded by

```
√18 [64 R (1+|T|) ε + 2^(−p−8)] < 2^(−p).
```

**Bit accounting.** The straightforward recurrence recomputes powers
through degree `j` in `O(j⁴)` rational operations, hence `O(N⁵)`
overall, storing `O(N²)` coefficients. To see a polynomial bound on
reduced fractions, expand a coefficient as a sum of trees. Every
nonconstant input to a product has positive degree and their total
degree is at most the parent degree. A unary step either spends
degree or belongs to a bounded chain at that degree: binomial powers,
force multiplication, rate multiplication, the inverse and mean
recovery. The zero-current-term convention prevents a loop. Thus a
tree has `O(m+1)` nodes, each multiplying by a rational of polynomial
height in `m+1`, from a list indexed by degrees and harmonics. A
common multiple of the denominators can be taken as a fixed power
of `((2m+4)!)` per node: the inverse uses only `n²(n−1)(n+1)`,
and the binomial rule uses `2j`. Even summing `(m+2)^O(m+1)` trees
therefore takes `O(N² log(N+2))` bits per reduced value. The same
argument applies to partial sums.

Evaluation introduces powers of `k` of degree `O(m)`, the date,
and dyadic factors with `O(w(m+1))` bits. A common denominator still
has `O(N² log(N+2))` bits. With schoolbook arithmetic and cubic
allowance for fraction reduction, conservative bounds are `O(N¹⁴)`
bit time and `O(N⁵)` working bits including output. Direct indexed
arrays suffice. Cold replay repeats the computation once and checks
the canonical record byte for byte. No setup, trial failures, or
retained table is required. These are paper upper bounds, not
machine verification of Go, storage management or the CLI's finite
integer limits.

## 6. One fixed interaction visible beyond tolerance

Fix `k=2^128` permanently, so `R=2^257`. At degree four the outer
mean of `S` gets `3/64` from the product of the two linear binomial
terms. Thus `B₄=3/128`. At degree six the inner forcing is
`−(1+3z⁻²)/16`. The pair and mean solve give

```
[q⁶]u = (16+3z²−19z⁻²)/128,      [q⁶]A = −7/32,
[q⁶](a+ω Du(1)) = 1/8.
```

All lower inner corrections vanish. The inner radius at `z=i`
differs from 1 by `q⁶/4` to leading order; the outer shape modes
start only at degree ten. Thus the inner orbit itself is not circular.
For the inner speed the analytic correction has modulus at most `3ρ`
on the disk by the norm bound on `Du`. The tails after degree six
for this speed, `u` and `A` are each at most
`6ρ(q/ρ)^7 < 2⁻¹⁶ q⁶`. This also makes the radius change strict.

Remove the third body but keep the **actual** inner launch (1). Its
isolated speed `W` is slightly above 1, so it starts at periapsis
with eccentricity `W²−1<q⁶` and mean motion `(2−W²)^(3/2)`.
Taylor's theorem on `1≤W≤1.01` (second derivative bounded by 10)
puts this rate within `2⁻¹³ q⁶` of `1−3q⁶/8`. At `T=R³=8q⁻⁶`
the two mean angles differ by `5/4` within `1/500`. The isolated
position differs from the unit mean-angle point by less than `6q⁶`:
the eccentric anomaly changes by at most the eccentricity, the
semimajor axis is `1/(1−e)` and the ellipse axes give the remaining
error. The true inner position differs from `exp(iaT)` by less than
`q⁶`. The chord bound `2 sin(0.624)>1.16` (use `sin x≥x−x³/6`)
therefore separates the inner positions by **more than 1.16**.

The [tests](../cmd/tidalclock/lock_test.go) resolve the launch speeds
at `p=800` and compare signed dates `2^771` and `2^2048` at `p=68`
against independent binomial coefficients and decimal argument
reduction, including an absolute outer component. The latter query
uses degree 22 and 19,296 complex squarings. These checks exercise
the readout. The Newtonian substitution, Banach-space bounds on the
specific map, analytic dependence, bit cost and readout estimates
are paper arguments. Lean checks the paired inverse and the disk
theorem from its stated analytic hypotheses.

**What transfers.** Solve the mean rows for the frequencies, rather
than spending an error proportional to the date. A bounded inverse
on the other rows gives a convergent launch construction. On this
branch the even spectrum supplies that inverse. Independently
prescribing the velocities generally excites the first harmonic;
independent eccentricity and inclination can also require additional
angles. Recovering those amplitudes and their clocks from an ordinary
rational launch, without assuming a convergent torus expansion,
remains open.
