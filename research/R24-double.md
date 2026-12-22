# R24-double · Two observations from a specified rational origin

Version 2 · TB-231 · [Comparison](../PRIOR_WORK.md#tb-231--doubling-at-a-specified-rational-origin)
· [Register](../RESEARCH.md) · [Lean proof and guide](https://github.com/stefan-ernst/three-body-lean/tree/288db49901c0bf7389c9f7bc8287e85ff79d4fd3/papers/escape/double)

## 1. The claim

Take gravity one, masses 1, 2, 3 and exactly the following launch:

```
        position             velocity
        (-1,-2,0)          (-10,-20,-15)
        ( 2,-2,0)          ( 20,-20,-15)
        (-1, 2,0)          (-10, 20, 15)
```

Let J consist of the centered collision-free spatial states with
energy 148343/60 and angular momentum (180,90,0), with the three
positive distances and their reciprocals adjoined. Write F for the
ordinary motion through this state at **zero**. Then

```math
 P(t,F(t),F(2t))=0\ \text{near }0
 \quad\Longrightarrow\quad P=0\ \text{on }\mathbb R\times J\times J
```

for every real polynomial P. This implies the Cartesian claim by
ignoring the extra variables. Centered coordinates are equivalent to
two consecutive relative positions and velocities by linear maps.
The converse follows from conservation. There is no generic launch
or choice of good origin in the argument. The checked statement fixes
the launch at zero. It quantifies over ordinary motions defined on
any open interval containing zero, and also supplies an all-future
motion before quantifying over polynomials.

[R24-launch](R24-launch.md) proves the launch test and the result with
moving origin. [Several Dates](https://github.com/flyryan/three-body-lean/tree/8f22ebf4c4/albouy/problem3/dates)
allows exceptional fixed origins. Here the method is to take **one**
logarithmic offset for both slots. At the boundary of that family we
recover fifteen independent primitives over a clock. A two-radical
integration obstruction detects the missing common variation.

## 2. The velocity test really holds

Use cyclic differences 21, 32, 13 (so the third edge is reversed).
By [the launch proof](https://github.com/stefan-ernst/three-body-lean/tree/7fce5343d65c5f7174e2cd41778d77c40e38f241/papers/escape/launch)
the first two velocity differences remain within 3 componentwise of
their initial values. On the three edges use respectively the x, y
and negative y components. All distances are at least $3+27t$ for
$t\ge0$. The Euclidean norm of each relative acceleration is bounded by
$(6+m_{\rm opposite})/(3+27t)^2$, from mutual attraction plus the two
third-body terms. The integral is at most $1/9<1/8$. Thus the limiting
velocities $v_i$ have lengths $d_i$ in

```
[29.875,30.125], [58.18,58.44], [49.875,50.125].
```

The initial lengths were 30, √3400 and 50. The triangle is noncollinear.
Orient its plane so $\Omega=\det(v_1,v_2)>0$ and use J₀ for a positive
quarter turn. Write A for the relative Newton acceleration, $u_i=d_i^{-3}$
and

```math
A_i(v)=\alpha_i v_i+a_i J_0v_i,\qquad
p_i=a_i d_i^2=\Omega\, m_{\rm opposite}(u_j-u_l)
```

in cyclic order i,j,l. The last formula follows by taking determinants
in the force law. Direct endpoint substitution in the three length
intervals gives these outward bounds:

| i | $10^6p_i/\Omega$ | $10^9\lvert a_i\rvert/\Omega$ |
|---|---|---|
| 1 | (−9.2,−8.5) | (9.4,10.3) |
| 2 | (−29.6,−28.5) | (8.3,8.8) |
| 3 | (63,65.1) | (25,26.2) |

In particular $p_3>\max(-p_1,-p_2)$ and the six absolute heights
$|a_i|/r$, $r=1,2$, are all distinct. Only these strict tests and
nonplanarity will be needed. The launch triple product is 360.

## 3. Taking the same offset at two dates

Use [Duff, Escape §§6–10](https://github.com/flyryan/three-body-lean/blob/8f22ebf4c4/papers/escape/Escape.tex)
with physical units, coupling 1, offset 1. The outgoing chart initially
describes the motion **from a late date**, so the time translation must
be accounted for. Choose a late date S and retain the scale $r=4/S$
in `ExitEntry.open_entry`. The scaled position is $rQ(S)$ and the
velocity is unchanged. These tend to $4v,v$ with coupling tending
to zero, as required by the open entry theorem. Uniqueness matches the
scaled solution to the whole later ray; uniqueness of the limiting
velocity identifies its triangle with the one bounded in §2.

At absolute time T the elapsed chart argument is $r(T-S)=rT-4$.
If the entry intercept is $b_0$, set $b=b_0/r-\log(r)A(v)$.
Then $r b+r\log(r)A(v)=b_0$ and
$(r\log(rT)-r\log r)/(rT)=\log(T)/T$. This is the physical
intercept in `DoubleUnits.read`. The normal projection is merely
rescaled since $A(v)$ is planar. For the second slot the chart
variables transform as

```math
(u,w)=(1/t,\log(t)/t)\longmapsto (u/2,(w+u\log 2)/2).
```

After clearing powers of u the polynomial evaluated on both charts
and the clock is analytic at (0,0). A zero germ in time extends along
the ray. A nonzero first homogeneous part would give a nonzero polynomial
in log t as its leading coefficient there. Thus the two-variable germ
is zero. Substitute $u=\lambda/s$, $w=(\lambda\log s-1)/s$. The two
slots now have the same form with s replaced by $rs$, $r=1,2$.
The chart rescaling in Escape §7 gives, for all sufficiently large s
and then sufficiently small positive λ, clock $s/\lambda$ and states
$(X/\lambda,Y)$ from coupling λ and intercept $A(v)+\lambda b$.
In particular the same λ occurs in both slots.

Hereafter use the single-slot argument τ, equal to s or 2s. Write
$x=\tau v+A(v)$ and use Duff's velocity primitive W (Escape (3)).
Then

```math
X=x+\lambda Z+O(\lambda^2),\qquad
Y=v+\lambda W(X)+\lambda^2(C+\lambda K+O(\lambda^2)).
```

The normal component z of b is a nonzero zero-sum triple: otherwise
reflection and uniqueness in the outgoing chart would make the entire
motion planar. Identify normal vectors with scalars using the oriented
unit normal. Let subscripts N denote normal components. With primes
in τ we have

```math
Z'=W(x),\quad C_N=0,\quad C'=-DW(x)W(x),\quad
K_N'=-\big(D(DW\,W)(x)[z]\big)_N.
```

These are the variations in Escape §§7,9. In the mass metric W is a
gradient: it is minus the integral of the gradient force on the forward
line of direction v. The first and second derivatives under the integral
are locally dominated by constants times $(1+t)^{-3},(1+t)^{-4}$.
Consequently, putting $S=\langle W,W\rangle_m/2$, for a planar shift B
and normal test n, both zero-sum triples,

```math
(\langle B,C\rangle_m+\langle n,K_N\rangle_m)'=
 -(\partial_B+\partial_z\partial_n)S(x).
```

## 4. The fifteen primitives

Take the following limits, functions of s:

* Five linear readings of the two Z's, annihilating the common direction
  $(A(v),A(v))$. Choose them to be a basis of the dual of the six
  force-column directions modulo this line. In each slot the three
  columns are independent: pairing by the mass metric gives the three
  functionals $B\mapsto m_jm_l\,v_i\cdot B_i/d_i^3$ with the two
  endpoint masses on edge i. A dependence would make three weighted
  multiples of the different $v_i$ equal. Their column sum is $-A(v)$.
  Extend the five functionals linearly to the whole space.
* In each slot take three readings of C testing a planar complement
  to the time shift v (dimension $4-1$), and two readings of $K_N$
  testing the full normal space (dimension 2). All pairings are in
  the mass metric on centered variations.

Their derivatives are in the field generated over $\mathbb C(s)$ by
the six square roots

```math
R_i(rs)=\sqrt{(rs+\alpha_i)^2+a_i^2}.
```

They admit all separate sign changes: each quadratic has a simple root
not shared by any other, so the square classes are independent. By the
primitive criterion in Escape §8 (or the minimal-leading-monomial proof
there), algebraic dependence would give an exact derivative in this
radical field equal to a nontrivial constant linear combination of our
derivatives. Lean works over the entire differential constant field,
putting the primitive and all six radicals in one finite Galois
extension of the rational clock field after passing to algebraic
closure. Only the known weights and displacement in §6 need to be
real. The factor r from differentiation in s is common
to each slot; in a character belonging to one slot work in τ instead.

Project onto the character changing sign in both radicals i,j of one
slot and in no others. This projection commutes with differentiation.
The Z readings have no such terms. In S only the cross product of
those two force columns contributes, with a nonzero constant multiplier:
the two edges meet at one body, where their mass-metric coefficients
multiply to minus the product of the three masses times $d_i^{-3}d_j^{-3}$.
Thus every pair in each slot must pass the next test.

## 5. The extra pair obstruction

In a single slot put $T_i=\tau+\alpha_i$, $L_i=T_i^2+a_i^2$.
For general nearby positions write $B_i^\perp$ for the part perpendicular
to $v_i$ and $U_i=B_i^\perp d_i^2/|B_i^\perp|^2$. The vector in the
velocity primitive, apart from constant weights, is

```math
U_i+(v_i-T_i U_i)/R_i.
```

At x, $U_i=J_0v_i/a_i$. Decompose the test shift as
$B_i=t_i v_i+e_i J_0v_i$, set $Z_{ij}=z_i n_j+z_j n_i$ (a matrix,
distinct from the position correction Z) and put

```math
k_i=-e_i/a_i^2-Z_{ii}/(d_i^2 a_i^3).
```

Under $\partial_B+\partial_z\partial_n$ the planar part of $U_i$
varies by $k_i J_0v_i$, and $L_i/2$ varies by
$T_i t_i-a_i^3 k_i-Z_{ii}/(2d_i^2)$. First normal derivatives of
$U_i$ are the normal displacements divided by $a_i^2$. These give the
cross term $T_i T_j Z_{ij}/(a_i a_j)^2$ in the varied numerator.

For a pair write $a=a_i,b=a_j,h=\alpha_j-\alpha_i,t=T_i,u=t+h$,
$c=v_i\cdot v_j,q=\det(v_i,v_j)$, $A=t^2+a^2,B=u^2+b^2,D=AB$.
Before variation the pair character is

```math
\frac{c+q(u/b-t/a)+ctu/(ab)}{\sqrt D}.
```

In its variation the $1/t$ coefficient at positive infinity is
$q(k_j-k_i)$: $tu/\sqrt D=1+O(t^{-2})$ and translations do not
change that leading constant. A derivative of a rational multiple of
$1/\sqrt D$ has zero residue there. Thus $k_i=k_j=k$ for all pairs.

Remove the common translation $t_i$ (an exact derivative) and multiply
by ab. Put $m=t_j-t_i$, $x=Z_{ii}/(2d_i^2 a)$, $y=Z_{jj}/(2d_j^2)$,
$w=Z_{ij}/(ab)$ and $P=c(ab+tu)+q(au-bt)$. The varied character now has
numerator $N_0+kN_1$ over $D^{3/2}$, where

```math
\begin{aligned}
N_0&=(wtu+m(ct+qa))D-P(-axB+(um-y)A),\\
N_1&=(abqh+c(a+b)tu)D+P(a^3B+b^3A).
\end{aligned}
```

Exactness requires $N_0+kN_1=Dp'-D'p/2$ for a rational p. As D has
simple roots, a pole of p anywhere finite is impossible by its leading
term. For clarity, define $\mathcal Lp=Dp'-D'p/2$. Subtract $\mathcal L$
of the following polynomials respectively:

```math
\begin{aligned}
p_0&=wtA-x((c(a-b)-qh)t+a(ch+q(a-b))),\\
p_1&=c(a+b)tA-a^4q+a^3bq-a^3ch+(a^2bc+a^2hq-a^3c)t .
\end{aligned}
```

In the second line use equivalently $p_1=c(a+b)tA+
\operatorname{rem}(atP,A)$, where the remainder is in t.
Each residual is A times a quadratic. If $A(r_0+r_1t+r_2t^2)=\mathcal Lp$,
then $\deg p\le2$ by leading terms and $A\mid p$ by reduction modulo A.
Thus the row is a multiple of $(-ha^2,h^2+b^2-a^2,h)$ and is killed by

```math
\Phi(r)=(a-b)r_0-ah r_1+a(b^2+h^2-ab)r_2.
```

Expanding the two residuals gives respectively
$-ab^2((a-b)^2+h^2)$ times **w** and **$(a+b)c+hq$**.
The former is Duff's `ExitPair.projection`; the latter is the extra
common variation. Hence

```math
Z_{ij}=-k\,a_i a_j\big((a_i+a_j)c+(\alpha_j-\alpha_i)q\big)
       =-k\,a_i a_j(p_l-p_i-p_j).
```

The last step expands $\det(v_i+v_j,A_i+A_j)$ using cyclic closure.

**Algebraic residue check.** `DoublePolar` and `DoubleResidue` verify
the initial residue argument without series. Before setting $k_j=k_i$,
the coefficient of $k_j-k_i$ in the scaled numerator is
$(abqu+bctu)D+b^3PA$. Subtract $\mathcal L(bctA)$; the result is A
times a cubic with leading coefficient $abq$. The other residuals
are A times quadratics. An exact residual $AR=\mathcal Lp$ of this
form still requires $A\mid p$. Writing $p=AU$ gives
$R=DU'+(\mathcal LA/A)U$. The second multiplier has degree at most
two, so a nonconstant U would make the first term have strictly
higher degree, at least four. Hence U is constant and the cubic
coefficient vanishes. This is `DoubleDegree.small_rhs`.

## 6. Closing the argument

By §2 the three products $a_i a_j(p_l-p_i-p_j)$ are strictly positive.
Multiply the equations for $Z_{ij}$ by $z_l^2$ and sum over the
three unordered pairs. Since z and n have zero sum, the left side
vanishes. The coefficient of $-k$ is real and strictly positive
because z is nonzero. This proves $k=0$ even for extension-field
coefficients. Now all off-diagonals vanish and the row sums give $Z=0$.
Since $z\ne0$, first a diagonal and then its row give $n=0$.
Now every $e_i=0$; closure forces all $t_i$ equal. Our complement to v
therefore has $B=0$. This works in both slots independently.

Only the five intercept readings remain. In the single-character
projection of W the $1/\tau$ coefficient is precisely the corresponding
force column: the transverse part has constant plus order $1/\tau^2$.
The six separate residues force the functional to vanish on all six
columns, which kills all five coefficients. This proves independence
of the fifteen limits over the clock field, in every degree.

To see the transfer without any unknown λ in the readings, let T be
the physical clock, Q the physical positions and Y the velocities.
Choose a linear functional l with $l(A(v))=1$, $l(v)=0$ and put
$H=l(Q_1-Tv)$, where the subscript denotes the first slot. Then
$\lambda H\to1$. Use $1/H$ as a collapsing coordinate. The other
sixteen rational readings are

* $T/H\to s$;
* the five functionals applied to $(Q_r-rTv)_{r=1,2}$, tending to
  the corresponding readings of Z since the common offset cancels;
* in each slot the planar readings of $H^2(Y-v-W(Q))$ and the normal
  readings of $H^3(Y-v-W(Q))$.

Here $W(Q)=\lambda W(X)$ and the normal component of C vanishes.
The formula for W uses only physical lengths and rational operations.
The denominators are nonzero on the scaled family for large s and
small positive λ. Clear them before transferring an identity; none
can vanish identically on the actual arc, by the same chart transfer.
If there were a polynomial relation, cancel the smallest power of
the collapsing coordinate and take the limit. This contradicts the
independence just proved. Thus the observed field has transcendence
degree at least 17.

In `DoubleScale` the polynomial velocity tests are `ExitPaired.signal`,
including the common product that clears the impact denominators.
Normalize both slots by $H^4$. The second slot uses its own position
factor internally; its ratio to H tends to one. This lets us
apply `ExitWeights.descend` to the polynomial tests themselves.

The ideal of J is prime of height four. The independent product
ideal with clock is prime by `FastHead.region_product` at each time
and polynomial identity in the remaining time variable. Choose a
transcendence basis for the quotient from the input letters. Its
time part has at most one member. Each slot's part is independent
on J and so has at most eight members by `ExitDimension.total`.
Any extra equation of the motion would, by `Radial.lift`, give
an eighteenth independent element on the product. This uses only
primality of the comparison ideal. `DoubleLocal` passes to short
intervals by uniqueness on the intersection. `DoubleCartesian`
recovers all three bodies by the centered linear inverse and uses
their actual lengths. This proves §1.

The limiting triangle and intercept are proof witnesses. No search
for a good time, observation after launch or truncation degree is an
input. This excludes an extra polynomial shortcut at doubling on an
actual finite input. It supplies no cost bound for computing the states
and no general solution of TB-1. The [independent contract](https://github.com/stefan-ernst/three-body-lean/blob/288db49901c0bf7389c9f7bc8287e85ff79d4fd3/papers/escape/double/DoubleAudit.lean)
states the equivalence in the Cartesian, positive-distance and
Several Dates encodings.
