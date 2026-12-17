#let title = [A three-body series for a specified date]
#let repo = "https://github.com/stefan-ernst/three-body/blob/"
#let old = repo + "a6236430ecbd825fe1931634b4f7997e98458beb/"
#let proof = repo + "4d675f3be4815af386b4be6410df738827b3903f/"
#let pin = "https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/"
#let src(name) = link(pin + name + ".lean")[#raw(name)]
#let rfour = link(old+"paper/coefficient-blocks.pdf")[R4]
#let rfive = link(old+"paper/prefix-state.pdf")[R5]
#let ink = rgb("#14273b")
#let accent = rgb("#12625d")
#let muted = rgb("#596a76")
#set document(title: title, date: datetime(year: 2026, month: 12, day: 17))
#set page(paper: "a4", margin: (x: 23mm, top: 23mm, bottom: 22mm),
  header: context {
    set text(size: 8.5pt, fill: muted)
    [DIRECT THREE-BODY PREDICTION #h(1fr) CAPPED DATE  ·  VERSION 1]
    line(length: 100%, stroke: 0.4pt + muted)
  },
  footer: context {
    set text(size: 8.5pt, fill: muted)
    [Research draft  ·  17 December 2026 #h(1fr) #counter(page).display("1 / 1", both: true)]
  })
#set text(font: "Libertinus Serif", size: 10.8pt, fill: ink, lang: "en")
#set par(justify: true, leading: 0.57em)
#set heading(numbering: "1.")
#show heading: set text(fill: accent)
#show link: set text(fill: accent)
#show raw: set text(size: 9pt)
#let note(body) = block(width: 100%, fill: rgb("#eef5f4"),
  stroke: (left: 2pt + accent), inset: 9pt, body)

#text(size: 20pt, weight: "bold")[#title]

*Abstract.* A clock with a finite limiting date lets us use one
launch-centered series even when the ordinary solution may end just
after the requested time. The evaluation uses linear solves on blocks
of coefficient indices. A second calculation checks the residual from
the same compressed data. Neither calculation samples the motion at
intermediate dates. The cost depends on a scaled size, which stays
bounded during complete escape but can be large even for periodic motion.

= The result and its condition parameter

Take positive masses, gravitational constant one, distinct initial
positions and arbitrary velocities in three dimensions. The closed
segment to the signed date $T$ must be ordinary. Set $A=abs(T)$ and
negate the velocities for negative time, undoing the sign on return.
Use oriented physical edges $q_i$ in cyclic order, with distances
$D_i=norm(q_i)$. For each of eight assignments $a_i in {2/3,1}$ set
$ s=log(1+t), quad Q_i=e^(-a_i s) q_i, quad
 W_i=e^((1-a_i)s) dot(q)_i, quad u_i=1/norm(Q_i). $
The dot denotes physical time. Define
$ M=1+max_i m_i + min_a max_(0<=t<=A) max_i
   {norm(Q_i), norm(W_i),u_i}. $

#note[*Conditioned theorem (paper).* The formula in §§2–3 gives the
state and the joint order-seven launch jet of one Cartesian position.
For explicit rational inputs of launch length $B$ and date length $H$,
absolute error $2^(-p)$ costs bit work and space polynomial in
$1+B+H+p+M$, including the checker. No bound on $M$ is supplied.
For each fixed rational ordinary future with all three distances tending
to infinity the bound is polynomial in $1+H+p$. Neither assertion
needs nonzero angular momentum.]

This addresses the scalar and boundary identity of
#link(old+"research/R1.md")[R1] and #link(old+"research/R2.md")[R2].
The dependence is on the *value* of $M$. A fixed bounded edge forces
$u_i$ to grow at least as $(1+t)^(2/3)$ even without close encounters.
The certificate encodes a whole arc in coefficient space. Avoiding a
time mesh does not show that the intermediate information is unnecessary.
Sections 7–10 apply the result to a different series: the fixed-launch
prefix problem #link(old+"research/R6.md")[R6].

*A limit of rescaling.* Even replacing the powers by arbitrary positive
scales $f_i$ and using an increasing time change $t=t(s)$ of span $L$
cannot always help. If $W_i=t'(s) dot(q)_i/f_i$ and $u_i=f_i/D_i$
are bounded by $B_0$, then
$ integral_0^A norm(dot(q)_i)/D_i dif t <= L B_0^2. $
This follows by multiplying the two bounds. Even if one only controls
the derivative of $q_i/f_i$ instead of $W_i$, orthogonal projection off
the edge gives the same bound on the length of its unit direction.
Both lengths equal $A$ on the rational unit rotation in #rfour §5.
This excludes simultaneous small span and small bounds in these
coordinates. It does not exclude putting the rotation in the readout.

#pagebreak()
= A clock with a rational target

Write the Newtonian edge accelerations as
$dot.double(q)_i=sum_j c_(i j) q_j/D_j^3$ by subtracting the two body
accelerations. The signed constants are linear in the masses. With
$z=e^(-s/3)$ and primes here denoting $s$ derivatives, solve formally
$ Q_i' &= W_i-a_i Q_i, quad z'=-z/3, \
  W_i' &= (1-a_i)W_i+sum_j c_(i j) z^(3a_i+6a_j-6) Q_j u_j^3, \
  u_i' &= -u_i^3 Q_i dot Q_i'. $
Every exponent is a nonnegative integer. These equations follow by
differentiation. Conversely the reciprocal identity persists by local
uniqueness. Initial data are the actual edges and relative velocities,
reciprocal lengths and one. Undo the powers at the target and use
the mass-weighted center and its exact uniform drift to restore labels.

*Cap.* For integer trial $k>=2$ put $D=2^k$, $K=A+(1+A)/D$. Introduce
$ s=log frac(1+K,1+K e^(-sigma)), quad
 b=frac(K e^(-sigma),1+K e^(-sigma)). $
In $sigma$ multiply the preceding field by $b$, and append
$b'=b^2-b$, $b(0)=K/(1+K)$. This advances $s$ at speed $b$ and stops
in the limit at $log(1+K)$. The extra log time is $log(1+1/D)<=1/D$.
For an integer $m>=1$ put
$ tau=m sigma=-log(1-x), quad x_* = 1-(D K)^(-m). $
At $x_*$ we have $e^sigma=D K$ and $s=log(1+A)$ exactly. In particular
$0<=x_*<1$, even at launch. No clock search is needed.

*The expression.* Divide the augmented state (including jets below)
by $k$ and denote its polynomial field in $tau$ by $F$. Thus for
the augmented $sigma$ field $P$, $F(v)=P(k v)/(k m)$. Write $c_0$
for the scaled seed. The series and recurrence are
$ C(x)=sum_(n>=0)c_n x^n, quad
 n c_n=[x^n] frac(x,1-x) F(C(x)) quad (n>=1). $
Here brackets apply to the full product. Take $k C(x_*)$ and undo
the scaling. For any assignment, all sufficiently large trials with
the choices in §3 give the same exact answer. For real inputs this
eventual value specifies the expression; for rational inputs §§4–5
gives a finite stopping test. The recurrence sums coefficients from
launch rather than restarting a local solution at successive dates.

#pagebreak()
= Local meaning and derivative cost

Use canonical positions and momenta and variable masses. Substitute
launch plus $2^(-J)$ times formal increments in the initial data and
masses; truncate products above total degree seven. This is a fixed
finite-dimensional real polynomial system. In particular the initial
velocities use $p_i/m_i$ *before* reversal. The mass derivative holds
momenta fixed. Inverses and positive square roots in the seed are
expanded at nonzero constants. Freeze all trial parameters and the
exponent assignment under differentiation.

*Good trials.* Use Euclidean norms, also on the list of jet coordinates.
Try each assignment at each $k$, skipping $k<max_i m_i$. For one
minimizing assignment the unperturbed state through $s=log(1+A)$
has norm at most a fixed multiple of $M$. Once $k>=C M$ this is below
$k/4$ (increase $C$ throughout as needed). On the ball of radius $2k$
the original log-time jet field and its derivative are bounded by
$L=C(1+k)^d$ for a fixed integer $d$, by summing monomial bounds.
Throughout take $d$ at least two and larger than the degrees of all
the augmented fields. Increase $k$ until $2^(-k)L<1$. Local existence
and the speed bound then extend the constant jet to the cap inside
radius $k/2$. This argument uses no promise beyond the date.

The seed perturbation has norm at most $2^(-J+C(B+1))$: a fixed number
of rational operations and radicals with nonzero divisors of inverse
size at most $2^("O"(B+1))$ suffices. Include variable masses as
constant coordinates for this comparison. Take
$ J=ceil(C(B+1)+4L(H+2)+10). $
Grönwall up to the first unit separation keeps the perturbation below
one over $s<=log(1+K)<=H+2$. Thus the scaled solution including the
pace is within the unit ball for the entire forward ray. This argument
also applies to ordinary small real launch perturbations, with a strict
margin. For real inputs use any sufficient seed bound in place of $C(B+1)$.

Choose $m$ large enough by exact coefficient sums that
$sum_alpha (1+abs(alpha)) 2^abs(alpha) norm(F_alpha)<=1/16$,
using rational upper bounds for norms. Here $abs(alpha)$ is total
degree. This costs $m="poly"(k)$, since one may keep masses as state
variables. Speed and derivative on the complex ball of radius two
are then at most $1/16$. Complex time disks of radius three about
each real forward time stay inside that ball by the straight segment
bound. Uniqueness glues the disks. Thus §2's Taylor germ solves
$(1-x) C'=F(C)$, and §4 proves convergence through the target.
The jet agrees by uniqueness with the derivatives of the analytic
flow. One differentiates this exact germ, never a rounding or a test.

#pagebreak()
= Constructing and checking the cells

For $abs(x)<1$, the disk $abs(w-x)<=abs(1-x)/8$ maps by
$-op("Log")(1-w)$ into the preceding tube: the real part exceeds
$-1$ and the imaginary part has modulus below two. Hence $norm(C)<=2$
there. Applying Cauchy's inequality to $(1-w)^r C(w)$ and then
extracting index $n$ from its normalized $r$th derivative gives
$ binom(n+r,r) norm(Delta^r c_n)<=2 dot 9^r. $
Here $Delta c_n=c_(n+1)-c_n$. Also $norm(c_n)<=4096/n$ for $n>=1$:
use $norm(C''(x))<=256/abs(1-x)^2$ on radius $1-1/n$ for $n>=2$.
The angular mean of the reciprocal denominator is at most $n$, and
the extraction factor is at most four. Use Cauchy directly for $n=1$.

*Construction.* Take $N=2^l$. On each dyadic band below $N$ use 64
equal cells or singletons. In a cell starting at $n$ the Newton tail
after $h$ terms is at most $3 dot 4^(-h)$ by the binomial ratio
$(t/n)^r$ for offsets $t<=n/64$. Apply #rfour §§3–5 with one parity
class replaced by all indices, step one, and $x/(1-x)$ replacing
$x/(1-x^2)$. Specifically solve for the polynomial cell by testing
the undivided recurrence against each binomial basis vector, using
the previous cells and the unknown current cell. The latter enters
affinely since two factors start too late. The multiplier argument
is unchanged: on a good trial the solution has size at most $1+3/16$
on the unit disk and the field derivative has slack up to two.
The summation matrix still has zero-one entries and zero diagonal.
Thus for any $r$ we get a rational polynomial $P_N$ of degree below
$N$ with sequence error at most $2^(-r)$ from the first $N$
coefficients, using $h=r+2l+3 c+20$ for $c$ cells, as in R4.

*Certificate, even on bad trials.* Check the seed and require on each
band $[n,2n)$ that the sum of squared coefficient norms of $P_N$
is at most $10^8/n$. With seed norm at most two this bounds its
coefficient one-norm by $U=10^4(l+1)$. Form the exact residual
$ R=(1-x)P_N'-F(P_N), quad
 sum_(i<N-1) norm([x^i] R)^2 <= 2^(-2q). $
Check this inequality and seed error at most $2^(-q)$. The cutoff
is essential: the next coefficient misses $N c_N$. On good trials
the low residual norm is at most $(2N+1)2^(-r)$: differentiation
costs $N$, and for the field use Parseval on $C$ plus the prefix
error as in R4, whose sup norm perturbation is at most $sqrt(N)2^(-r)$.

#pagebreak()
= Stopping and complexity

Take $b_*$ the least integer with $1-x_*>=2^(-b_*)$. To obtain $w$
bits in the normalized endpoint, set
$ l=2b_*+k+w+10, quad L_*=(U+2)^d, quad
 q=w+10(l+1)(L_*+1), quad r=q+l+4. $
Round integer budgets up. Since $norm(R)_1<=2N U+(1+U)^d$ in
coefficient one-norm, its uniform error up to $x_*$ is at most
$ N 2^(-q)+ exp(-(N-1)2^(-b_*))(2N U+(1+U)^d). $
Require the second term at most $2^(-q)$, replacing the exponential
by $2^(-floor((N-1)2^(-b_*)))$ for the check. Compare exponents, never
write that denominator. This passes for all sufficiently large $l$
since $l-b_*>=l/2$. In $tau$ time the residual is exactly the
differential defect. The interval length is at most $b_*$ and the
Lipschitz bound within one of the candidate is at most $L_*$. Thus
$(2^(-q)+b_*(N+1)2^(-q)) exp(b_* L_*) < 2^(-w-2)$.
This excludes a first unit exit, using only existence through the date.
Evaluate $P_N(x_*)$ with the remaining rounding budget.

*Bit operations.* Here $b_*=O(m(k+H+1))$. The shifted fractions of
R4 have denominators $(1-x)^j$, $j=O(d h+1)$, also after derivatives
and products. Their coefficients are interval polynomials. Split at
all shifts and sum squares exactly by finite differences and binomial
summation. At fixed field degree the number of shifts, test sums and
matrix entries is polynomial in $l+h$. Round after each cell as in
R4 and reject a singular solve or a cell violating even its parent
band's square budget before reuse. This bounds old basis coordinates
by $2^h$ times a fixed constant, including on failed trials. Fraction-free
elimination has polynomial operand lengths by minor bounds. Use binary
powering with the R4 absolute numerator budget at the rational target;
its length and each denominator loss are polynomial. Thus setup,
construction, verification and storage are polynomial in $B+H+k+w$.
Enumeration of trials starts at a finite integer and increments by one,
trying all eight assignments before increasing the budget.

*Output.* Take $k>=B+H+p+2$ and aim for $k$ unscaled fractional bits.
Undoing the jet scale costs at most $7J$ guard bits plus a fixed factorial
loss. Undoing state and edge scaling costs $O(H+log k+1)$ more.
Center reconstruction and its derivatives use fixed-degree algebraic
operations on launch data and are linear in the edges with coefficients
bounded by $2^("O"(B+H+1))$. Use these bounds in $w$, enclosing the
known multipliers to match the normalized tolerance. Increase $k$
until acceptance. A good trial occurs with $k="poly"(B+H+p+M)$.

#pagebreak()
= The scalar decoder and complete escape

By uniqueness the scalar component $f$ at this date satisfies
#link(old+"research/R2.md")[R2]'s $dif f[Y+3T X]=2f$ and scaled
boundary condition: similarity reduces the latter to uniform short-time
continuity on compact ordinary launch sets. Here $X$ is the Hamiltonian
field and $Y=(2q,-p)$ the dilation generator. Conversely that test
identifies the same component. The local series agree on overlaps.

One may discard all other output components and use the
#link(old+"research/R1.md")[R1] decoder. To see its cost, endpoint
distances lie between $1/M$ and $M(1+A)$. Some coordinate plane has
$abs(Delta)>=m_1 m_2/(9 M^2 (M(1+A))^8)$ by R1 §3 (bodies numbered
from zero). All jet entries have logarithmic magnitude bounded by a
polynomial in $B+H+M+1$ by applying §3 at one good trial independent
of $p$. Try all planes with certified arithmetic. On a good one, the
factorization $Delta=a_1 a_2 x y (x-y)^2$ in R1 and individual upper
bounds give inverse sizes at most exponential in that polynomial for
each factor. This controls root separation and the differentiated
root equation. For a complex square root use either real or imaginary
component as the larger pivot, testing both with interval arithmetic.
The remaining divisors are masses, distances, weights and nonzero
node lengths with the same bounds. Distinct rational masses differ by
at least $2^(-O(B))$; equal masses use the zero-versus-one derivative
test. A fixed number of operations with these bounds costs only
polynomial guard bits: propagate absolute errors by the product rule
and twice the inverse lower bounds for divisions. Retry with increasing
$k$ if tests or widths fail. This prices the scalar route separately.

*Which launches lose the condition cost?* Use the pinned
#src("SpaceFlyoutCoulombReadout") (`scalar_readout`),
#src("SpaceFlyoutCoulombReport") (`Facts`),
#src("SpaceFlyoutCoulombThreeWays") and #src("SpaceFlyoutCoulombPace").
For a full ordinary future with all distances diverging the three
possibilities have $D_i asymp (1+t)^(a_i)$ with exponents respectively
$(1,1,1)$, $(2/3,2/3,2/3)$ or a permutation of $(1,1,2/3)$.
For the parabolic case use the lower comparisons of all three gaps to
the inertia radius; for the mixed case use `Marginal` and the nonzero
outer speed. Accelerations are $O(t^(-4/3))$, so relative velocities
have limits with tails $O(t^(-1/3))$. Each sublinear edge has zero
limiting velocity. The correct assignment therefore bounds $M$ on
the whole ray by continuity on the initial compact part. No finite
classification test is assumed.

#pagebreak()
= An application to the original 26 series

For #rfive use the positive sign and one fixed rational launch with
nonzero centered spin and ordinary future. Here $S$ is squared raw
phase size, $R=sum D_i$, $V=product D_i$, $h=(1+S+t^2)^(-1/2)$,
$X=t h$, $y$ the scaled time and $delta$ the width in R5. Denote by
$v$ the packed unit state. At level $j$ use $y=(j+1)log(2)/2$;
$A_j$ here means the sum of the first $2^j$ terms.

*Complete escape gives all precisions.* To compute the actual lifted
state retain the initial chart. For each Hopf root $r_i$ of $q_i$,
transport $Z_i=e^(-a_i s/2) r_i$ in §2 by
$ Z_i'=u_i L^*(Z_i,W_i)/2-a_i Z_i/2. $
Here $L^*$ is `Lt` in #src("SpaceData"). Indeed the pin's raw root
field divided by $V$ is $L^*(r_i,dot(q)_i)/(2D_i)$. Recover centered
momenta $p_i$ of bodies numbered from one. The gauge determines
$P_1=(D_2 p_2-D_3 p_1)/R$, $P_2=P_1-p_2$, $P_3=P_1+p_1$;
the lifted conjugates are $2L^*(r_i,P_i)$ by #src("SpaceClifford").
Reselecting charts at the endpoint could lose phase.

The meter satisfies $dif y/dif t=h^(-7)/(delta R V)$ by
#src("SpaceMeterFlow") and #src("SpatialMeter"). Adjoin $Y=e^(-8s)y$,
$ Y'=-8Y+(e^(-s)/h)^7/(delta R V), quad Y(0)=0. $
This is a bounded polynomial extension on the correct branch. In detail
use $w=e^(-s/6)$ and $a=max a_i$. Form $e^(-a s)R$ as a sum of
$w^(6(a-a_i)) norm(Z_i)^2$ and invert it; it stays bounded away from
zero. Use these same scaled weights in the gauge. Velocities use
$w^(6(1-a_i)) W_i$. Compute $1/V$ from the $u_i$ and nonnegative
powers of $w$. The roots multiplied by $e^(-s)$ use $w^(6-3a_i)Z_i$,
giving the similarly scaled conjugates. Thus $(e^(-s)/h)^2$ is the
sum of their squared norms plus $w^12+(1-w^6)^2>=1/2$. Adjoin each
reciprocal by $v'=-v^2 f'$ for $v=1/f$, and inverse square root by
$v'=-v^3 f'/2$; initialize algebraically. The forcing and $Y$ are bounded.

At any dyadic $s$ of polynomial size one can instead use ordinary
bounded polynomial-IVP evaluation (#link("https://arxiv.org/pdf/1608.00135")[Pouly, Thm 7]),
trying all assignments in parallel. Recovering $y$ costs $O(1+s)$
guard bits. Double then bisect in $s$ until the desired $y$ residual
is certified: §8 gives $s=O(log(2+y))$, and $dif y/dif s=O(e^(8s))$
on this branch. Interval overlap at sufficient precision permits return
by R5's bounded state speed. Thus R5 §4 gives all prefix precisions
in polynomial work in $p+log(2+j)$, allowing log-time continuation.

#pagebreak()
= Which bits carry motion?

*Clock.* #link("https://zenodo.org/records/2440705/files/article.pdf#page=61")[Sundman, §§28–31, especially (175)]
gives launch-derived positive lower bounds on the two larger distances
and a speed bound for the spectator of a sufficiently close pair.
Take smaller rational thresholds and a larger rational momentum bound.
By #src("SpatialGrowth") and #src("SpatialCeiling"),
$R<=S=O(1+R)=O(1+t)$: the radial pairing is bounded by $S/4$ in
absolute value, so the derivative of the square root of one plus
inertia is bounded. Put $U=sum_(i<j) m_i m_j/D_(i j)$ and let $E$
be centered energy. For inertia $I$, $I'/2$ is this pairing and
$(I'/2)'=2E+U$. Thus $integral_0^T U dif t=O(1+T)$. Since
$1/(R V)<=C U$ and $h asymp 1/(1+t)$, §7 gives, for $T>=1$,
$ c T^4 <= y(T) <= C (1+T)^8. $
The lower bound uses $R V<=R^4$. No closest-pair floor is used.

*Pole.* The unit vector $e_X$ on the time axis is an equilibrium.
Packing gives $norm(v-e_X)^2=2h^2(1+S)/(1+X) asymp R/t^2$ at late
times. By #rfive §§2–3 the prefix distance is between $1/5$ and $9/5$
times this state's distance, up to $32 dot 2^(-j)$ additively.
When all distances diverge with exponents $a_i$,
$y asymp t^(8-max a_i-sum a_i)$. For a bounded pair and outer scale
$t^a$ one has $y asymp t^(8-3a)$: integrate $t^(7-3a)/D_"inner"$
using bounded inner distance for the lower bound and the virial integral for the upper.
The bounded case follows by $R=O(1)$. Consequently:

#set text(size: 10.2pt)
#table(columns: (1.7fr,1fr,1fr), inset: 4pt, stroke: 0.3pt + muted,
  [Motion], [$y(t)$], [$norm(A_j-e_X)$],
  [Bounded], [$Theta(t^8)$], [$Theta(j^(-1/8))$],
  [Hyperbolic / parabolic], [$Theta(t^4)$ / $Theta(t^(16/3))$], [$Theta(j^(-1/8))$],
  [Hyperbolic–parabolic], [$Theta(t^(13/3))$], [$Theta(j^(-3/26))$],
  [Hyperbolic–elliptic], [$Theta(t^5)$], [$Theta(j^(-1/10))$],
  [Parabolic–elliptic], [$Theta(t^6)$], [$Theta(j^(-1/9))$],
  [Oscillatory], [$O(t^8)$], [$O(j^(-1/12))$])

For oscillation §6's classification gives negative energy and no
linear exit. #src("SpaceFlyoutTwoReadings") (`negative_diameter`,
start at zero) gives $R=O(t^(2/3))$. Thus every launch has the last
upper rate. Conversely at running records of $R$,
$y(T)>=27T^8/(8delta R(T)^4)$ by AM–GM. Hence
$limsup_(j->infinity) j^(1/8) norm(A_j-e_X)>0$ for every launch:
pass to the nearest level by the fixed flow Lipschitz factor over
bounded time relative to the pole; bounded motion follows from the
table. These are asymptotics, not computable crossover dates. The
coarser $O(j^(-1/16))$ follows with effective constants directly from
the clock and linear size bounds.

#pagebreak()
= Reading positions from ten entries

#set text(size: 10.5pt)
Let $l=ceil(log_2(2+j))$ and $p_j=ceil(2l/5)+ceil(log_2(1+l))$.
Suppose the two time entries and any two four-dimensional roots of
$A_j$ are available to Euclidean error $d=2^(-p_j)$ in time polynomial
in $l$. Then for this launch all positions at integer $T>=0$ are
available to any fixed absolute tolerance in polynomial time in date
length. Complete escape already follows from §6. In the other cases
the shortest edge stays bounded above (negative energy or a bounded
pair). Thus $R V=O((1+t)^3)$ and $y(T) >= c T^5$ for some
positive constant for large $T$.

*A posteriori bound.* Subtract the constant in R5's Hankel integral.
Along a horizontal then vertical path of length $r$ the displacement
in split norm is at most $24(e^(r/24)-1) norm(G(v))_2$ by the field
Lipschitz bound. R5 §3's integral, including norm conversion, therefore
gives $norm(Psi(v)-v)<=24(4/5)norm(G(v))_2$. The real sphere field
projects its outer part orthogonally onto the tangent space. This
outer part is independent of $X$ and homogeneous of degree eight in
the other entries. By #src("SpaceMajorField") its scaled Euclidean
size is at most $12 sqrt(8)(1-X^2)^4/20480$. Thus the displacement is
at most $(1-X^2)^4/16 <= (1-X)/8$. For observed time numerator $x$ set
$ a=d+32 dot 2^(-min(j,p_j+6)), quad L=8(1-x+a)/7, quad D=a+L^4. $
Then $1-X<=L$ and every observed entry is within $D$ of the true
state. Since $1-X=O(1/t)$ and $j$ grows at least as $t^5$ on this
branch, $D=o(t^(-2))$. No denominator of length $j$ is formed.

*Search.* Bracket by launch (level $-1$) and level $(1+T)^9$,
checking the upper sign. Bisect integer levels using interval signs
of $X-T h$. At an ambiguous sign or adjacent bracket try the physical
readout; otherwise retain strict signs. Every midpoint before stopping
is at least half the true target level minus one. Thus all tested
stamps tend to infinity. At ambiguity $abs(t-T)<=2(1+T)D/h$, first
giving $t/T -> 1$ and then $abs(t-T)=o(1)$. Adjacent stamps differ by
$O(T^(-3))$ since $dif t/dif y=O((1+t)^(-3))$; use either endpoint.
Interval division certifies stamp errors tending to zero. Each physical
edge is the quadratic Hopf map divided by $h^2$; root sizes are
$O(t^(-1/2))$. Interval error is $O((t^(3/2)+t^2)D)=o(1)$. Restore
center drift at $T$, not at the probe.

#pagebreak()
= Certification at a close approach

#set text(size: 10.8pt)
One cannot multiply the time error in §9 by an assumed global velocity
bound. Work in the center frame and choose a rational $rho>0$ so small
that $2rho$ is below both Sundman thresholds and $4rho$ is below one
quarter of the requested tolerance. Where all distances are at least
$rho$, energy bounds every speed by a computable $B_rho>=1$.

On an interval of length $eta<rho/(2 B_rho)$ either all distances
stay at least $rho$, or one pair reaching $rho$ or less stays below
$2rho$ throughout. Indeed, to reach $2rho$ it would traverse the
annulus with both other distances large and relative speed at most
$2B_rho$. In the second case the spectator and hence the pair center
have computable bounded speeds by §8 and momentum conservation. Each
inner body stays within $2rho$ of that center. With $C_rho$ the
maximum of these bounds and $B_rho$, the position error per body from
the time mismatch is at most
$ 4rho + C_rho eta. $
Check the interval conditions, charge this error and the edge and
center arithmetic, and accept only within tolerance. If any check fails
use §§1–5. All checks succeed eventually on the four non-complete
branches, so the exception cost is finite over integer dates for a
fixed launch. Run the full-state coefficient calculation and the prefix
method by interleaving bit operations. Thus one needs no classification
oracle. The prefix procedure uses only $O(log(2+T))$ queries of that
bit length. This proves §9, without a velocity or launch-jet guarantee
from the coarse prefixes.

#note[*Still open.* For a fixed rational ordinary launch with nonzero
spin, how can one generate those ten entries at the indicated precision
when the smallest distance stays bounded above? The constant pole
captures some leading bits but cannot meet this schedule: even $h$
is of order $1/t$, with transfer error $O(t^(-4)+2^(-j))$. The new
date series solves a different conditioned problem. Its cost can still
grow as a power of the date rather than its bit length.]

*Proof status.* #link(proof+"ThreeBody/CappedDate.lean")[CappedDate]
checks the clock identities, residual split and first-exit implication.
#link(proof+"foundation/VirialClock.lean")[VirialClock] checks the
quartic and eighth-power comparisons conditional on the perimeter and
spectator bounds. #link(proof+"foundation/EscapeLift.lean")[EscapeLift]
checks root transport and the gauge identity;
#link(proof+"foundation/PrefixPole.lean")[PrefixPole] checks the speed
and posterior inequalities. The complex analysis, cost estimates,
Sundman inputs, classification applications and full reductions are
paper arguments. See #link(proof+"PRIOR_WORK.md")[source comparison].
The varying-input lower bound in R5 does not prove fixed-launch hardness.
