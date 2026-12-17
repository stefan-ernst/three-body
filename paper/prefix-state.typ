#let title = [What a three-body coefficient sum reveals]
#let repo = "https://github.com/stefan-ernst/three-body/blob/"
#let proof = repo + "606705bd64b203d31a437391951fe3ddd10166ac/"
#let pin = "https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/"
#let src(name) = link(pin + "ThreeBody/" + name + ".lean")[#raw(name)]
#let dam = "https://arxiv.org/pdf/2612.22767v1"
#let ink = rgb("#14273b")
#let accent = rgb("#12625d")
#let muted = rgb("#596a76")
#set document(title: title, date: datetime(year: 2026, month: 12, day: 17))
#set page(paper: "a4", margin: (x: 23mm, top: 23mm, bottom: 22mm),
  header: context {
    set text(size: 8.5pt, fill: muted)
    [DIRECT THREE-BODY PREDICTION #h(1fr) R5 / PREFIX INVERSION  ·  VERSION 1]
    line(length: 100%, stroke: 0.4pt + muted)
  },
  footer: context {
    set text(size: 8.5pt, fill: muted)
    [Research draft  ·  17 December 2026 #h(1fr) #counter(page).display("1 / 1", both: true)]
  })
#set text(font: "Libertinus Serif", size: 11pt, fill: ink, lang: "en")
#set par(justify: true, leading: 0.6em)
#set heading(numbering: "1.")
#show heading: set text(fill: accent)
#show link: set text(fill: accent)
#show raw: set text(size: 9pt)
#let boxnote(body) = block(width: 100%, fill: rgb("#eef5f4"),
  stroke: (left: 2pt + accent), inset: 9pt, body)

#text(size: 20pt, weight: "bold")[#title]

*Abstract.* A partial sum of the normalized spatial three-body series
encodes a state at an auxiliary time proportional to the logarithm of
its length. We give the transform, a uniform inverse and an error bound.
This lets us transfer a physical prediction lower bound to a question
about adding coefficients. The distinction between one fixed launch
and a family of rational launches is essential.

= Three equivalent queries

Take three positive masses, distinct positions and arbitrary velocities in
space, with gravitational constant one. Use the 26 coefficients per order
of #src("SpatialRead") with a valid edge chart. Write $B(z)=sum_(n>=0)a_n z^n$.
For either fixed sign $sigma=plus.minus 1$, let $phi$ be the flow of
$G=sigma delta F$, where $F$ is #src("SpaceSphereData")'s sphere field,
$P$ is #src("SpaceMajorBase")'s field weight and $delta=1/(20480P)$.
Then $B(sigma z)=phi_(op("artanh") z)(a_0)$ by the series equation.

#boxnote[
*Theorem.* For $N=2^j$ the following vector queries are polynomial-time
interreducible, preserving the launch and sign:
$ A_N=sum_(0<=n<N) sigma^n a_n, quad
  M_r=sum_(0<=n<N) sigma^n (n/N)^r a_n, quad phi_y(a_0). $
Use $0^0=1$. Supply $j>=0$ in binary, $r>=0$ and precision $p>=0$
in unary, $y>=0$ dyadic with explicit numerator and denominator.
Charge all rational launch bits, work space and checking; require
absolute Euclidean error at most $2^(-p)$. For $j>=2(p+12)$, one
query for $A_N$ at $p+12$ bits suffices for any $M_r$.
]

With varying rational launch, already the $sigma=1$ query for $A_N$ is
PSPACE-hard under polynomial-time Turing reductions, using
#link(dam)[Doron-Arad–Mossel v1, quantitative Lemma 1.3] (§§5–6).
This implication does not require the earlier block algorithm.

*Uniform strip.* The real Euclidean unit ball is invariant: the derivative
of $1-norm(v)^2$ is $-2 sigma delta chi(v)(1-norm(v)^2)$; compare
#src("SpatialBall") and #src("SpatialBallFlow"). Use the maximum of
the eight Euclidean block norms, adding the sizes of real and imaginary
parts for complex vectors. This split norm is invariant under $i$;
Euclidean size is at most $sqrt(8)$ times it. Multilinear expansion of
#src("SpaceMajorField") in real and imaginary parts gives, at split size
at most $R=17/16$,
$ norm(G) <= (12R^8+39R^10)/20480 < 1/200, quad
  norm(D G) <= (96R^7+390R^9)/20480 < 1/24. $
Vertical continuation for length two moves less than $1/100$. Local
holomorphic solutions therefore extend to $abs(Im y)<2$ by uniqueness
along the real line and vertical segments, with Euclidean size below three.

#pagebreak()
= Transfer at a moving center

For *every integer* $m>=1$ put $v_m=phi_(frac(log(2m),2))(a_0)$ and let
$A_m$ use the first $m$ terms. All logarithms here are natural unless
subscripted. Define
$ Psi(v) = 1/(2 pi i) integral_H e^w phi_(-frac(1,2) op("Log")(w))(v) (dif w)/w. $
The contour runs inward on the lower negative bank from infinity to
radius one, counterclockwise around the circle, then outward along the
upper bank. Use principal logarithm limits. Conjugation makes the result
real. Replacing the flow by a constant returns that constant: the rays
cancel and the circle takes the residue. In particular $norm(Psi(v))<9$
by absolute integration using §1.

#boxnote[*Transfer estimate.* Uniformly over the launch and sign,
$ norm(A_m-Psi(v_m)) <= 32/m. $]

*Proof.* For $m>=2$ extract $[z^(m-1)] B(sigma z)/(1-z)$ by Cauchy
integration. The half-logarithm of $(1+z)/(1-z)$ continues the state
to the plane slit outward from both endpoints, with imaginary time
bounded by $pi/2$. Expand the contour, leaving an indentation of radius
$1/m$ at one. At minus one shrink the indentation to zero: the integrand
is bounded there for fixed $m$. The outer circle vanishes at infinity.
The negative slit contributes at most
$ 3/pi integral_1^infinity x^(-m)/(1+x) dif x <= 3/(pi m). $

On the positive slit and its indentation put $w=m(1-z)$. The minus
sign in $frac(dif z,1-z)=-frac(dif w,w)$ reverses the resulting orientation to
the one specified above. The exact integrand on $H$, apart from
$frac(dif w,2 pi i w)$, is
$ (1-w/m)^(-m) phi_(u+c)(v_m), quad
  u=-frac(1,2) op("Log")(w), quad c=frac(1,2) op("Log")(1-w/(2m)). $
Indeed the real translation by $log(2m)/2$ is exact by autonomy.
The logarithms are continued from $0<w<1$ and have the indicated
bank limits. On the circle the combined imaginary time has modulus
at most $pi/2$; the same holds while removing the correction.

On that circle the exponent error $abs(-m op("Log")(1-w/m)-w)$
is at most $1/m$ by the logarithm series. The kernel changes by at
most $5/m$ and the time by at most $1/(3m)$. With Euclidean speed
below $3/200$ the total circle error is at most $16/m$.
On either ray $w=-x$, first replace the kernel, using
$ 0<= integral_1^infinity ((1+x/m)^(-m)-e^(-x))/x dif x
  <= integral_0^infinity ((1+x/m)^(-m)-e^(-x)) dif x = 1/(m-1). $
Then remove the real time correction of size at most $x/(4m)$
against $e^(-x)/x$. Including both banks costs at most $3/m$.
This proves the estimate; $m=1$ follows from boundedness.

#pagebreak()
= Inverting the sum and recovering all orders

Write $D=Psi-op("Id")$. For two seeds in the real ball, follow first a
horizontal and then a vertical segment of total length $l$. The difference
of the two displacements is bounded in Euclidean norm by
$sqrt(8)(e^(l/24)-1)$ times the initial Euclidean distance: apply
Grönwall in split norm, then integrate the difference of the fields.
Subtract the constant kernel in §2. The circle has $l<=2$ and the
rays have $l<=2+frac(1,2) log(x)$, so
$ op("Lip")(D) <= sqrt(8) (e (e^(1/12)-1)
  + 1/pi integral_1^infinity e^(-x) (e^(1/12)x^(1/48)-1)/x dif x)
  <= sqrt(8)/11 (e + 1/(pi e)) < 4/5. $
Use $e^(1/12)<=12/11$ and $x^(1/48)<=1+(x-1)/48$ for $x>=1$.

Given a vector $b$ close to $Psi(v)$, start at zero and iterate
$ z_(k+1) approx Pi(b-D(z_k)), $
where $Pi$ projects onto the closed Euclidean ball. Projection cannot
increase the distance to $v$. Keep every iterate in the ball, with
error at most $eta$ per step including evaluation and rounding. Then
$ norm(z_k-v) <= (4/5)^k + 5(norm(b-Psi(v))+eta). $
This works even if the supplied vector is outside the image.

*Higher moments.* For $r>=1$, integrating the indicator $n<N t$ gives
the exact partial summation identity
$ M_r=A_N-integral_0^1 r t^(r-1) A_(ceil(N t)) dif t. $
Use §2 inside this integral, replacing the ceiling by $N t$ in the
flow time. For $t>=1/N$ this costs at most $33/(N t)$: the time
change is at most $1/(2N t)$ and $op("Lip")(Psi)<=9/5$.
Below $1/N$ use $norm(A_m)<=41$ and $norm(Psi)<=9$. Substitution
$s=-r log t$ yields
$ Q_r(v)=Psi(v)-integral_0^infinity e^(-s) Psi(phi_(-s/(2r))(v)) dif s,
  quad norm(M_r-Q_r(v_N)) <= (150+33j)/N. $
Indeed $integral_(1/N)^1 r t^(r-2) dif t$ is $log N$ for $r=1$ and at
most two otherwise. In addition,
$ op("Lip")(Q_r) <= 9/5 (1+sqrt(8)/(1-1/(48r))) < 8. $
No precision loss growing with the order is needed in this branch.

For $j>=2(p+12)$ use $b$ within $2^(-p-12)$ of $A_N$, the same
step tolerance and $4(p+12)$ iterations. The last three bounds, with
$Q_r$ evaluated to $p+3$ bits, give error below $2^(-p)$.
For order zero simply return the supplied enclosure.

#pagebreak()
= Bit costs and directions of reduction

*Local computations.* To evaluate $Psi$ or $Q_r$ to $q$ bits, truncate
each infinite interval at $C(q+1)$ for a sufficiently large absolute
constant. The tails are exponentially small by §1. In the double integral
combine the flow times, so the initial vector stays real. On the
circle write $w=exp(i pi t)$, $-1<=t<=1$, with continued logarithm
$i pi t$; on each ray write $op("Log") w=log x plus.minus i pi$.
These parameterizations extend to complex neighborhoods of radius
$1/8$ in each real variable: even including the perturbation of $s$,
the imaginary time stays below two in modulus. The integrands have
absolute constant bounds there, independently of $r>=1$.

Divide into panels of length at most $1/32$. Interpolate at $d+1$
equally spaced rational points, $d=O(q+1)$, and integrate the
polynomial exactly. The Cauchy interpolation remainder on a circle
of radius $1/8$ about the panel center is $O((2/7)^(d+1))$ by the
product of node distances. The integrated Lagrange weights have
polynomial bit lengths and absolute sum at most panel length times
$(2e)^d$ by the factorial denominators. In two variables apply the
integrated remainder successively (the first error bound holds on
the second complex neighborhood too, so apply its interpolation
bound there). Polynomially many panels and $O(q+1)$ guard bits suffice.

Each flow call spans $O(q+1)$ real time and bounded imaginary time.
Use horizontal then vertical Taylor steps of length at most $1/16$.
From a center of split size at most $1+1/32$ a time disk of radius
$1/2$ stays inside §1's tube: radial speed costs at most $sqrt(2)/200$
in split norm. Hence degree $O(q+1)$ suffices, allowing $exp(O(q+1))$
total error amplification and retaining the strict tube margin by
induction. Round between steps. Within each step the polynomial
recurrence uses fixed degree: order $n$ is built from at most $O(n)$
seed and field factors per product and divisions by integers at most
$n$ (expand as a rooted tree with $n$ field nodes). A common denominator
therefore divides a power $O(n+1)$ of the input denominator times
$n!$ raised to $O(n+1)$; Cauchy bounds control numerators.
Use dyadic approximations to the fixed-size algebraic field data;
coefficient errors enter as bounded forcing in the same stability
estimate. Elementary functions on these panels use ordinary range
reduction and Taylor bounds. Project by dividing by $max(1,norm(x))$,
then round components toward zero with certified lower magnitudes.

*Reductions.* Order zero is included. For $j<2(p+12)$ use
#link(repo+"e7adbe524d7d081ed7bdc7f2d62bab57c0df4e6a/paper/coefficient-blocks.pdf")[R4 §§3–6]
on the parity cells with polynomial weights, at cost polynomial in
launch length, $j,p,r$. Otherwise §3 applies. To get $A_N$ from a
state query, use §2 at $y=frac(j+1,2)log(2)$ in the deep branch,
rounding the time to $p+4$ fractional bits. Conversely approximate
$frac(2y,log 2)$ to within $1/4$, round to a positive
integer $j+1$ (clamp at one), and correct the bounded time difference
locally after inversion. Use a constant number of extra bits. If the
level is shallow, compute the state locally from launch in $O(p+1)$
time span. The time arithmetic needs $O(p+log(2+j))$ significant bits
in addition to input lengths. Deep queries never write $N$.

#pagebreak()
= From binary auxiliary time to physical positions

Take the positive sign. Write $phi_y(a_0)=(Y,X,h)$, with physical time
$tau=X/h$ and $r_i$ the three squared edge-root norms in $Y$.
The normalized time $y$ corresponds to sphere time $delta y$.
We show that for rational launch with nonzero centered angular momentum
and rational $T>=0$, positions at $T$ reduce in polynomial bit cost
to state queries. We need only ordinary motion through $T$. Queries
may extend beyond it; the normalized flow exists globally.

*Data from launch.* Choose a nonzero Cartesian component of centered
spin by exact arithmetic. #src("SpatialInitialBudget"),
#src("SpatialProtection") and #src("SpatialHours") give an envelope
$b_0 in (0,1]$ and a reach $S$ such that the strictly increasing
stamp attains $T$ at $0<=y_*<=S/delta$ and
$ h>=b_0, quad h (r_1+r_2+r_3)>=b_0 quad "whenever" quad abs(tau)<=T. $
These constants use only a fixed number of rational operations,
square roots, absolute values and extrema. See #src("SpatialHorizonFloor"),
#src("SpatialCap"), #src("SpatialEnvelope") and #src("SpaceMeterData").
Degree is bounded and logarithmic height is linear in input length
plus one, by successive fixed-degree operations. Root separation
therefore allows dyadics $0<b<=b_0$ and $U>=S/delta$ of polynomial
bit length in polynomial time. Use the original reach before rounding.

*A one-sided test.* Choose dyadic mesh $a>0$ and state error $d>0$.
For desired position tolerance $epsilon$ enforce #src("SpatialMargins"):
$ a<1/12, quad d+36a<min(1,b/4,epsilon (b/2)^3/32), $
$ 2(1+T)d < b/2 Gamma, quad
  Gamma=op("gain")(b/2) min(delta a/2,op("radius")(b/2))^3, $
using the launch-dependent meter functions above. Choose $a$ first
with slack, then $d$. Positive lower scales have polynomial bit length
by the same argument. At a dyadic midpoint $x$ declare “before” if
$ hat(X)-T hat(h)+(1+T)d < 0. $
This implies $x<y_*$. Conversely if $0<=x<=y_*-a/2$, the backward
bound of #src("SpaceMeterInverse") at the target and monotonicity give
$T-tau(x)>=Gamma$. The protected height forces the test to succeed.
This is #src("SpaceSharedSign")'s test, here without cached centers.

Bisect $[0,U]$, moving the lower endpoint on success and the upper
otherwise. The invariant is $l<=y_*<=u+a/2$. After $n$ probes,
$0<=y_*-l<=U 2^(-n)+a/2$. Take $U 2^(-n)<=a/2$: both the count and
the argument lengths are polynomial. State speed is below one, so a
final query at $l$ costs at most $a+d$ in state error. Read positions
by the quadratic edge maps divided by $h^2$, mass fractions and the
exact center drift. Indeed the estimated height exceeds $b/2$ and
twice the state error; #src("SpaceCertSound") bounds position error in
block norm by $32(a+d)/(b/2)^3<epsilon$. Allow extra output bits for
norm conversion and rounding. No velocity denominator is needed.

#pagebreak()
= Which launches are hard?

*Varying rational inputs.* Use the reduction of
#link(dam)[Doron-Arad–Mossel v1, Appendix E, quantitative Lemma 1.3].
It maps a quantified Boolean formula to a polynomial-bit ordinary
planar instance and date with distance $D_12<=1/2$ or $D_12>=2$
for all sufficiently large sizes. We need to verify centered spin;
individual nonzero spins alone could cancel.

Before their final scaling, use the paper's $H$ and write $h_D$ for
its orbital parameter. From Appendix B.1, (95)–(97), (108) and the
estimates immediately before (211),
$ h_D^(-1)=H^(o(1)), quad m_1=H^(-6), quad m_2=H^(-5+o(1)), quad m_3=1. $
Here the paper's losses $xi^(-C)=H^(C/s_b)$ are subpower.
Body three starts at rest at the origin. Write $L_i=q_i times v_i$
for the scalar planar cross product. Before rounding these are $h_D$
and $-(1+o(1))h_D$ for bodies one and two. Positions and speeds are
$H^(o(1))$ in size or smaller by their negative Kepler energies and
radius bounds. Rounding by $H^(-6)$ per coordinate changes each
product by $o(h_D)$. By #src("PhysicalData") and #src("Momentum"),
the centered spin $J$ satisfies
$ (sum_i m_i) J=m_1 L_1+m_2 L_2+m_1 m_2 (q_1-q_2) times (v_1-v_2). $
The last term is $O(H^(-11+o(1)))$, so $J=-(1+o(1))m_2 h_D != 0$.
Scaling positions and speeds by $lambda>0$ and masses by $lambda^3$
in (471) multiplies $J$ by $lambda^5$. Embed in space and apply §5.
Constant absolute precision decides the gap. Bounded small formula
sizes can be handled separately. Thus a uniform polynomial algorithm
for $A_N$ would give $sans("P")=sans("PSPACE")$.

= One precision schedule for a fixed launch

Fix a nonzero-spin rational launch with an ordinary future and all
pair distances $D_i=O(1+tau)$. This includes bounded motion and
also any launch with uniform positive clearance, since in the latter
case energy bounds the speeds. Since $r_i=h^2 D_i$ and
$h<=(1+tau^2)^(-1/2)$,
$ (dif tau)/(dif y)=delta frac((r_1+r_2+r_3) r_1 r_2 r_3,h)=O((1+tau)^(-3)). $
Hence $y_*=Omega(T^4)$ for large $T$. No clearance or growth
constant need be supplied to the algorithm.

#pagebreak()
#boxnote[
*R6.* For one such fixed rational launch, suppose $A_N$ with $sigma=1$
can be computed in time polynomial in the length of $j$ at just
$ p(j)=256 ceil(log_2(2+j)) $
bits. Then positions to any fixed absolute accuracy at nonnegative
integer dates $T$ take polynomial time in the length of $T$. The
multiplier 256 is sufficient; we do not optimize it.
]

*Proof.* To compare the two lengths set $Z=1+T$. Track powers of $Z$
in the explicit bounds of §5, with launch constants fixed. The inertia
floor is $Omega(Z^(-4))$ by #src("SpatialHorizonFloor"): the only
growing denominator is the square of a quadratic. Thus its perimeter
margin $mu$ is bounded above and $mu^(-1)=O(Z^2)$.

The quantity `cap` in #src("SpatialVariance") is affine in $mu$.
The entry bound is $sqrt(frac(op("cap"),mu))=O(Z)$, so the spectator
bound in #src("SpatialMomentum") is $O(Z^5)$ by the additional
$O(T/mu^2)$ term. The allowance of #src("SpatialGrowth") and
hence the slope $B$ of #src("SpatialCeiling") are $O(Z^10)$.
The phase size squared is bounded by the maximum of its initial
value and $B(C+B T)$ for fixed $C$, hence by $O(Z^21)$.
So the height floor $h_0$ is $Omega(Z^(-21/2))$ and the protection
floor, using $min(h_0,8 mu h_0^3)$ in both directions, is
$Omega(Z^(-34))$. Take $b$ within a factor two below that floor.

The meter strength is proportional to $b^5$, radius comparable
to $b^5$ and gain proportional to $b^13$ for $0<b<=1$, with
constants depending on the launch. Thus §5 permits a dyadic
$U=O(Z b^(-23))$ by the formula for reach. Choose the mesh comparable
to $b^3$ at fixed tolerance. The gap $Gamma$ is then comparable to
$b^28$. Taking $d$ comparable to $b^29/Z$ with a small enough factor
satisfies both strict margins. Dyadics within fixed factors can be
chosen by rounding positive bounds down to powers of two with slack.

Every midpoint is at least $(y_*-a/2)/2$ since the upper endpoint
is at least $y_*-a/2$. The returned point is at least $y_*-a$.
So all levels in §4 for large $T$ satisfy
$ 4 log_2 Z-O(1)<= log_2(2+j) <= 783 log_2 Z+O(1). $
The required prefix precision is at most
$log_2(1/d)+O(1)<=987 log_2 Z+O(1)$, eventually less than $p(j)$.
If a requested precision exceeds the schedule, use ordinary local flow
evaluation instead. For a fixed launch this fallback occurs at only
finitely many dates; it stores no future answers.

*Question.* Does every such rational launch admit that prefix algorithm?
A varying-input lower bound does not decide this. The argument uses
fixed output accuracy; it does not recover arbitrary precision for free.

#set text(size: 9.5pt)
*Scope.* #link(proof+"ThreeBody/PrefixInverse.lean")[Lean] checks the
ray and integrated majorants, projection and noisy iteration;
#link(proof+"foundation/PrefixClock.lean")[the bridge] checks the
rational clock search under the stated margins. Transfer, bit costs
and hardness are paper arguments. Compare
#link("https://algo.inria.fr/flajolet/Publications/FlOd90b.pdf")[Flajolet–Odlyzko, Thm 1],
#link("https://arxiv.org/abs/1802.07942")[Johansson] and
#link(pin+"docs/drafts/fixed_orbit.md")[draft AJ] (a computable real
velocity). See the #link(proof+"PRIOR_WORK.md")[source comparison].
