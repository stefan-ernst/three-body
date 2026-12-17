#let title = [Short extensions with a fresh launch condition]
#let prev = "https://github.com/stefan-ernst/three-body/blob/f1c02293f69452c32497a2a89e8e0284afff8744/"
#let slice = link(prev+"paper/slice-blocks.pdf")[Rotation slice]
#let metric = link(prev+"paper/date-metric.pdf")[Date metric]
#let erd = link("https://arxiv.org/abs/1602.02315")[Erdélyi]
#let ink = rgb("#14273b")
#let accent = rgb("#12625d")
#let muted = rgb("#596a76")
#set document(title: title, date: datetime(year: 2026, month: 12, day: 17))
#set page(paper: "a4", margin: (x: 23mm, top: 23mm, bottom: 22mm),
  header: context {
    set text(size: 8.5pt, fill: muted)
    [DIRECT THREE-BODY PREDICTION #h(1fr) INTERVAL RESET  ·  VERSION 1]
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
#let note(body) = block(width: 100%, fill: rgb("#eef5f4"),
  stroke: (left: 2pt + accent), inset: 9pt, body)

#text(size: 18pt, weight: "bold")[#title]

= A rotating normal pair

Can we certify a date when the remaining two variations rotate,
without a fixed invariant real line? Even if rotation preserves
length, its angle can accumulate too quickly for existing complex
strip estimates on the transport. We will approximate the *state*
and certify a quadratic inequality, both on a finite time interval.

Take the spatial case of #slice §1. Fix positive rational masses,
distinct rational positions and rational velocities, gravitational
constant one. Assume the three labeled squared distances near launch
are positive real analytic functions on a three-torus evaluated at
$omega t$, with joint Fourier support spanning $RR^3$. Require
$k dot omega != 0$ for nonzero integer $k$, with no quantitative
lower bound. Let $W$ be the two-dimensional symplectic quotient
in §2 below.

#note[
*Certified result for review.* Suppose the transport on $W$ preserves
some real analytic positive definite metric over the phase torus.
There is a search from launch, signed rational $T$ and precision $p$
certifying all 18 coordinates within Euclidean error $2^(-p)$ in
bit work polynomial in $1+p+"bits"(T)$ for each such fixed launch.
Neither the metric, a choice of normal coordinates, the frequencies
nor any observations of the solution are inputs.
]

This includes analytic rotations of variable speed in an analytic
frame. We require neither reducibility to constant speed nor an
invariant real direction. We do not infer the hypothesis from
bounded transport. Section 10 gives a comparison where even an
exact isometry fails the earlier complex transport test.

*Separate recovery result.* Suppose only that forward transport
on $W$ has norm at most $C(1+t)^b$ uniformly over real phases.
Then polynomial search gives candidates with arbitrarily small
checked defects. One can select an eventually correct answer as
$p+"bits"(T)$ grows, without an effective threshold here. Sections
6–8 explain the additional finite certificate in the metric case.

The distinction matters. A small residual for a distant date does
not identify the launch trajectory without an error bound. Neither
result exhibits a rational launch with the stated torus. They are
conditional results for the fixed-launch problem.

#pagebreak()
= Which field is fitted?

Use #slice §§2–5. The squared distances continue through all real
time by analyticity, the compact positive range and energy. In
mass-normalized Jacobi columns $Z=(X,Y,P,Q)$ with axial row $z$
along the spin, keep the marker $Z(-z_2,z_1,z_4,-z_3)^top$ on
the positive first axis. Its transverse components are $x,y$.
Write $U$ for the axial generator and $f$ for the centered field
with three reciprocal lengths included. Adjoin $r=1/x$, set
$lambda=r d y(f)$, subtract $lambda U Z$ from the column rates
and differentiate $r$ by the reciprocal rule. Call this polynomial
field $F$. The standard rows $g$ are the reciprocal graph equations,
$r x-1$, $y$ and the three fixed spin conditions. Their derivatives
are polynomial combinations of the rows.

For sign $sigma$ fit the polynomial field
$ B=sigma F-kappa (d g)^top g $
with a fixed nonnegative integer $kappa$. The true solution $X_*$,
now denoting the whole lifted slice state, has launch $x_0$, stays
on $g=0$ and follows the same trajectory for every $kappa$. It is
an analytic immersion of a torus evaluated along a translation,
possibly after doubling the distance periods. The unrestricted
rotation will be restored by integrating $sigma lambda$.

In the physical slice let $V$ be the eight-dimensional symplectic
space of fixed momentum variations with $d y=0$. Its transport
preserves the restricted pairing. Let $I$ be the three-dimensional
isotropic space of phase tangents. The residual is
$ W=(V inter I^(perp Omega)) slash I. $
It suffices to assume forward polynomial growth there: reverse
growth follows by the symplectic adjoint. In the invariant flag
$I subset.eq V inter I^(perp Omega) subset.eq V$ the outside
quotients have analytic isometric metrics from the tangent frame
and the conserved pairings. Off-diagonal terms cost only polynomial
growth. Lift through the graph. The last quotient, transverse to
$ker d g$, is uniformly contracting in its projected Euclidean norm
for sufficiently large $kappa$ by #metric §2. Thus with
$A_*=B'(X_*)$ the true transport is bounded by $J=C(1+H)^b$
on every forward subinterval through $H$ (enlarge constants).

Use primitive angles on the embedded image. By uniqueness and density,
coincidences are translation symmetries, a finite subgroup by immersion
and compactness. Quotient by it and choose a lattice basis, as in
#link(prev+"research/R16a.md")[R16a §4]. Any preserved quotient metric
descends by averaging over the finite subgroup. Write
$X_*(t)=K(omega t)$ in these new angles, with the sign absorbed.

#pagebreak()
= A time basis that tolerates collisions of frequencies

Take the least $H=2^m>=max(2,abs(T))$ and put $M=2+"bits"(T)+p$,
$n=C M^3$, $epsilon=2^(-n)$, rounding up and allowing constant
padding. During a doubling from $L$ to $2L$ keep a dyadic vector
$nu$ with $norm(L(omega-nu))_infinity<=1/8$. Use real and imaginary
parts of
$ T_j(t/L-1) exp(i k dot nu t), quad
  norm(k)_infinity<=D, quad 0<=j<=D, quad D=C_1 n, $
where $T_j$ is Chebyshev. The smallest $L$ is fixed positive.
All dimensions and all constants are fixed on a successful branch.

*Competitor.* Truncate the Fourier series of $K$ at $D_0=C_2 n$.
For each retained mode replace $exp(i k dot (omega-nu)t)$ by its
Taylor polynomial through $D$, where $C_1$ is sufficiently large
relative to $C_2$. Its argument has size $O(D_0)$ on the double
interval. The factorial tail and analytic Fourier tail, also with
one physical time derivative, give a trial $X^*$ within $epsilon^4$
in $C^1$ on the whole interval. Each modulation polynomial is
bounded by two in real sup, hence its Chebyshev coefficients by
four by cosine orthogonality. The coefficient norm is polynomial
in $n$. The same construction applies to phase functions bounded
by a fixed power of $H$ on a fixed strip, paying that factor.

*Interval norm.* Write $|f|_2$ for RMS on the interval at issue.
For exponential polynomials with at most $k$ terms counted with
multiplicity (degree plus one at each carrier), #erd Thm 2.3 gives
$ norm(f)_infinity <= 2 k abs(f)_2. $
Indeed scale to the unit interval and apply the theorem first to
distinct pure frequencies. A degree-$j$ factor times an exponential
is a uniform limit of forward frequency differences using $j+1$
nodes, nested for all powers at a carrier. No such differences are
computed. Sum component squares for vectors and matrices.

*Short extension.* Suppose the sup on an old interval is $R$ and
on the enlarged interval $S$. If the added part is a fraction
$delta<=1/(8k^2)$ of the new length, then
#note[
$ S^2<=4 k^2(R^2+delta S^2), quad S<=3 k R. $
]
Compare #link("https://arxiv.org/abs/2607.10501v2")[Zhang Thm 1.1]
for sharp extrapolation over larger distances. Here a polynomial
number of short extensions per doubling suffices.

#pagebreak()
= Reset the error instead of multiplying extrapolation losses

Start at a small fixed dyadic $L_0$ with the launch Taylor series.
Analyticity on a disk of radius greater than $2L_0$ gives error
$<=epsilon$ through $L_0$ at degree $O(n)$. Polynomial recurrences
over the fixed algebraic field have polynomial bit cost: after
scaling the initial values and field to algebraic integers the
successive derivatives have log heights $O(j log(2+j))$ by the
polynomial Lie derivative, with factorial denominators.

Subdivide $[L,2L]$ equally into a power of two between
$8k^2$ and $16k^2$ pieces, with $k$ a polynomial upper bound on the total
multiplicity of a previous trial and a competitor. At each extension
the fitting interval starts at zero. Let $Z_0$ be the old trial,
continued by its formula. At a doubling boundary use the old formula
even with its previous basis. Apply §3 to $Z_0-X^*$, which permits
both sets of carriers, to obtain
$ s=norm(Z_0-X_*)_infinity<=3k(epsilon+epsilon^4)+epsilon^4 $
on the enlarged interval $[0,l]$.

*Fit the new state $Y$, not the coefficient change.* For coefficient
vector $c$ minimize the quadratic
$ norm(Y(0)-x_0)^2 + abs(R(Y))_2^2 + epsilon^6 norm(c)^2, $
$ R(Y)=Y'-B(Z_0)-B'(Z_0)(Y-Z_0). $
The competitor has objective at most $"poly"(n) epsilon^4$ by
Taylor's theorem on a fixed compact neighborhood. Section 5 allows
the same bound after rounding. Thus the initial error $d$ and
$r_0=norm(R(Y))_infinity$ are at most $"poly"(n)epsilon^2$ by §3:
fixed-degree polynomial products still have polynomial multiplicity.

*Reset.* Put $e=Y-X_*$ and $E=norm(e)_infinity$. Subtract the true
equation and use $A_*$ as generator. The forcing is
$ R(Y)+ B(Z_0)+B'(Z_0)(X_*-Z_0)-B(X_*)+(B'(Z_0)-A_*) e. $
Consequently for a fixed derivative bound $C_3$,
#note[
$ E<=J(d+H(r_0+C_3 s^2+C_3 s E))
    quad ==> quad E<= 2J(d+H(r_0+C_3 s^2)), $
]
where the second bound follows since $J H C_3 s<=1/2$
for large $M$. It is below $epsilon$. This reestablishes the
induction hypothesis at each step. The equation also bounds the
nonlinear residual by $"poly"(n)epsilon^2$ after increasing padding.

#pagebreak()
= Finite precision and finding the carriers

*Moments.* On $[0,l]$ rescale to $u=t/l$. Integrals of products
reduce to monomials times $exp(i q u)$ with rational $q$.
For $abs(q)<=1$ use the exponential Taylor series including $q=0$;
otherwise integrate by parts down to degree zero, reducing the
endpoint argument by binary range reduction. The latter recurrence
amplifies errors by at most factorial times a polynomial. The
frequency magnitudes, coefficient one-norms after affine changes
and all degrees have polynomial log heights or polynomial degree
respectively. Thus any polynomial number of absolute bits costs
polynomial work, independent of spacing.

*Ridge.* Approximate the symmetric objective matrix including its
linear and constant terms (adjoin a one) to operator error
$<=epsilon^12$ by rational moments. The coefficient block is then
$>=epsilon^6/2$ times identity. Solve exactly over the rationals.
The perturbed minimum is no larger than the perturbed competitor
cost. Since the original objective dominates $epsilon^6 norm(c)^2$,
absorb $epsilon^12(1+norm(c)^2)$ to obtain
$norm(c)<epsilon^(-2)$ and the claimed cost. Round to $epsilon^10$
per entry: the map from coefficients to launch and residual has
polynomial norm by the real basis bounds, $L>=L_0$, polynomial
Chebyshev derivative bounds and bounded $B'(Z_0)$. Hence §4 still
applies. Exact elimination costs polynomial bits by clearing
denominators and bounding minors. Reset denominators after every
fit. Large coefficients of nearly dependent modes are allowed.

*Retuning.* Since $K$ embeds a compact torus, fixed complex rational
polynomials $p_j$ in the state approximate its inverse characters
$exp(i theta_j)$ uniformly within $1/100$ by Stone–Weierstrass.
Enumerate them as finite strings, just like the coarse initial
$nu$, the dimension, cutoff constants and damping. At the computed
endpoint $Y(2L)$ take a dyadic approximation $y_j$ to
$ op("Im")(p_j(Y(2L)) exp(-2 i L nu_j)). $
For $x=2L(omega_j-nu_j)$ this is within $1/32$ of $sin x$ on
the good branch by fixed Lipschitz bounds and adequate rounding.
Since $abs(x)<=1/4$, $abs(x-y_j)<=1/8$. Replace $nu_j$ by
$nu_j+y_j/(2L)$, retaining the required bound. No observed orbit
data are used. Dovetail fixed descriptions with summable positive
shares of work, including padding for small inputs. A fixed successful
description has constant share; there are $O(m+1)$ doublings.

#pagebreak()
= What a finite check must add

*Recovery with real growth alone.* In a first algorithm stop at any
trial with initial error, $Y'-sigma F(Y)$ and $g(Y)$ in sup all
at most $2^(-M^2)$. Check the norms using §3 and rounded moments
with slack. These tests concern the original signed slice field
and the fixed standard rows, not the fitted damping. They pass on
a good branch by §4 since $g(X_*)=0$, $Y$ is within $epsilon$ and
the damping is fixed. Increase padding for small inputs.

For any passing trial, compare with the *true* damped equation for
one fixed good $kappa$, regardless of the trial's choice. Up to
unit error, the state stays in a fixed compact neighborhood, so its
damped defect is $O(2^(-M^2))$. Variation of constants at $A_*$
excludes first exit at radius $2^(-M^2/2)$ for all sufficiently
large $M$ since $J H=2^O(M)$. The integral readout of §9 then
gives eventual correctness, rounding the finite formula to an
additional $2^(-p-1)$ by its own coefficient heights. The unknown
threshold prevents using this as an unconditional certificate.
For the certified search
continue dovetailing until the following independent check passes.

*Finite test.* Use the actual trial's damped $B$ and set
$A=B'(Y)$, $a=1/(2H)$. On $[0,H]$ require a symmetric matrix $P$
such that
$ P>=1/2 I, quad D_P=a P-P'-A^top P-P A>=1/2 I. $
Certify $M_0>=norm(P)_infinity$, $d>=norm(Y(0)-x_0)$,
$eta>=norm(Y'-B(Y))_infinity$ and a half second derivative bound
$C_0$ for $B$ in the unit tube. Require $d<rho<=1$ and
#note[
$ 2(M_0 d^2+2H M_0 rho(eta+C_0 rho^2))<rho^2/2. $
]
Indeed the derivative of the error energy is bounded above by
$a$ times that energy plus $2 M_0 rho(eta+C_0 rho^2)$ until exit.
Multiply by $1-a t$ and integrate as in #metric §3. This excludes
exit, gives continuation, and the exact lift identities restore
the physical solution. This test assumes no torus, rotation metric
or stability estimate. There is no periodicity requirement on $P$.

#pagebreak()
= Two short squares from an analytic metric

We show that a short certificate exists on the good branch. First
work along the true solution with $A_*$ in the deficit. Use the
flag of §2 with orthogonal analytic lifts, indexed in order
$0,...,q$, the last block the damped complement. Write $p_j$ for
the projections, $g_j$ for the positive metrics, Euclidean on the
last block. Use $R=K_0/a$ and set
$ S=sum_j R^j p_j, quad G=⊕_j g_j, quad
  P_*=(C/a) S^top G S. $
Here $K_0,C$ are large fixed constants. In the scaled variable
$v=S u$ the diagonal evolution preserves the first $q$ metrics
and gives energy derivative $<=-2 norm(v_q)^2$ on the last.
The off-diagonal energy terms have coefficients $O(1/R)$:
each coupling from $j$ to $i<j$ costs $R^(i-j)$. These statements
include the derivatives of the moving projections; equivalently
differentiate $p_i u$ and use flag invariance. All unscaled
coefficients are bounded analytic on a fixed strip.

*Conditioning the deficit.* In $v$ coordinates the true deficit
divided by $C$ is $G$ plus a positive last block of order $1/a$
and off-diagonal terms of order $1/(a R)$. Let
$ E=I-p_q+sqrt(a) p_q. $
Thus $E^top S^(-top) D_(P_*) S^(-1) E/C$ is uniformly positive
and bounded for large fixed $K_0$. The inverse scale $S^(-1)$
has norm at most one on real phases. Subtracting $I$ from the
original deficit retains uniform positivity after normalization
for large fixed $C$. Likewise
$(a/C) S^(-top) (P_*-I) S^(-1)$ is uniformly positive.

Both normalized matrices are bounded analytic on a common fixed
strip: the cancellations continue by identity, and the only large
diagonal term has been scaled down. By narrowing, their principal
square roots are bounded analytic there, uniformly in $H$. Indeed
on the real torus divide by a fixed upper bound so the difference
from identity has norm strictly below one; Cauchy estimates retain
this on a smaller strip. Use the binomial series. Undo the scales
to get analytic factors
#note[
$ P_*-I=U^top U, quad D_(P_*)-I=V^top V, $
with norms at most a fixed power of $H$ on that strip. We used
no global basis for the rotating pair.
]

#pagebreak()
= Finding the squares without knowing the metric

Use the final epoch's time basis on $[0,H]$ at degree $C_4 n$
with sufficiently large fixed $C_4$. Let $Z(t)$ stack the real
basis functions times identity. Search for symmetric $P$ linear
in this basis and positive semidefinite constant matrices $Q_1,Q_2$.
Require small RMS of the two residuals
$ P-I-Z^top Q_1 Z, quad a P-P'-A^top P-P A-I-Z^top Q_2 Z. $
Count a polynomial upper bound $k$ on their multiplicities. An
RMS norm below $1/(4k)$ for each suffices by §3. This check uses
the actual time interval, not all possible independent phases.
Compare #link("https://arxiv.org/abs/1010.3013")[Tobenkin–Manchester–Tedrake]
on finite-time sums of squares.

*Interior.* By §3 approximate $P_*,U,V$ from §7 with one derivative
to error $epsilon^3$ using the computed $nu$ on the successful branch.
The factor coefficient matrices give the two Gram matrices.
Replacing $A_*$ by $A$ costs $O(epsilon)$ times a fixed power of
$H$. All coefficient sizes are bounded by $"poly"(n,H)$.
Use a rational box of radius $2^(C_5 M)$ in each coefficient for
large fixed $C_5$. The residuals are well below $1/(32k)$.
Adding a small inverse-polynomial multiple of identity to each
Gram matrix gives strict positivity with residuals below $1/(16k)$:
$norm(Z)$ grows only polynomially in $n$. The operator from entries
to residuals has polynomial norm on good branches by the bounds on
$Y,A$ and basis derivatives. Thus a ball of radius $2^(-"poly"(n))$
fits strictly inside the constraints with slack.

*Rational cuts.* Stack the residuals and let $D$ be the real positive
semidefinite matrix of their squared joint RMS in the augmented
unknowns $(1,c)$. Approximate by a rational symmetric matrix to
operator error $delta$ via §5 and add $delta I$. This gives a
positive semidefinite upper bound. Choose $delta$ so that the
excess on the whole box is below $(1/(32k))^2$. Require this upper
quadratic to be at most $(1/(5k))^2$. It still contains the interior
ball. Use its gradient for a violated cut, and exact rational
congruence elimination for a negative direction of either Gram
matrix. The resulting central cuts, box and inner radius give
polynomial bit work by the #link("https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/polynomial_collapse.md")[BJ rounded ellipsoid argument].
Cap each attempt and independently verify its rational output.

#pagebreak()
= Readout and the remaining question

*Closing the estimates.* The box in §8 gives a certified
$M_0<=2^O(M)$ by summing the absolute coefficients. The trial
state is bounded in RMS on the good branch, so §3 supplies a
polynomial sup bound there. Bound $C_0$ by absolute coefficients
of the derivative polynomial on this enlarged ball. The launch
and nonlinear defects pass checks at $epsilon^(1/2)$ with slack
by §§4–5, using the multiplicity factors, and the test in §6
passes at $rho<=epsilon^(1/4)$ chosen within a factor two.
This proves polynomial cost of the certified search with all fixed
parameters and padding enumerated. In particular it does not find
an asserted invariant torus and then trust its invariance.

*Physical output.* Evaluate $Y$ at $abs(T)$ and compute
$ sigma integral_0^abs(T) lambda(Y(t)) dif t $
by §5. The speed is a fixed polynomial on the lift, so the
number of frequencies with multiplicity and all log heights remain
polynomial. Account for the factor $H$ in converting normalized
moments to integrals. With trial bound $B_0$ and speed Lipschitz
bound $L_0$ in the tube, the rotated error in Jacobi coordinates
is at most $rho+B_0 H L_0 rho$ before evaluation errors. Certify
the requested tolerance including argument reduction, fixed
algebraic conversions, free center and final rounding. The search
does not evaluate the physical state at intermediate dates from
an oracle or march through successive periods. Its trial describes
the entire interval in compressed form.

*Scope.* The construction in §§3–5 needs only a compact analytic
embedded translation trajectory of a fixed polynomial field and
polynomial real variation growth. The certificate additionally
uses an analytic invariant flag with isometric quotients followed
by a strictly contracting block. The last block can be omitted.
No estimate on the complex growth of the normal transport occurs
in this argument: the square roots in §7 are of local matrices,
not of long products.

#note[
*R14d.* With only polynomial real growth on the spatial residual
pair, can one give a short independently checkable error certificate
along the time interval? The launch-pinned candidate now has a
polynomial construction even for arbitrarily close frequencies.
The open issue is a proof for that candidate at the specified date,
in particular when neither a real line nor a preserved analytic
metric is available.
]

The companion Lean results check individual inequalities, the
carrier update, linearized forcing and a change of generator in §10.
The interval inequality is external. The global analysis, search
and bit bounds are paper proofs for review.

#pagebreak()
= A rotation outside the earlier strip test

*One formulation covering both lines.* Suppose $W$ with uniform
real polynomial growth has a real analytic invariant complex line
in its complexification. The phases where it coincides with its
conjugate form a closed invariant set, hence are either all or none.
In the first case the line is the complexification of a real line
and #slice §5 applies. Otherwise write a local generator as $u+i v$.
On the real pair use
$ g(w)=frac(Omega(u,w)^2+Omega(v,w)^2,abs(Omega(u,v))). $
It is positive definite. A change of generator by $a+i b$ multiplies
both numerator and denominator by $a^2+b^2$, so the local metrics
glue. The same computation and symplectic transport give invariance.
This proves the signed state conclusion in the second case by §1.

*Why one cannot simply bound the complex transport.* Here is an
abstract analytic Hamiltonian example, not a Newtonian realization.
Take base $omega=(1,alpha,sqrt(3))$ in radians per time, with
$alpha=sum_(j>=1) 2^(-l_j)$, $l_1=3$, $l_(j+1)=2^(4 l_j)$.
Truncation at $j$ gives $p_j slash q_j$ with $q_j=2^(l_j)$.
For $k_j=(-p_j,q_j,0)$ and $n_j=norm(k_j)_1$,
$ 0<k_j dot omega<2q_j 2^(-q_j^4)<exp(-n_j^2) $
eventually. The Liouville number $alpha$ is transcendental.
For a canonical normal pair $w$ use the Hamiltonian
$ omega dot I + frac(1,2) a(theta) norm(w)^2, quad
  a(theta)=sqrt(2)+sum_j exp(-n_j) cos(k_j dot theta). $
At $I=w=0$ the normal flow rotates by the integral of $a$ up to
sign. No continuous invariant real line exists: its doubled angle
would be an integer winding plus a bounded periodic lift. Taking
time averages forces $plus.minus 2 sqrt(2)=k dot omega$, impossible.

Take $H=2^(n_j^2)$. The Fourier coefficient of the integrated angle
at $k_j$ has modulus at least $H exp(-n_j)/4$, since
$H abs(k_j dot omega)$ tends to zero. Shift the second angle by
$i eta$. By conjugacy of opposite Fourier coefficients on the real
torus, the imaginary part now has a coefficient of modulus at least
$H exp(-n_j) sinh(q_j eta)/4$. Its sup therefore exceeds every
polynomial in $log H$ for $eta=1/"poly"(log H)$ inside the strip.
The complex rotation norm is the exponential of the absolute
imaginary angle. This rules out the finite transport strip of
#link(prev+"research/R16a.md")[R16a §5] in general, even though the
real metric here is identity. It gives no prediction lower bound.
