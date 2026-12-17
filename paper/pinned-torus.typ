#let title = [Finding the frequencies through a specified launch]
#let pin = "https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/"
#let prev = "https://github.com/stefan-ernst/three-body/blob/1dbf63689df74fe9a395d4bd3065a8daa6aae505/"
#let ink = rgb("#14273b")
#let accent = rgb("#12625d")
#let muted = rgb("#596a76")
#set document(title: title, date: datetime(year: 2026, month: 12, day: 17))
#set page(paper: "a4", margin: (x: 23mm, top: 23mm, bottom: 22mm),
  header: context {
    set text(size: 8.5pt, fill: muted)
    [DIRECT THREE-BODY PREDICTION #h(1fr) PINNED TORUS  ·  VERSION 1]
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

#text(size: 19pt, weight: "bold")[#title]

= A conditional result for bounded motion

Fix positive rational masses and a rational spatial three-body launch,
with $G=1$. Remove center drift by canonical Jacobi coordinates, leaving
six degrees of freedom. Write $f$ for the resulting Hamiltonian field,
$x_0$ for the initial point, and $D_omega=omega dot partial_theta$ on
the $d$-torus of period $2pi$. The following are *mathematical hypotheses*
on this one launch, not objects supplied to the algorithm.

+ There is a real analytic immersion $K$ of the torus into ordinary
  phase space and a real vector $omega$ satisfying
  $ D_omega K=f(K), quad K(0)=x_0. $
  Thus the entire image is compact and separated from collisions.
+ For $N>=1$ put $Delta_N=min_(0<norm(k)_infinity<=2N) abs(k dot omega)$
  over integer vectors. Require $Delta_N>0$ and
  $log^+(1/Delta_N)=o(N)$. Diophantine frequencies suffice.
+ For $A(theta)=f'(K(theta))$, the principal fundamental matrix of
  $dot(P)=A(omega t)P$ is a finite sum $sum_(l=0)^b t^l P_l(omega t)$
  with analytic periodic coefficients. *At nonzero centered spin and
  $d=5$ this last condition follows automatically*, with $b=1$ (§2).

#note[
*Claim for review.* A single search, given just the launch, a signed
rational date $T$ of bit length $H$ and precision $p$, encloses the
physical state and any fixed finite order of launch derivatives to
absolute error $2^(-p)$ in bit work polynomial in $1+H+p$ for each
such fixed launch. Include mass derivatives at fixed canonical momenta.
With nonzero spin the same hypotheses give all 26 positive-sign prefix
entries of #link(prev+"research/R6.md")[R6] in polynomial work in
$p+log(2+j)$ (§§7–8). No sampling of the orbit is used.
]

We solve for coefficients on a compact phase space, not for a
time history. A finite residual check certifies the particular date;
it need not establish an exact torus. The constants can be enormous.
We neither exhibit a rational five-frequency example nor infer one
from positive measure. The theorem does not cover arbitrary bounded
or oscillatory motion. Section 9 shows why explicit derivatives are
too strong a requirement even for some periodic launches.

#pagebreak()
= Why five frequencies suffice for the frame

Write $Omega$ for the constant symplectic matrix of the centered
canonical variables, and $J$ for angular momentum. Conservation and
density make $J$ constant on the torus. Put $L=D K$. Differentiation
gives $D_omega L=A L$. Since $A^top Omega+Omega A=0$, the pullback
$L^top Omega L$ is constant. It vanishes: the canonical form is exact,
so integrals on the coordinate two-tori are zero.

Suppose $J!=0$. Choose two constant axes $a,b$ perpendicular to $J$
with $(a times b) dot J!=0$. Let $U$ be the two columns of infinitesimal
simultaneous rotation of $K$ around these axes. Equivariance and the
angular momentum brackets give
$ D_omega U=A U, quad L^top Omega U=0, quad
  U^top Omega U = C, $
where $C$ is constant skew with off-diagonal entry
$plus.minus(a times b) dot J$. Indeed the rotation generators have
Hamiltonians $a dot J,b dot J$, constant on the torus. Their mutual
bracket is the component along $a times b$. This is a symplectic plane,
not a pair of commuting moment directions.

The complement is symplectic of dimension ten. Thus $d<=5$, and
at equality $L$ is Lagrangian there. Choose analytic dual columns $N$
in this complement with $L^top Omega N=I$. For example start with
$Omega^top L(L^top L)^(-1)$ and subtract its projection
$U C^(-1) U^top Omega$ applied to it. The frame $F=(L,U,N)$ is
invertible everywhere. Differentiating its constant pairings with
$L,U$ gives
$ (D_omega-A)N=L B(theta) $
for analytic $B$: the difference is orthogonal in the symplectic form
to both $L$ and $U$, hence belongs to the span of $L$. In this frame
the linearized motion fixes the last two blocks, and the first block
has derivative $-B$ times the last.

Integrate $B$ by replacing its mean with $t$ times the mean and each
other exponential by $frac(exp(i k dot omega t)-1,i k dot omega)$.
Subexponential divisor loss preserves exponential Fourier decay on a
smaller strip. Multiplying by $F(omega t)$ and $F(0)^(-1)$ proves the
third hypothesis. In particular the propagator from $s$ to $t$ has
norm $O(1+abs(t-s))$ here. No inverse of the average shear occurs.

Compare #link("https://arxiv.org/abs/2304.10205")[Figueras–Haro,
Prop. 2.9] on automatic reducibility with commuting integrals and
#link("https://arxiv.org/abs/2403.10152")[their planar application,
§§2–3]. We use the triangular form for a cost estimate; we do not
deduce a torus by a fixed-frequency persistence theorem.

#pagebreak()
= A left bound, not an existence theorem

Use Fourier boxes $norm(k)_infinity<=N$ and Euclidean coefficient
norms, with normalized Haar measure. Set $D=partial_t+D_omega$.
For any fixed degree $m$, on polynomials $Z(t,theta)$ of degree at
most $m$ with coefficients in the box, we claim
$ norm(Z)_"coef" <= exp(o(N)) (norm((D-A) Z)_"coef"+norm(Z(0,0))). $
The residual uses *all* Fourier modes and all powers of time.

*Proof-only interval.* Write $n=(2N+1)^d$. For
$ell=max(1,C_m n/Delta_N)$ consider the mean square of
$Z(t,omega t)$ on $[0,ell]$. With $u=t/ell$, the diagonal block of
the Gram matrix on coefficients $ell^l Z_(l,k)$ is the positive
definite matrix $[1/(l+r+1)]_(0<=l,r<=m)$, by integrating a polynomial
square. Each off-block entry has modulus at most $2/(ell Delta_N)$
by integration by parts on $u^(l+r)$. Summing cross terms using
$2 a b<=a^2+b^2$ leaves at least half the smallest diagonal-block
eigenvalue for sufficiently large $C_m$. Thus the line sup controls
the coefficient norm, even without the factors $ell^l$.

Along this line use variation of constants. The principal matrix
and its inverse (its symplectic adjoint) are polynomially bounded in
$1+ell$. A box polynomial on this interval has sup at most
$sqrt(n)(m+1)(1+ell)^m$ times coefficient norm. For the residual
truncate at $2N$: the omitted product of $A$ with $Z$ costs at most
$exp(-c N)(1+ell)^m norm(Z)_"coef"$ in sup, after reducing $c>0$,
by analyticity of $A$. Since $log ell=o(N)$ this term absorbs. This
proves the claim even using just residual modes through $2N$.

*Unknown frequency.* The derivative of the two equations of §1 on
a box variation $H$ and constant frequency change $v$ is
$ ((D_omega-A)H+L v, H(0)). $
Apply the preceding bound to $H+t L_N v$, with $L_N$ the truncation
of $L$. Its residual agrees with the displayed first entry in degree
zero up to an exponentially small tail. Degree one is exponentially
small times $norm(v)$ since $(D_omega-A)L=0$. The degree-one
coefficient norm controls $norm(v)$ by immersion and uniform convergence.
Absorb the errors. Thus this *rectangular* derivative has least singular
value at least $exp(-o(N))$. The point equation removes the phase
kernel. No integration along the proof interval is performed.

#pagebreak()
= A search using only the launch

The exact torus and frequency are unknown. We give the details of why
one successful search branch has polynomial cost. These are not tests
for identifying that branch.

Let $z_N$ consist of the true box coefficients and frequency. Let
$G_N$ return the residual modes through $2N$ and the error at phase
zero. Real sine and cosine coordinates, or conjugate-symmetric complex
coordinates, give equivalent norms. There is $c>0$ such that
$ norm(G_N(z_N)) <= exp(-c N), quad
  sigma_"min"(G_N'(z_N)) >= exp(-o(N)). $
The same exponential tail bounds the omitted coefficients and their
first derivatives, reducing $c$ as needed. Indeed the derivative
changes from §3 by at most a polynomial times a Fourier tail. In a
sufficiently small inverse-polynomial ball the second derivative has
polynomial norm: box sup and differentiation cost only polynomial
factors, and the field is analytic on a fixed tube about the image.

Choose a sufficiently large starting cutoff $N_0$ and any dyadic seed
within $exp(-a N_0)$ of $z_(N_0)$ for some fixed $0<a<c/2$. Increase
cutoff to $M=floor(3N/2)$, padding by zero. Evaluate $G_M$ and its
derivative there and take one least-squares Newton correction. If
the previous error was at most $exp(-a N)$, initial error $e$ at
the new cutoff is at most $2 exp(-a N)$. The derivative still has the
left bound by perturbation. Taylor's theorem applied to the *true
truncation*, used as a competitor in least squares, gives new error
at most
$ exp(o(M)) (exp(-c M)+e^2+2^(-M^2)) <= exp(-a M). $
Indeed the difference of the minimizing step and the competitor maps
to at most twice the competitor residual. This reasoning needs no
surjectivity or compatible exact finite system.

Compute entries and round outputs to error $O(2^(-M^2))$ or smaller.
On the good branch the trials stay analytic on a fixed narrower strip:
the box perturbation times $exp(d M rho)$ is exponentially small for
small enough $rho>0$. Equispaced quadrature with $M^3$ nodes per
angle (enlarging $N_0$) suffices by summing exponentially small aliases.
This quadrature is only for generating candidates. Evaluate roots
and trigonometric values by range reduction and convergent series or
bisection, and solve the rounded rational normal equations exactly.
Minor bounds give polynomial bit lengths; rounding the answer prevents
cumulative denominator growth. Reject failed evaluations or rank loss.

#pagebreak()
= All fixed orders of variation

At fixed frequency use the polynomial-in-time ansatz of §3 for the
principal matrix and each higher launch derivative. These are the
actual derivatives of a finite-time flow; nearby launches need not lie
on any torus. Jacobi changes at both ends and the free center motion
are explicit functions of the masses and canonical data.

*Existence of the ansatz.* The equation at each order is
$ (D-A)Z=F, quad Z(0,0)=z, $
where $F$ uses field derivatives and lower orders only, including
explicit parameter derivatives for mass variations. At first order
the homogeneous columns start at identity. For a forcing polynomial
in $t$ with analytic periodic coefficients, multiply by the symplectic
adjoint of the principal matrix, integrate each power times each
exponential, and multiply back by the principal matrix. At nonzero
mode repeated integration by parts divides by $i k dot omega$ at
most a fixed number of times. The zero mode increases degree by one.
This gives the asserted form by induction. A degree $m$ forcing needs
at most $m+2b+1$ for the solution. The identities hold on the whole
product: a polynomial with continuous periodic coefficients vanishing
on $(t,omega t)$ has zero top coefficient by division by the highest
power and density on every tail; descend. In particular for the
principal matrix $P$, $P P^sharp=I$ there, where
$P^sharp=Omega^(-1) P^top Omega$.

*Computation.* At final cutoff $N$ use the §4 candidate in these
linear systems, retaining all time powers and residual frequencies
through $2N$. Solve in order by the same rounded least squares.
The true truncations have exponentially small residuals, even with
the computed lower orders inserted: a fixed number of products and
derivatives costs polynomial factors on boxes. Section 3 supplies an
$exp(o(N))$ left loss at each order, stable to exponentially small
changes of the entries. Induction therefore retains error $exp(-c' N)$
for some $c'>0$. As in §4 this also gives convergence on a narrower
strip, hence exponentially small *full* analytic residuals. There is
no interpolation of the orbit or differentiation of a discrete choice
of seed.

*Enumeration.* Interleave all finite descriptions (dimension, degree
bounds, starting cutoff and dyadic seed, and rational safety bounds
below), giving description number $i$ a share $2^(-i)$ for $i>=1$,
for example by the valuation of the step counter. Try the verifier at
successive cutoffs. Every object in a guessed seed must pass through
the independent check. Interleave the checks at successive cutoffs
too (one share $2^(-j)$ at stage $j>=1$, only logarithmically many
stages to the good cutoff). This prevents an undecided check blocking
refinement. The good seed index is launch-dependent, not date advice.

#pagebreak()
= Independent finite-date verification

Use $T>=0$, reversing time and the field if needed. Here $K,omega,P$
denote *candidates*, $A=f'(K)$, $Q=P^sharp$. Bound the phase-zero
error by $delta$, $norm(D_omega K-f(K))$ by $eta$, and on the entire
phase torus for $0<=t<=T$ require
$ norm(P),norm(Q)<=M, quad norm(I-P Q)<=1/2, quad norm(D Q+Q A)<=epsilon. $
Use Euclidean operator bounds. The last residual is the adjoint of
$D P-A P$. Check a positive gap on a tube of radius $r$ and let $C$
bound half the field second derivative there.

*Test.* Let $e$ be the actual state minus the candidate along the
frequency line. Until first exit $dot(e)=A e+b$ with
$norm(b)<=B=eta+C r^2$. Then
$ (Q e)'=(D Q+Q A)e+Q b, quad norm(e)<=2M norm(Q e). $
Thus the single strict test
$ 2M(M delta+T(epsilon r+M B)) < r $
excludes first exit by continuity. The safe tube also permits
continuation. For derivative columns use the same test with initial
and differential defects for that column. In $B$ include the change
of $A$ times the candidate column and the changes in the lower forcing,
bounded by interval derivative bounds times the already certified
errors. The coefficient of the new error from changing $A$ costs at
most $2 C r_"base" r_"new"$. This does not assume accurate derivatives
of the fitted frequencies.

*Computable bounds.* Certify gap and field bounds on a fixed rational
phase grid with derivative margins using Fourier absolute sums.
For each inverse power of squared distance choose a fixed upper
bound $U$ and verified positive lower bound $l$. Expand in
$1-D_i^2/U in [0,1-l/U]$ to order $N^2$ with the binomial tail bounded
by a polynomial times a geometric sequence. On a narrower complex
strip the ratio remains strictly below one on good trials. Bound
each resulting polynomial residual by summing absolute Fourier
coefficients, weighting $t^l$ by $(1+T)^l$; add the explicit uniform
remainder. Treat products by convolution *before* taking absolute values.
This uses polynomially many rational operations and bits at fixed
dimension. All tests work on wrong guesses too.

On good trials the defects are exponentially small in $N$ times
polynomials in $1+T$ and $N$, and $M$ and candidate sizes grow at
most polynomially in $1+T$. Take successively smaller positive rational
exponents $a_i$ and radii $2^(-floor(a_i N))$ in increasing derivative
order. For sufficiently large $N=O(1+H+p)$ the strict tests and final
interval readout pass, including rounding. Evaluate phases by ordinary
binary range reduction with $O(H)$ extra bits. This proves the state
and jet claim. The #link(prev+"research/R1.md")[R1] decoder on this
compact ordinary image has finite local branch covers and polynomial
intermediate sizes for fixed jet order; its denominators can be checked
as in #link(prev+"paper/capped-date.pdf")[Capped date §6].

#pagebreak()
= The regularized prefix: the meter

For nonzero centered spin we also want the specific lift in
#link(prev+"paper/prefix-state.pdf")[Prefix–state §§1–4]. By that
reduction it suffices to compute the packed state to arbitrary precision
at a binary dyadic scaled time $y>=0$. We show how to retain the
original chart without a global periodic choice of roots.

Let $D_i$ be edge lengths, $R=sum D_i$, $V=product D_i$ and $delta_0$
the launch width of that paper. With centered momenta $p_i$ the
gauge is $P_1=(D_2 p_2-D_3 p_1)/R$, $P_2=P_1-p_2$, $P_3=P_1+p_1$.
Here $P_i$ are edge momenta, unrelated to the variational matrix.
The squared raw size and rate are
$ S=sum_i D_i(1+4 norm(P_i)^2), quad
  dot(y)=(1+S+t^2)^(7/2)/(delta_0 R V). $
See #link(pin+"ThreeBody/SpaceClifford.lean")[`Lt_norm`],
#link(pin+"ThreeBody/SpaceSphereBound.lean")[`sizeSq_eq`] and
#link(prev+"paper/capped-date.pdf")[Capped date §7]. Neither depends
on a root phase. On a certified compact tube the rate is comparable
to $(1+t)^7$ and has spatial Lipschitz bound $C(1+t)^7$.
Thus using the candidate up to $T$ changes the integral by at most
$C(1+T)^8 r_"base"$.

On $[0,1]$ and each dyadic panel $[a,2a]$ (clip to the query), scale
time by $a$ on late panels and the rate by $a^7$. The remaining
fractional power has base $u^2+(1+S)/a^2$, $u=t/a$, uniformly
positive and bounded. Apply §6 binomial expansions in stages to get a
polynomial in $u$ with Fourier coefficient functions of phase. At each
stage include the previous uniform error using a derivative bound on
an enlarged interval. The number of stages is fixed. On the initial
panel retain the one in $1+S+t^2$. A polynomial number of terms gives
any required bits, including the $O(log(2+T))$ scale charge.

Integrate each monomial times $exp(i a k dot omega u)$ exactly up to
rounding: Taylor-expand the exponential for argument coefficient at
most one in modulus, otherwise integrate by parts down to degree zero.
The latter costs at most factorial growth times powers of two in
absolute errors, hence polynomial guard bits, including coefficient
heights. This rule needs no lower bound on a trial divisor.

Double then bisect physical dates using certified integrals. A positive
lower rate bound converts a small residual into a physical time error;
an upper bound prices the bisections. On good trials the endpoint
is $O(1+y)$ and only polynomially many bits and probes are needed.
Check the tube through the upper bracket. No node of a time quadrature
is a trajectory sample.

#pagebreak()
= The regularized prefix: the phase

For a candidate edge $x(theta)$ normalize to the sphere by $n=x/abs(x)$.
Use the Hopf projection of #link(pin+"ThreeBody/SpaceData.lean")[the pin]
on unit roots $u$, with circle generator $J u$ in its notation.
Horizontal transport is the kernel of $alpha=⟨J u,dif u⟩$:
the derivative along the base is $frac(1,2) L^*(u,dot(n))$ by
#link(prev+"foundation/EscapeLift.lean")[the lift identity] and the
Clifford relations. The phase relative to a local section changes by
minus its pulled-back $alpha$. The two-form $dif alpha$ descends:
it is invariant and annihilates the vertical field on tangent vectors.
Pull it back by $n$ to a periodic closed form $F$. Its entries can
be computed without choosing a global section by evaluating
$2 ⟨J v,w⟩$ on horizontal lifts of the two derivatives.
This is analytic, independent of the local root. Compare
#link("https://arxiv.org/abs/0907.2021")[Xiao–Chang–Niu §§I–II].

*Cover polygon.* Compare the straight segment to $z=omega T$ with
a path of whole coordinate periods, then a segment of bounded length
to $z$. Work in the cover; rounding to within one period suffices.
Each coordinate loop at a lattice point repeats the very same circle
transport, so compute it once and power its phase. Short transports
use ordinary analytic integration in a fixed number of charts:
choose caps by derivative bounds, use the normalized projection to
the Hopf line of a fixed reference vector with projection bounded
away from zero, and integrate the section connection. Equivalently
solve the bounded linear horizontal equation on the short segment.
The cost is polynomial by Taylor expansion on fixed small disks.

The relative phase is minus the integral of $F$ over the polygon
oriented with the straight side first, by Stokes on the contractible
cover. For its mean form use signed triangle areas. For each nonzero
Fourier mode a primitive is contraction of the coefficient with $k$
divided by $i norm(k)^2$, times the exponential, by closedness. Integrate
it on the finite list of sides as in §7. Get coefficients by periodic
quadrature with geometric alias and tail bounds: certify a complex
strip by bounding first derivatives of the box there by weighted
absolute sums, keeping each squared length away from zero. Local
sections on finitely many smaller boxes give uniform curvature bounds.
Include $O(log(2+T))$ guard bits for area, loop counts and lengths.

*Actual lift.* Start the candidate by a short connector from the
true launch direction. Close at the other end by another short connector.
The ruled strip of normalized linear interpolants between true and
candidate directions has area $O(T r_"base")$: transverse derivative
is $O(r_"base")$, longitudinal derivative bounded by the certified
field and defect. Thus bounded curvature and the two short endpoints
cost $O((1+T)r_"base")$ with computable constants. Restore lengths,
conjugates and packing. The same bounds pay for time uncertainty.
This proves the prefix claim without a triviality assumption on the bundle.

#pagebreak()
= A fixed rational obstruction to explicit jets

Give the outer bodies masses one and the middle body mass $3/4$.
Start at $(-1,0),(0,0),(1,0)$ with velocities their positive quarter
turns; set all third components to zero. The outer acceleration has
magnitude $3/4+1/4=1$ and the middle force vanishes. Thus this is
unit rotation forever, with gap at least one. At integer time $n$ its
state costs polynomial work in $p+log(2+n)$ by range reduction.

For the shape perturbation take equal outer displacements $z$ and
middle displacement $-8 z/3$ in rotating coordinates. The outer–outer
edge has zero variation. Along either unit edge the force derivative
is $I-3 e_1 e_1^top$ applied to the relative displacement. Hence
the rotating equation and characteristic determinant are
$ z''+2 J z'-z=lambda (3e_1 e_1^top-I)z, quad lambda=11/4, $
$ (s^2-1-2lambda)(s^2-1+lambda)+4s^2. $
Here $J$ is the planar quarter turn. The middle equation follows
by momentum balance. See the end of
#link(pin+"docs/drafts/fast_forecast.md")[AA] and
#link("https://arxiv.org/abs/1510.06822")[Zhou–Long] on instability.
The determinant is negative at zero and positive for large $s$.
Choose a positive root and a nonzero real mode $(a,b) exp(s t)$.
This specifies one fixed launch tangent, converting velocities back
to inertial momenta.

For body zero at the left end the directional derivative of its first
Cartesian position is $exp(s t) x(t)$ with $x(t)=a cos t-b sin t$.
But
$ (a^2+b^2)sin^2 1=(x(t)sin 1)^2+(x(t)cos 1-x(t+1))^2. $
Consequently at one of $n,n+1$ a first partial derivative in the
original canonical coordinates has magnitude at least $c exp(s n)$
for a fixed $c>0$, by the one-norm of the launch tangent. Writing an
ordinary binary fixed-point approximation even to absolute error one
requires $Omega(n)$ bits on this subsequence.

#note[
The explicit raw #link(prev+"research/R1.md")[R1] jet cannot have
polynomial output cost in date length for every fixed rational launch.
This is not a lower bound for the state, a symbolic derivative, or
an algorithm contracting derivatives before expansion. The test in
§6 is a sufficient certificate, not an assertion that failure means
chaos. The missing general step is an efficient state calculation
when the full tangent information is too large.
]

The Lean companion checks the secular identity, Gram summation,
inverse estimate, adjoint cancellation, first-exit implication,
growing mode, two-date identity and §10 tag cancellation after
factorization. The analytic, geometric and bit arguments are
paper proofs for review.

#pagebreak()
= What can stay small instead?

On an arbitrary ordinary arc take the scalar $F$ of
#link(prev+"research/R1.md")[R1], the first position coordinate of
body zero at date $T$ as a function of the launch. Keep the *values*
of the following contractions, not their arrays of launch partials.

+ Use rotations and brackets with the Hamiltonian for $Q_0,P_0,g$,
  the position, momentum and acceleration of body zero. For each of
  three coordinate planes take R1's four moments $s_1,...,s_4$ and
  $c_0,c_1$, formed by brackets with components of $P_0$. Retain also
  the time brackets of these moments with the Hamiltonian.
+ At a mass tie take one additional complex number on a usable plane.
  In the local two-root reconstruction let $x$ denote a projected
  inverse displacement and $M$ its recovered mass. With the plane
  fixed take
  $ Z=partial_(m_1) sum_"both roots" (M-m_2)x quad "at" quad m_1=m_2. $
  This is a derivative of the *entire expression*, holding launch
  momenta fixed. In a neighborhood the sum equals $(m_1-m_2)x_1$,
  regardless of ordering. Hence $Z=x_1$ at the tie. Neither a mass
  derivative of a moving node nor a comparison of close masses is
  needed in the output. The tag distinguishes the two simple roots.

*Cost equivalence.* For a fixed launch write $D>=1$ for the maximum
of one, all endpoint distances and their reciprocals. The contraction
list has magnitude at most a polynomial in $D+1+abs(T)$. Indeed by
canonicity the moments are precisely sums of products of endpoint
inverse displacements and mass over distance, and the time brackets
differentiate these in physical time. Energy bounds speeds by
$O(1+sqrt(D))$, and center drift is linear. Conversely R1's determinant
has magnitude at least $m_1 m_2/(9 D^10)$ on some plane. Lower bounds
on each projected node, root separation and weight follow by its
factorization and the upper bounds. Thus simple-root recovery, time
differentiation of that recovery for velocities and matching the tag
all use $O(1+log D+log(2+abs(T)))$ guard bits at fixed launch. For
unequal masses their fixed separation also enters the constant.
Try planes and double precision until all intervals certify; $D$ need
not be supplied. Request the tag only after certifying the plane,
using a constant fraction of the best determinant. The reverse reduction
from a state uses the same size bounds and direct endpoint formulas.

This is an output interface and a reduction, not a way to compute
the contractions cheaply. Naive bracket evaluation can still expand
the derivatives of §9. A successful scalar construction must perform
the cancellations before paying for those entries.
