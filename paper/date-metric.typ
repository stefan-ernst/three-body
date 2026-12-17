#let title = [Checking a date without finding the normal frequencies]
#let prev = "https://github.com/stefan-ernst/three-body/blob/0bcaabf624acfc8b0a8c9f17d31023e48257b330/"
#let torus = link(prev+"paper/pinned-torus.pdf")[Pinned torus]
#let rows = link(prev+"paper/launch-rows.pdf")[Launch relations]
#let tubes = link(prev+"paper/restart-tube.pdf")[Restartable tubes]
#let ink = rgb("#14273b")
#let accent = rgb("#12625d")
#let muted = rgb("#596a76")
#set document(title: title, date: datetime(year: 2026, month: 12, day: 17))
#set page(paper: "a4", margin: (x: 23mm, top: 23mm, bottom: 22mm),
  header: context {
    set text(size: 8.5pt, fill: muted)
    [DIRECT THREE-BODY PREDICTION #h(1fr) DATE METRIC  ·  VERSION 1]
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

= An oscillatory alternative to the unstable pair

Fix positive rational masses and rational spatial positions and
velocities with distinct positions, gravitational constant one.
Use twelve centered canonical coordinates; restore free drift exactly.
Suppose the centered launch $x_0$ lies on an ordinary analytic immersed
torus $K$ of period $2pi$ in each of $d$ angles, with
$ K(0)=x_0, quad D K=f(K), quad D=omega dot partial_theta. $
Here $f$ is the Newtonian field. Require
$Delta_n=min_(0<norm(k)_infinity<=2n) abs(k dot omega)>0$ for integer
modes and $log^+ (1/Delta_n)=o(n)$. Use any finite list of exact
launch identities as in §2, possibly empty. Let $V$ be the kernel of
their physical gradients along $K$. Assume the variational propagator
on $V$ is bounded by $C(1+abs(t))^b$ uniformly in real phase and
both time directions.

#note[
*Conditional state theorem for review.* For signed rational date $T$
and absolute target $2^(-p)$, one search on these inputs certifies
all 18 coordinates in bit work polynomial in $m=2+p+"bits"(T)$ for
this fixed launch, given the following additional *property*:

– The same propagator has the finite complex bounds of §4; *or*

– The metric rows of §5 have the stated separation from zero.

Neither property, the identities, nor any torus data or constants
are supplied to the search. The finite acceptance test is sound
without any torus hypothesis. No physical trajectory samples enter.
]

The second property holds, for instance, when an analytic invariant
flag has isometric quotients (§7). The first allows quantitative
changes of basis growing with the requested date (§8). One need not
compute the changes, a normal basis, or the rotation numbers. With
nonzero centered spin the result also yields the 26 prefix entries
of #link(prev+"research/R6.md")[R6] to arbitrary precision (§9).

The question left open is whether the real polynomial bound alone
suffices. This concerns the directions *after* exact identities.
A genuine expanding pair there violates even the real hypothesis.
The #link(prev+"paper/euler-check.pdf")[Euler comparison] illustrates
the difference between a growing and a rotating pair; its finite
measurements are not assumptions in this argument.

#pagebreak()
= Move the uncontrolled directions into the forcing

Use the reciprocal edge length graph $j$ and polynomial lifted
derivation of #rows §2. Enumerate finite real algebraic polynomial
lists $g,U$ satisfying $g(j(x_0))=0$ and $cal(D)g=U g$, checked
exactly. Put $h=g compose j$, $G=h'(K)$ and $A=f'(K)$. Along the
true trajectory $h=0$ by linear uniqueness, and on the torus by
density. For negative dates reverse field and frequency together.
Then $D G+G A=U(j(K))G$ with the corresponding sign on $U$.
Thus $V=ker G$ is invariant and has constant dimension: every dense
line meets the open maximum rank locus. The tangent $L=partial_theta K$
lies in $V$.

For an integer $kappa>=0$ set
$ B=A-kappa G^top G. $
On $V$ this changes nothing. For all sufficiently large fixed $kappa$
the full $B$-propagator has polynomial growth in *forward* time.
Indeed let $Q$ project orthogonally onto $V^perp$, $Pi=1-Q$. These
projections are analytic by constant rank. For $dot(u)=B u$ the
component $w=Q u$ solves
$ dot(w)=(D Q+Q B)w, $
since the operator kills $V$ by invariance. On the range of $Q$,
$norm(G w)>=c norm(w)$ for some $c>0$, unless this range is zero.
As $Q(D Q)Q=0$, choosing $kappa c^2>norm(A)_infinity+1$ gives
uniform exponential decay of $w$. Meanwhile $Pi u$ follows the
original equation on $V$ forced by $(D Pi+Pi B)w$ in $V$.
Variation of constants proves the claim. On a sufficiently narrow
complex strip the complement still decays: its generator on unit
vectors of the continued range has strictly negative Hermitian real
part by continuity and compactness. Continue the real formulas by
transpose, not conjugate transpose. The same convolution therefore
preserves §4's finite bounds after narrowing the strip.

*Finding the torus.* For a width-$n$ variation $H_0$ and frequency
change $v$ put $u=H_0+t L v$ on the frequency line. Then
$ dot(u)=B u+(D-A)H_0+L v+kappa G^top G H_0. $
The last term is controlled by the identity residual. On the proof
interval of length $ell=max(1,C_0(2n+1)^d/Delta_n)$ this costs a
polynomial in $ell$, hence $exp(o(n))$. The degree-one Gram bound
of #torus §3 and tail absorption of #rows §5 now give the pinned
left bound. Their rounded Newton search gives an exponentially
accurate branch from finite seeds. Only real growth was used.

*Diophantine refinement.* If $1/Delta_n$ grows polynomially, the
row condition of §5 alone suffices, without the real growth assumption.
Indeed $I<=P<=exp(op("poly")(m))I$ and $cal(L)P>=I$ imply
$norm(Psi(t))<=exp(op("poly")(m))$ through $2^m$ by differentiating
the discounted homogeneous energy. Here $Psi$ denotes the auxiliary
propagator. For the proof interval take $m=O(log(2+n))$ so this
loss is still $exp(o(n))$. Use the inequality search of §6. The
finite strip condition also gives the rows by truncation of §4's
finite integral, independently of the infinite-integral estimate.

#pagebreak()
= A finite test for any trial

Now $K,omega$ denote a finite Fourier trial and a rational frequency
vector. Use the same definitions of $A,G,B$ at this trial. Replace
$T$ by its magnitude after sign choice. Set $H=2^m$, $a=1/(2H)$.
Let $P$ be a symmetric real Fourier matrix, $M>=norm(P)_infinity$,
$J>=max(1,norm(B)_infinity)$. Check
$ P(0)>0, quad cal(L)P:=a P-D P-B^top P-P B >= 1/2 I $
in quadratic-form order, the second bound on the whole real torus.

*Why one positivity check suffices.* Along the trial line every
phase returns to zero at some later time by rationality. For a
nonzero homogeneous variation $dot(u)=B u$, the derivative of
$exp(-a t)u^top P u$ is at most $-exp(-a t)norm(u)^2/2$.
Pull back positivity from that later time. Minimize $v^top P v$
over the unit sphere and a period. At the minimum $mu>0$ we have
$P v=mu v$ and $v^top D P v=0$ by periodicity. Therefore
$ 1/2 <= (a+2J)mu, quad P >= c I " on the line", quad c=1/(2(a+2J)). $
No period is located or traversed.

Certify a collision-free radius-$r$ neighborhood of the trial image.
Bound the launch mismatch by $delta<r$, the field and identity
defects by $eta>=norm(D K-f(K))_infinity$, $gamma>=norm(h(K))_infinity$,
and half the second derivatives of both maps on the neighborhood by
$C$. Up to first exit the actual error $e=x-K$ satisfies
$ dot(e)=B e+b, quad norm(b)<=F=eta+C r^2+
 kappa norm(G)_infinity (gamma+C r^2). $
Indeed $h(x)=0$ bounds $G e$ by Taylor's formula. This is the only
price for the auxiliary damping. For $Y=e^top P e$ we obtain
$ dot(Y)<=a Y+2M r F, quad
  frac(d,dif t) ((1-a t)Y) <= 2M r F $
since $0<=a t<=1/2$ and $Y>=0$. Hence:

#note[
*Accept* if $2(M delta^2+2T M r F)<c r^2$. A first exit would
require $Y>=c r^2$. Compactness gives existence through the date.
Choose $r$ small enough for the output conversion, checking final
phase evaluation and rounding separately.
]

This proof uses a quadratic error, not an approximation of the true
principal matrix at all intervening times.

#pagebreak()
= A linear solve from finite strip control

Assume there are fixed $b,q>=1$, $C,c>0$ such that for all large
$m$ the true propagator on $V$ has norm at most $exp(C m^q)$
for $0<=t<=H^2$ at complex initial phases
$norm(Im theta)_infinity<c m^(-b)$, in either chosen direction.
This includes polynomial growth in a fixed strip. By §2 the
full auxiliary propagator $Psi(t,theta)$ has the same type of bound.

*Proof witness only.* At true coefficients form
$ P_*(theta)=integral_0^(H^2) exp(-a t) Psi(t,theta)^top Psi(t,theta) dif t. $
This is analytic on the indicated narrower strip with norm at most
$exp(O(m^q))$. On real phases its least eigenvalue is uniformly
positive by the first unit of time. Differentiating the shifted
integral by the cocycle law gives
$ cal(L)P_* = I-exp(-H/2) Psi(H^2)^top Psi(H^2). $
The boundary term is smaller than any inverse power of $H$. The
integral is never evaluated. Compare the adapted norms of
#link("https://arxiv.org/abs/1301.5464")[Bochi–Navas Thm 1.1] and
the stable integral of #link("https://arxiv.org/abs/1808.02691")[Giesl Thm 3.1].

*Conditioning.* For every differentiable periodic matrix $Z$,
integrating the derivative of $exp(-a t) Psi^top Z(theta+omega t) Psi$
to infinity proves
$ norm(Z)_infinity <= C_1 H^l norm(cal(L)Z)_infinity $
on real phases for fixed $l$: integrate the squared real polynomial
growth bound against the discount. For a width-$n$ box, modes of
$cal(L)Z$ beyond $2n$ cost at most $exp(-c_1 n)$ times coefficient
norm, since $B$ has a fixed strip. Thus when $n$ is sufficiently
large compared with $m$, these modes absorb. The rectangular system
retaining modes through $2n$ has inverse loss at most
$H^l op("poly")(n)$, also at exponentially close torus trials.

Solve $cal(L)P=I$ by rounded least squares in symmetric coefficients.
The width-$n$ truncation of $P_*$ has value and derivative tails
$exp(O(m^q)-Omega(n m^(-b)))$ by Fourier decay. With e.g.
$n$ of order $m^(b+q+2)$ it is a competitor of smaller residual
than any inverse power of $H$, even using the good trial. The left
bound gives closeness to that truncation. Thus positivity at zero
and the full residual test pass with slack for large $m$. Use
quadrature and rational normal equations as in #torus §4. Check the
full residual with absolute Fourier sums, including inverse-power
tails. Section 6 handles small inputs and gives a second search.

#pagebreak()
= A criterion that does not mention complex growth

Fix the true $B,a$ and let $p$ be the vector of independent real
Fourier coefficients of a symmetric width-$n$ matrix $P$. For every
real phase $theta$ and real unit vector $v$ take both rows mapping
$p$ to the scalars
$ v^top P(theta) v, quad v^top (cal(L)P)(theta) v. $
Identify each linear functional with its coefficient vector. Write
$cal(C)$ for their convex hull and $sigma(n,a)$ for its distance
to zero. The set is compact in dimension $s=O((2n+1)^d)$ by
Carathéodory's theorem. Angle order and basis normalization are
fixed; use one cosine and sine per pair of opposite nonzero modes.

#note[
*Row condition.* For some fixed damping integer as in §2 and
polynomial $q$, in each time direction and for all large $m$, there
is $n<=q(m)$ with $sigma(n,1/(2H))>=2^(-q(m))$.
]

Equivalently one can attain $P>=I$, $cal(L)P>=I$ with polynomial
width and polynomial *logarithm* of coefficient norm. Indeed a
budget $norm(p)<=R$ suffices exactly when $R sigma>=1$. Necessity
follows by pairing with a closest point $w$ of $cal(C)$.
Conversely $w dot x>=norm(w)^2$ for every row $x$ by minimality
on the segment to $x$. Use $p=w/norm(w)^2$. This proof also gives
a finite obstruction to a specified budget: at most $s+1$ rows
with a convex combination of norm below $1/R$. These are rows at
phases, not samples of the unknown motion in time.

The witness in §4 satisfies this condition after truncation and
constant rescaling. Here the right side need not approximate $I$;
it may be any sufficiently positive form. In particular, large
complex products need not obstruct this route. The row condition
refers only to the true system. Neither a closest point nor access
to exact phases of the unknown torus is given to the algorithm.

*Why degree and size are separate.* A continuous adapted norm may
be very distorted or may require high phase resolution. The discount
is exponentially small in the input length. Merely approximating a
continuous function to fixed accuracy does not control its derivative
or its error on this scale. The question is about the cost of some
sufficient form, not the smoothness of a particular chosen norm.

#pagebreak()
= How to find the coefficients and certify the cost

Use the true-system condition only to prove that one search succeeds.
Try growing budgets $N$ by doubling. Use metric width $N$, coefficient
box $2^N$ and a good torus checkpoint of width between $N^2$ and
$2N^2$. Pad smaller metric degrees by zeros. Use a branch with
$N$ a sufficiently large polynomial in $m$ exceeding $q(m)$ by
a large factor. Approximate the trial $B$ by a rational Fourier
polynomial $B_0$ to uniform error at most $2^(-3N)$, using the
binomial tails, algebraic coefficient bounds and convolutions of
#torus §6 and #rows §5. On the good branch the true-to-trial
error is exponentially small in $N^2$. Thus in the whole box the
operator error in $cal(L)P$, including the frequency error against
the true system, is $o(1)$. All form inequalities below are for
unit vectors and the trial frequency using $B_0$.

*Separation.* Aim to retain points with both types of row value
$>=2$. Accept a box point if all values are $>=1$. Otherwise
find a violated row to within value error $1/4$. Indeed substitute
sines and cosines by circle coordinates and quantify over those
circles and a unit sphere. Dimension is fixed. Degrees and coefficient
bit lengths are polynomial. Test for a value below one and bisect
the real coordinate cube, retaining a box with such a witness,
using #link("https://arxiv.org/abs/1409.1534")[Basu Thm 2.27].
Polynomially many bisections suffice: the logarithm of the gradient
bound on the cube is polynomial by monomial sums. Approximate the
row by a rational one uniformly over the coefficient box to the
stated tolerance. Its central cut separates the current point from
every retained point. A zero row normal with this gap rules out
the retained set. Check coefficient bounds first.

*Interior and cost.* The §5 witness scaled by four fits well inside
the box. The row norms are polynomial in $N$ on the good branch,
so a ball of radius at least $2^(-N^2)$ fits for large $N$. Apply
the rational rounded ellipsoid proof of
#link("https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/polynomial_collapse.md")[foundation BJ, separation and precision].
The logarithms of the outer and inner radii are polynomial. Reject
on cap or failed validation. Verify §3 independently, allowing for
the $B_0$ error. Take $r=2^(-4N)$ with $N>=m$; $M<=2^N op("poly")(N)$
and exponentially small defects in $N^2$ suffice. Interleave
descriptions and geometric stages as in #torus §5. Include a fixed
nonnegative padding of $m$ in each description. Some padding handles
all small inputs, since decreasing the discount preserves $a T<=1/2$.

#pagebreak()
= It suffices to control the residual bundle

The following tests are structural hypotheses for the cost proof;
the algorithm never has to recognize them. Write $Omega$ for the
canonical symplectic form and take
$ I=im L, quad J_0=V inter ker(L^top Omega), quad W=J_0 slash I. $
The tangent is isotropic by exactness and density. The invariant
flag $I subset.eq J_0 subset.eq V$ has constant ranks by transport
and density as in #rows §3. Its first and last quotient blocks are
isometric for analytic metrics: use coefficients in the frame $L$
on $I$ and the injective map given by $L^top Omega$ on $V slash J_0$.
The pairing is conserved. The inverse on the image is uniformly
bounded, and these statements continue on a narrower complex strip
as bounded transport identities. In analytic orthogonal lifts of
this flag, the off-diagonal infinitesimal couplings are bounded.
Successive variation of constants costs only a fixed polynomial
in elapsed time. Therefore §1's real and §4's complex bounds need
only be assumed on $W$. This allows shears and nontrivial bundles.

*Another sufficient case.* Suppose $W$ itself has a finite invariant
analytic flag with analytic positive metrics preserved on each
quotient. Then real growth is polynomial by the same triangular
argument. The row condition holds even without estimating complex
growth of the isometries. Refine the flag in $V$, and append the
complement from §2 as last quotient, using its contracting Euclidean
norm. Choose fixed analytic orthogonal lifts to express a vector
in components $u_i$, indexed from zero. Write $g_i$ for the metric
on each quotient. Use
$ P[u]=sum_i R^(2i) g_i[u_i], quad R=C_0/a. $
Along homogeneous $B$-variations diagonal contributions to the
derivative are nonpositive. Contributions from $u_j$ into $u_i$
for $j>i$ are bounded by a fixed constant times
$R^(i-j) (R^i norm(u_i)) (R^j norm(u_j))$.
The derivatives of the chosen lifts are included in these couplings.
Thus $D P+B^top P+P B <= (a/2) P$ for $C_0$ sufficiently large.
Rescale by a fixed multiple of $1/a$ to have both lower bounds of
§5 with slack. The coefficients come from a fixed finite collection
of analytic functions with polynomial-in-$H$ weights. Truncation
at width $O(m)$ preserves the inequalities. There is no division by
a normal rotation angle, even if it is exactly resonant.

*Real-only subcase.* Under §1 the same conclusion holds for a flag
with analytic conformal quotient metrics, including line bundles.
Indeed if the squared norm has logarithmic rate $b(theta)$, its mean
is zero by polynomial bounds in both directions and density with
uniform averaging. Solve $D u=b$ by Fourier division on a smaller
strip using $Delta_n$. Multiplying by $exp(-u)$ makes the metric
invariant. Thus a rank-two $W$ with an analytic invariant line
needs no strip estimate on its propagator.

#pagebreak()
= A two-dimensional test across resonance scales

Here is a second route, which need not produce a limiting frame.
Suppose $W$ has rank two. Cut the phase flow at one coordinate
modulo $2pi$, with positive angular velocity after orientation choice.
In a fixed analytic frame on this section suppose the return is an
$op("SL")(2,RR)$ cocycle $F$ over translation by $alpha$. Assume
there are no $c>0$, $rho>1$ with the operator norm of every real
$l$-step product at least $c rho^l$ for every $l>=1$.
Impose these quantitative estimates
on a common complex strip: for increasing unbounded scales $n_j$,
$ C_j(theta+alpha)^(-1) F(theta) C_j(theta)=A_j+E_j(theta), $
$ norm(C_j^(plus.minus 1))<=exp(C n_j), quad norm(A_j)<=C, quad
  norm(E_j)<=C exp(-c n_(j+1)), $
where $A_j$ are real constant determinant-one matrices and all
changes of basis are real on real phases. Projective
changes are allowed by passing to a double cover. Compare
#link("https://arxiv.org/abs/2407.05490v2")[Ge–You–Zhou, Props. 3.1–3.2 and 6.1]:
these are the types of estimates from the last and next resonance
in their quantitative regime. For example (3.6)–(3.7) and the
rotation factor give the first bound, (3.4) bounds the symmetric
part in their exponential coordinates, and (3.5) gives the last.
We assume the displayed estimates, not a general reduction theorem
for spatial motion.

*Product bound.* For a large integer $l$ choose $n_j<=C_1 log l
<n_(j+1)$ with $C_1$ large, so $epsilon=norm(E_j)<=l^(-6)$.
The spectral radius of $A_j$ is at most $1+C_2 sqrt(epsilon)$.
Indeed if the larger eigenvalue has modulus $1+g>1$, the two
real eigenlines have projection norms $O(1/g)$ by the spectral
projector formula and the uniform matrix bound. In unit eigenvectors
the perturbation is $O(epsilon/g)$. For $g^2$ larger than a fixed
multiple of $epsilon$, the cone $abs(y)<=abs(x)$ about the larger
axis is strictly preserved, with first coordinate expanding by
at least $1+g/2$, a contradiction.

For $k<=l$ triangularize the constant unitarily over $CC$. Summing
the off-diagonal geometric products gives $norm(A_j^k)<=C_3(1+l)$.
In the perturbed product recursion the sum of all forcing terms
is at most $C_3 l(1+l)epsilon$ times the maximum product norm through
$l$. Absorb. Undo the conjugacies at polynomial cost since
$n_j=O(log l)$. Inverses have the same norm by determinant one.
This proves polynomial growth even on the strip.

For a periodic orbit of any normal rank with unit-modulus multipliers
on $V$, Jordan powers and bounded single-period transport similarly
give §4. No period need be supplied.

#pagebreak()
= Returning from the section and the open question

*Complex phases of the flow.* The calculation on a section in §8
covers all real starting phases by bounded transit to the section.
For a small imaginary part of the initial angles, translate by a
complex time $tau$ making the chosen angle zero modulo $2pi$.
Its real part is bounded by a period of that coordinate, and its
imaginary part is uniformly small. The adjusted remaining angles
stay in the return strip after narrowing. Short variational
transports and their inverses along this translation are bounded
uniformly by analytic continuation on the compact real base.
The transport through real duration $t$ is the composition of this
short transport, the duration-$t$ transport starting at the section,
and the inverse short transport at the far end. This rectangle
identity follows from the cocycle identity continued in $tau$.
The middle factor uses whole returns and one bounded remainder.
Consequently the hypotheses of §4 follow. In particular a putative
failure of exact reducibility at a normal resonance need not obstruct
date certification.

*Readout.* The check controls the state on the whole closed interval
and retains the phase trial with a uniform field defect. The
edge-meter and Hopf-curvature calculations of #torus §§7–8 therefore
apply at nonzero centered spin exactly as in #rows §9. Increasing
the accuracy so that a fixed polynomial in the time horizon times
the tube width and defect is small costs only linearly many extra
bits. This gives the fixed-launch prefix assertion in §1. We make
no claim about large raw derivatives transverse to the identities.

#note[
*R14.* If only the real polynomial growth bound of §1 is known to
hold, must the row separation of §5 follow for some fixed damping
integer? A negative result for the test would require arbitrarily
small convex combinations at all polynomially affordable widths
along bad scales. A counterexample for abstract cocycles would
still need a Newtonian realization or a separate Newtonian argument.
]

In contrast, an expanding line inside $V$ rules out the real
hypothesis. #tubes §§5–9 explain why changing the shape of a
restartable tube alone is problematic for that case. The present
theorem does not select the hyperbolic search branch. No rational
higher-rank example is inferred. The Lean companion checks the
feedback estimate, quadratic derivative, backward sign transfer,
algebraic minimum bound, discounted estimate, first exit and
convex-hull budget equivalence. The full analytical and complexity
claims are paper arguments for review.
