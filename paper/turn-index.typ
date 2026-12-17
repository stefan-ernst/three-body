#let title = [A single coefficient solve for an escaping binary]
#let repo = "https://github.com/stefan-ernst/three-body/blob/"
#let prev = repo + "2e08d2308abc954708f0c212d01b5e5573046d2a/"
#let pin = "https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/"
#let aa = link(pin+"docs/drafts/fast_forecast.md")[AA]
#let al = link(pin+"docs/drafts/intrinsic_length.md")[AL]
#let cap = link(prev+"paper/capped-date.pdf")[Capped date]
#let pre = link(prev+"paper/prefix-state.pdf")[Prefix–state]
#let ink = rgb("#14273b")
#let accent = rgb("#12625d")
#let muted = rgb("#596a76")
#set document(title: title, date: datetime(year: 2026, month: 12, day: 17))
#set page(paper: "a4", margin: (x: 23mm, top: 23mm, bottom: 22mm),
  header: context {
    set text(size: 8.5pt, fill: muted)
    [DIRECT THREE-BODY PREDICTION #h(1fr) TURN INDEX  ·  VERSION 1]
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

#text(size: 19pt, weight: "bold")[#title]

= What the calculation bypasses

Two bodies stay together while the third escapes. The binary can make
exponentially many revolutions in the bit length of the requested date.
We solve for coefficients in the *integer turn index* simultaneously.
Only a partial turn is needed for the final readout. The main estimate
is on a full neighborhood of the turn map, not just on its true orbit.

#note[
*Claim for review.* Fix positive rational masses, $G=1$, rational
spatial positions and velocities and an ordinary future. Suppose one
distance is bounded above and the other two are comparable at late
times to $t^a$, $a=1$ or $2/3$. For rational $T>=0$ of bit length $H$
and absolute error $2^(-p)$:

- Positions cost polynomial bit work in $H+p+1$.
- The state and joint order-seven launch jet also cost polynomial
  work in $H+p+1$. Readout pays for the bits of the reciprocal inner
  gap at $T$. Sections 10–11 bound these by $O(1+H)$, removing the
  uniform clearance hypothesis of the #link(prev+"research/R7.md")[R7]
  extension.
- For nonzero centered spin, the 26 positive-prefix entries of
  #link(prev+"research/R6.md")[R6] at binary level $j$ cost polynomial
  work in $p+log(2+j)$, with no gap term.
]

The algorithm gets no separation, terminal orbit, start of escape or
phase information. The polynomials can depend on the fixed launch.
The jet uses initial canonical coordinates and one mass with the
others fixed. Differentiate at a fixed date, without imposing escape
on the neighboring launches. Time reversal covers the opposite ray
under the corresponding hypotheses for physical queries.

*Scope.* #aa (AA9–13) already compresses many turns by interpolating
the first cycles in a long step. #al (AL3) already gives a polynomial
position bound in these escape regimes. Here the differences are never
formed from sampled cycles. A global sum and projection replace the
chain of long steps. The certificate still encodes the history at
turns, including a finite initial part; it is not an endpoint-only
formula. Approximants with certified errors tending to zero specify
the exact answers. No claim of mathematical priority is made.

#pagebreak()
= A turn defined even before capture

Number the pair 1 and 2, $x=q_2-q_1$, $r=norm(x)$, $k=m_1+m_2$,
$mu=m_1 m_2/k$, and $y$ the vector from their center to body 3.
Let $f=dot.double(x)+k x/r^3$ and $A=dot.double(y)$. These exterior forces are
linear combinations of $d/(d dot d)^(3/2)$ with $d=y+c x$ for fixed
mass-dependent $c$. Set $h=mu(norm(dot(x))^2/2-k/r)$.

*Tail bounds.* $A=O(t^(-2a))$, so $dot(y)$ converges and is
$O(t^(a-1))$ (for $a=2/3$ the limit is zero; integrate from infinity).
By total energy, $h$ has a finite limit. It is strictly negative:
otherwise $(r^2)''=4h/mu+2k/r+2x dot f$ would eventually be bounded
below by a positive constant, contradicting boundedness.

Use the #link(pin+"ThreeBody/SpaceData.lean")[spatial Hopf convention]
$Q(u)=L(u)u$, $L=D Q/2$, $x=Q(u)$, $r=u dot u$, $frac(dif t,dif s)=r$.
With $w=L(u)^* dot(x)/2$, #aa (AA9) gives
$ u_s=w, quad w_s=h u/(2mu)+r L(u)^* f/2, quad
 h_s=2mu L(u)w dot f, $
$ y_s=r dot(y), quad (dot(y))_s=r A, quad 2 norm(w)^2=k+h r/mu. $
The equations follow by differentiating the horizontal lift using
#link(pin+"ThreeBody/SpaceClifford.lean")[`Lt_twice`] and `Lt_Q`.
Use an algebraic local section at launch, or the specified chart for R6.

Turn $n=1,2,...$ starts at stamp $t_n$, $t_1=0$. Hold $n$ fixed and
run $theta$ from zero to $2pi$ with
$ frac(dif theta,dif s)=Omega, quad
 Omega^2=(sqrt(h^2+n^(-2))-h)/(4mu). $
Always take the positive root, varying $h$ within the turn. On every
compact physical interval the rate $frac(dif theta,dif t)$ is bounded above
uniformly in $n$, since the orbit is ordinary. In the tail $Omega$
is bounded above and away from zero and $r$ is bounded above. Thus
every turn ends and $t_n$ tends to infinity.

The late turn duration is bounded above and away from zero. Indeed
$u,w$ and their phase derivatives are bounded; a limiting turn solves
the unforced oscillator with frequency one in $theta$. Its integral of
$r/Omega$ cannot vanish by the energy identity. Compactness gives
$1+t_n asymp n$. This uses no positive lower bound for $r$.

#pagebreak()
= An analytic increment of order $1/n$

Use the array
$ X_n=(u,w,h,Y,V,D), quad Y=y/n^a, quad V=n^(1-a) dot(y), quad D=t/n $
at the start of a turn, augmented by the constant masses. Set
$z=n^(-1/6)$. Within a turn use the same units:
$ Y_theta=z^6 V r/Omega, quad
 V_theta=z^(6(3a-1)) tilde(A) r/Omega, quad D_theta=z^6 r/Omega, $
where $tilde(A)=n^(2a) A$ uses exterior vectors $Y+c z^(6a) x$;
$f=z^(12a) tilde(f)$ likewise. At the end multiply $Y,V,D$ by
$(1+z^6)^(-a),(1+z^6)^(1-a),(1+z^6)^(-1)$ respectively.

The late start states have compact closure with $h<0$, $norm(Y)>0$,
$D>0$ bounded away from the respective boundaries. At $z=0$ the
exterior variables and energy are constant. Writing
$omega=sqrt(-h/(2mu))$, the inner solution is
$ (u cos theta+(w/omega) sin theta, w cos theta-omega u sin theta). $
This identity holds on a full complex neighborhood, without a physical
constraint on the arguments. By compactness, analytic dependence on
small complex disks covering the phase interval gives common tubes
and bounds. Use bilinear dots and the branches continued from positive
real radicands. The perturbations are divisible by $z^6$ there,
including the rate change, which starts at order twelve. Hence the
full turn has the form
$ F(z,X)=X+z^6 B(z,X), $
with $B$ bounded analytic on smaller tubes. The finitely many early
turns have their own neighborhoods with $z>0$ and the same quotient.
Any fixed number of derivatives is bounded after shrinking. The
additional coordinates for R6 satisfy this same conclusion (§7).

*Launch derivatives.* Through turn $N$ the product of Lipschitz bounds
is at most $product_(n<=N)(1+C/n)<=exp(C) N^C$. Thus an initial
complex launch ball of radius $c N^(-C)$ stays in the tubes, shrinking
$c$ to cover initialization. Scale formal launch increments by
$2^(-J)$ with $J=O(1+log N)$ large enough. Cauchy's estimate keeps all
nonconstant coefficients through degree seven arbitrarily small.
Evaluate the map in this fixed truncated polynomial algebra. Its
increment still factors as above on a fixed neighborhood of these
arrays: the coefficients are finite expressions in derivatives of
$B$. Below $X$ includes the scaled jet when required.

#pagebreak()
= Why a low-degree index polynomial exists

Use consecutive cells of integers in $[1,N]$. A cell starting at $m$
has length $max(1,floor(eta m))$, shortened at the end, for a small
fixed rational $eta>0$. There are $O(1+log N)$ cells. Take singleton
cells through the finite initial regime by decreasing $eta$.

*Approximation lemma.* On each cell the exact array has a polynomial
approximant of degree at most $d$ in $n-m$, with maximum error
$C 2^(-d)$. Constants are independent of $N$ and of the scaled jets.
On a nonsingleton cell adjoin $v=n/m$, initially one, and use the
autonomous analytic map
$ (v,X) mapsto (v+1/m, X+B(m^(-1/6)v^(-1/6),X)/(m v)). $
On a polydisk of fixed radius $rho$ about the initial arguments this
differs from the identity by at most $K/m$. Use the argument of
#aa (AA12–13): for a coordinate $g$ bounded by $M$, let $Delta g$
be its pullback minus itself. For $1<=l<eta m$, shrink the disk by
$rho/(2l)$ per difference. The line Cauchy estimate gives
$ norm(Delta^l g)_infinity <= M (4 K l/(rho m))^l $
on the half disk, provided $K eta<=rho/4$. For $0<=i<eta m$ the
finite Newton identity through $l=i$ is exact at the $i$th iterate.
Each weighted term is bounded by $M (4 exp(1) K eta/rho)^l$.
Make the base at most $1/2$ and sum the tail. Singleton cells are
exact. This proof uses true iterates only to establish an error bound.

*The equation actually solved.* For any trial array $P$ use
$ cal(V)(P)_n=X_1+sum_(1<=i<n) B(i^(-1/6),P_i)/i. $
The true array satisfies $X=cal(V)(X)$. Project each output cell
orthogonally in discrete mean square onto polynomials of degree at
most $min(d,"length"-1)$, writing $Pi$ for this operation. Iterate
from zero, always using only the *previous round* on the entire right
side. In particular the input to a cell is not obtained by evaluating
the preceding cell at its last turn. We specify the behavior outside
the analytic neighborhoods next. The projection introduces no loss in
cell RMS, even if the monomial basis is poorly conditioned.

#pagebreak()
= Construction versus independent verification

Use finitely many nested boxes for the input $(z,X)$, with the true
arguments in the innermost union, a middle box for evaluation and an
enlargement for derivative bounds. In a round use any applicable middle
box, or replace $B$ by zero outside. Denote this rule by $B_*$.
Then at the true arguments
$ norm(B_*(z,P)-B(z,X)) <= C norm(P-X). $
Indeed if close, a middle box applies and its enlargement contains
both points; if far, use the two absolute bounds divided by the margin.
The rule need not be Lipschitz between arbitrary trial arrays. Small
errors in $z$ are allowed by the margins and add a uniform arithmetic
error. Use Euclidean norms on real coefficient vectors.

Number cells $b=0,1,...$ and write $E=max_b A^(-b) e_b$ for the
weighted maximum of their RMS errors. Choose $C>=1$ also bounding
the local derivative in $X$, $A>=4C+1$, $C eta<=1/4$. Earlier cells
contribute pointwise at most
$ C sum_(i<b) e_i <= A^b E/4 $
by Cauchy–Schwarz and length divided by starting index at most one.
The unfinished current cell contributes at most $C eta A^b E$ (zero
for a singleton). Thus projection, the approximation lemma and
rounding give $E_"new"<=E/2+C' 2^(-d)+epsilon$. With $s$ desired bits
in maximum norm, the conversion costs at most $sqrt(N) A^("last")$.
Degree, rounds and local accuracy bits $O(s+1+log N)$ suffice, counting
the $1+log N$ factor for accumulated local errors.

#note[
*Acceptance without assuming the true tube.* Verify that the candidate
lies inside validated boxes with common margin $r_0$ in array space.
Bound the unprojected defect $norm(P_n-cal(V)(P)_n)<=e/2$ for every
integer index. Require $A^("last") e<=r_0$. Then
$norm(P_n-X_n)<=A^b e$ on cell $b$.
]

Induct on the integer index. At every earlier index the error lies
within the margin. The preceding two sum estimates now apply with
pointwise errors, giving $A^b e/2$ plus the defect. The validated
turns therefore exist from the actual seed. Conversely a sufficiently
accurate construction passes: its defect is bounded by the maximum
error times $1+C(1+log N)$. No estimate of the projection error needs
to be trusted by the checker.

#pagebreak()
= Finite operations on coefficients

*Box data.* Enumerate finite rational covers and strict tube proofs,
not a list of orbit points. Near zero use boxes centered at $z=0$;
else stay away from zero. Enclose the elementary field on complex
polydisks by rational interval bounds: denominators avoid zero and
radicands stay in the positive-real half-plane. For a phase disk of
radius $l$ require the field bound times $l$ inside the available
state margin and derivative bound times $l<1/2$. Picard then applies.
Cover a turn by finitely many such disks with centers along the real
phase axis, advancing at most half the radius. Enclose each next seed
by Taylor bounds. Strict tests exist by subdivision and shrinking the
initial boxes, using compactness of the limiting and early turns.
For $B$ at zero divide the Taylor series by $z^6$ using §3 and §7;
Cauchy on the larger disk bounds the quotient on smaller boxes.

On each middle box degree $O(q+1)$ per variable gives uniform error
$2^(-q)$ by Cauchy with fixed slack, including any required fixed
derivatives. To compute these polynomials, tensor-interpolate on equally
spaced rational grids in boxes sufficiently small relative to the
analytic radii. In one variable the absolute sum of Lagrange weights
is at most $(2 exp(1))^d$ by the factorial denominators. With fixed
dimension shrink the ratio enough that the tensor norm times the
Taylor tail still decays geometrically. Interpolate the displacement
divided by $z^6$ on grids avoiding zero (even number of nodes), with
only $O(log(q+2))$ extra bits there. Grid values are generic local
maps, independent of the orbit. For each, polynomialize reciprocals
and roots by differentiation and use time Taylor recurrence on the
fixed disks as in #aa after AA14. At order $d$ for dyadic data the
denominator divides $d!$ times a dyadic factor with $O(d+1)$ times
the data bits, by iterated polynomial Lie derivatives. Fixed many
recenterings with rounding cost polynomial work.

*Index arithmetic.* Approximate $n^(-1/6)$ and $1/n$ by binomial
series in $(n-m)/m$ on each cell, with dyadic constants and geometric
tails. Use polynomial sign tests to split the integer range by middle
box membership, with a fixed tie order. Isolate real roots of rational
univariate polynomials by standard polynomial-time isolation; test
neighboring integers exactly, treating zero polynomials separately.
There are polynomially many pieces. Substitution now gives polynomials
for the increments. Sum prefixes by binomial antidifferences, including
complete-piece totals. Compute Gram matrices and right sides by the
same power sums. For verification, test the squared defect polynomial
on integer pieces, reserving slack for the seed and map errors.
Check membership with the approximation error in $z$ included.

#pagebreak()
= The lifted chart and the second clock

This section is needed only for R6. Use the chart and meter of
#cap §7, cyclically reindexing so edge 12 is inner. Keep the original
clock constant and restore the original edge order. Transport the
outer Hopf roots divided by $n^(a/2)$. For scaled outer edge
$d=plus.minus Y+c n^(-a) x$ its scaled root $Z$ obeys
$ Z_theta=L(Z)^* d_theta/(2 norm(d)). $
This is #link(prev+"foundation/EscapeLift.lean")[`transport`].
Partial variation is $O(n^(-a))$, too large for §3 when $a=2/3$.
Freeze the linear operator on the right at phase zero. Its integral
against $d_theta$ is $O(1/n)$ because $Y$ changes by $O(1/n)$ and
$x$ returns to within $O(1/n)$. The discarded term is $O(n^(-2a))$,
and the final unit change costs $O(1/n)$. These estimates hold on the
complex tubes too: $x=Q(u)$ identically, even off the constraint set.

*Remove singular momenta first.* Write centered momenta
$p_1=c_1-s, p_2=c_2+s$ where $s=mu dot(x)$ and $c_i$ use the pair
center velocity. With outer lengths $l_2,l_3$, perimeter $R$, the
common gauge gives
$ P_1=s+B_0, quad B_0=(l_2 c_2-l_3 c_1-r s)/R, quad
 P_2=B_0-c_2, quad P_3=B_0+c_1. $
Use $r s=2mu L(u)w$ and inner lifted conjugate
$4mu w+2L(u)^* B_0$; outer conjugates are twice the corresponding
adjoints applied to $P_i$. These expressions extend analytically
without dividing by $r$. Scale lengths by $n^a$ in the quotient.

Let $S$ be the sum of squares of all raw roots and conjugates,
$H_0=(1+S+t^2)^(-1/2)$ and $lambda$ the positive scaled clock of
#pre, with $frac(dif lambda,dif t)=H_0^(-7)/(delta R r l_2 l_3)$.
Adjoin $W=lambda/n^(8-3a)$, updating its units at the end. Then
$ W_theta=((n H_0)^(-1))^7 /
 (n delta Omega (R/n^a)(l_2/n^a)(l_3/n^a)). $
The square of $(n H_0)^(-1)$ is $D^2+n^(-2)+S/n^2$; form it by
scaling every raw entry by $1/n$. Only nonnegative integer powers
of $z$ occur and the late radicand stays away from zero. Thus
$W_theta asymp 1/n$ on true late turns; summation in original units
gives $lambda_n asymp n^(8-3a)$. The partial meter and full increment
are regular even at vanishing inner gap. This proves the added
analytic divisibility in §3.

#pagebreak()
= Readout and bit accounting

*Finding the turn.* Double $N$ whenever a comparison at fixed absolute
accuracy fails to certify that the last stamp exceeds the target.
For either clock convert the certified stamp polynomials
back by $n$ or $n^(8-3a)$, both integer powers. Find an index bracketing
the target by univariate signs on these polynomials and their shifts.
Use overlapping tests: if a boundary is indistinguishable, use a small
extension of a neighboring turn. A fixed phase extension on each end
exists by the same tube argument; it advances either clock by at least
a fixed positive amount on the true turns. For physical time this
follows from the oscillator limit on any fixed short interval (§2);
for the meter use §7. Verify the bracket with strict interval bounds
on the selected extension. The extension uses that turn's own rate.
Overlaps agree in physical variables and transported charts by uniqueness.

For physical time, any short phase interval of length $l$ advances
time by at least $c l^3$ uniformly: at its midpoint either $u$ stays
away from zero locally or a component of $u_theta$ stays bounded away
from zero by §2 and bounded second derivatives. Integrate its square
as in #aa after AA9. Bisect the partial phase, increasing arithmetic
precision on overlaps. For instance to certify phase width $d$ use
stamp error below $c d^3/8$; an undecided midpoint is within $d$.
Constants can be checked on smaller boxes by the same derivative and
energy bounds. Equivalently verify a short bracket by testing slightly
separated points. Thus position readout costs $O(p+1+log N)$ bits
before fixed factors. For R6 use the strictly positive meter rate;
read the raw entries divided by $n$, normalize and apply #pre §4.
The stamp size and Lipschitz losses are polynomial in $N$, so only
$O(p+1+log N)$ bits are needed, and $log N=O(log(2+j))$ for the
deep query at $lambda=(j+1) log(2)/2$. For $j<2(p+12)$ use the
direct blocks of #pre §4 instead.

*Fixed-date jet.* Write $g=max(0,ceil(log_2(1/r(T))))$.
Retain the selected integer and differentiate the
partial turn, solving the time equation degree by degree. Its linear
divisor is $r(T)/Omega$. The velocity uses $2 L(u)w/r(T)$.
Refine until the endpoint gap has a certified positive lower bound
within a fixed factor. Undo the jet scale at cost $7J$ bits plus fixed
factorials. Through fixed order all operations and sensitivities are
bounded by fixed powers of $N+2^g+1$ by the tube bounds and these
divisors. Restore the affine center. The scalar-only decoder of
#cap §6 has the same bit charge: all final distances lie between
$c 2^(-g)$ and $C N$; use those bounds in its determinant argument.
One differentiates the analytic branch, never a rounded index choice.

#pagebreak()
= Uniform procedure, fixed-launch guarantee

*Arithmetic size.* For fixed boxes, a round of §6 uses polynomial
degree and polynomial coefficient lengths in $q+d+log(2+N)$ starting
with rounded coefficients. Integer power sums to degree $l$ have
$O((l+1)log(2+N))$ bits. The discrete Gram matrix is nonsingular by
the cell degree cap. Rational elimination has polynomial bit cost
by the determinant bound after clearing denominators. Round output
coefficients afresh in the basis $((n-m)/m)^i$ to $q+O(log(d+2))$
bits after the point. Their integer parts are polynomial in bit
length as well: the projected inputs are bounded by a constant
times $1+log N$ and the Gram inverse has polynomial bit length.
This prevents degree or denominator growth across rounds. The same
counts apply to checking, storage and the constant-dimensional jet.

*No asymptotic data as advice.* Run a countable list of finite
strategies with geometric shares of bit work, including all choices
of pair, exponent, nested rational box lists and tube witnesses,
integer upper bounds, small rational margins and cell fractions.
A fixed strategy has constant scheduling overhead depending on its
index. Use increasing integer multiples of $1+ceil(log_2(2+N))$ for
$J$ across strategies. Within a strategy double horizons, taking
stamp errors smaller than its proposed overlap margin, then increase
working bits geometrically for readout. Try bounds for degree, rounds
and map precision proportional to working bits plus $1+log N$ with
fixed multipliers from the strategy. Require §5's check, including
the true algebraic seed, and verified readout intervals of the
requested widths. Failed strategies cannot authorize an answer.
Compactness and the strict estimates give one fixed strategy that
succeeds for every horizon with the stated bit costs. For physical
dates $log N=O(1+H)$. The gap charge is determined by refinement,
not given as input.

*What remains.* #link(prev+"research/R7.md")[R7]'s separated escaping
pair now has a coefficient certificate on paper. In combination with
#cap, R6 remains open for bounded and oscillatory motion. No small
complex increment is proved for repeated returns to comparable
distances. A compressed history is still a history. The method does
not establish endpoint-only evaluation, uniform polynomial complexity
over rational launches, or a lower bound excluding other methods.

*Formal scope.* `ThreeBody.TurnIndex` checks the geometric sum and
weighted error budgets, iteration estimate, prefix residual implication
and momentum cancellation, plus the inverse-cube factorization in
§11. The analytic maps, estimates and bit costs are paper arguments.

#pagebreak()
= Lower bounds on actual separation

*Linear escape.* For $a=1$, the pin's
#link(pin+"docs/LongRange.md")[long-range results] imply
$r(t)>=c(1+t)^(-8)$ on every ordinary future of §1. Here are the
implications, with the escaper first in the pin. A limiting nonzero
inner angular momentum gives positive clearance by energy. In the
radial case take the limiting frame. Oblique escape gives a positive
fourth-power lower limit by
#link(pin+"ThreeBody/SpaceFlyoutCoulombPeriapsis.lean")[`periapsis`].
Otherwise #link(pin+"ThreeBody/SpaceFlyoutCoulombSixth.lean")[`Sixth`]
gives a positive sixth-power lower limit unless balanced. The balanced
parallel case is aligned. In the balanced perpendicular case
#link(pin+"ThreeBody/SpaceFlyoutCoulombEighth.lean")[`Frame.eighth`]
gives a positive eighth-power lower limit for unequal masses; equal
masses give alignment. Both alignments force arbitrarily late contacts
by #link(pin+"ThreeBody/SpaceFlyoutCoulombRecurrent.lean")[`Frame.recurring_iff`],
excluded here. All these lower bounds apply between minima as well.

*Slow escape.* For $a=2/3$ we claim $r(t)>=c(1+t)^(-10/3)$.
This part needs no rationality. Put $rho=norm(y)$, $e=y/rho$,
$v=dot(x)$, $J=x times v$, $K=y times dot(y)$,
$P=v times J-k x/r$. With outer reduced mass $nu$,
$ mu J+nu K="constant", quad dot(e)=(K times e)/rho^2, $
$ dot(J)=x times f, quad dot(P)=f times J+v times dot(J). $
We have $norm(f)<=C r/rho^3$ by exterior differentiation, and
$sqrt(r) norm(v)<=C$ by §2. Thus $J,P$ have limits with errors
$O(1/t)$. If $J_infinity!=0$ use $norm(J)^2<=C r$. Otherwise
$norm(P)^2=k^2+2h norm(J)^2/mu$ gives a unit $d=-P_infinity/k$ and
$ norm(x-r d)<=C sqrt(r)(norm(J)+norm(P+k d))<=C sqrt(r)/t. $
Since $K$ is bounded and $rho asymp t^(2/3)$, $e$ tends to a unit
$b$ and $K_infinity dot b=0$. Integrating the direction equation gives
$ e=b-I(t)(K_infinity times b)+O(t^(-2/3)), quad
 I(t)=integral_t^infinity rho^(-2) dif t asymp t^(-1/3). $
Indeed the first pass gives $e-b=O(t^(-1/3))$, sufficient in the
integrable remainder. Also for $l=2,3$,
$integral_t^(2t) r^l dif t>=c t$: integrating §2's identity for
$(r^2)''$ gives $integral_t^(2t) 1/r dif t<=C t$ since $x dot v$
is bounded. Use Jensen. No timing approximation enters this estimate.

#pagebreak()
= Slow escape: directions and symmetry

Put $alpha=m_1/k$, $beta=m_2/k$, $u_0=e dot x$. The exact torque is
$ dot(J)=m_3 (x times y)
 (norm(y-alpha x)^(-3)-norm(y+beta x)^(-3)). $
Divide the two exterior lengths in this order by $rho$ to get $l,L$.
Factor their inverse-cube difference using the difference of squares:
$ U=frac(rho^3,m_3) dot(J)=(x times e)
 (2u_0+frac((beta-alpha)r^2,rho)) frac(l^2+l L+L^2,(l+L)(l L)^3). $
The last factor tends to $3/2$. The following leading vectors have
fixed direction; all remainders are absolute and uniform on the tail.

- If $d dot b!=0$ and $d times b!=0$, then
  $U=3r^2(d dot b)(d times b)+o(1)$.
- Put $w=K_infinity times b$. For parallel directions and $w!=0$,
  $U=-3r^2 I(t)(d dot b)(d times w)+o(t^(-1/3))$.
  For perpendicular directions with $d dot w!=0$,
  $U=-3r^2 I(t)(d dot w)(d times b)+o(t^(-1/3))$.
- In the remaining perpendicular case $K_infinity$ is parallel to
  $d$ (possibly zero). Then $abs(d dot dot(e))<=C norm(J)/rho^2$,
  so $d dot e=O(t^(-4/3))$. Hence $u_0=O(1/t)$. For unequal masses,
  $U=-3(alpha-beta)r^3(d times b)/(2rho)+o(t^(-2/3))$.

Project onto the leading direction and integrate to infinity, using
$J_infinity=0$. For successive orders $s=0,1/3,2/3$ the main integral
is at least $c t^(-1-s)$ already on $[t,2t]$ by §10, of one sign
thereafter; the error integral is $o(t^(-1-s))$. Thus
$r>=c norm(J)^2>=c' t^(-2-2s)$.

*Remaining symmetries.* Take $D=norm(J)+norm(P+k d)+B$, where
$B=norm(e times d)$ in the parallel case ($K_infinity=0$), or
$B=abs(e dot d)$ in the equal-mass perpendicular case.
The corresponding vector or scalar inside $B$ has derivative bounded
by $C norm(J)/rho^2$. In the first case $norm(x times e)<=C sqrt(r) D$;
in the second $abs(u_0)<=C sqrt(r) D$ and equal masses make the exact
inverse-cube difference bounded by $C abs(u_0)/rho^4$.
Thus $norm(dot(J))<=C r^(3/2) D/rho^3$ in either case, and
$norm(dot(P))<=C D/rho^3$. Integration from infinity bounds the tail
supremum of $D$ by itself times $C t^(-1/3)$. Hence $J=0$ eventually.
Then $r''<=-k/r^2+C r/rho^3$ is eventually uniformly negative,
impossible on a positive bounded ray. This exhausts the cases.
Compact initial intervals supply the remaining constant. Neither
power bound needs to be known to the refinement algorithm.
