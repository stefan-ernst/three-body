#let title = [Two incompatible returns and a way to certify both]
#let prev = "https://github.com/stefan-ernst/three-body/blob/20ddb983692cc392e8715df287eb0f77e1e0ee51/"
#let metric = link(prev+"paper/date-metric.pdf")[Date metric]
#let torus = link(prev+"paper/pinned-torus.pdf")[Pinned torus]
#let rows = link(prev+"paper/launch-rows.pdf")[Launch relations]
#let koch = link("https://web.ma.utexas.edu/users/koch/papers/skewunivers/skewunivers4.pdf")[Koch]
#let ink = rgb("#14273b")
#let accent = rgb("#12625d")
#let muted = rgb("#596a76")
#set document(title: title, date: datetime(year: 2026, month: 12, day: 17))
#set page(paper: "a4", margin: (x: 23mm, top: 23mm, bottom: 22mm),
  header: context {
    set text(size: 8.5pt, fill: muted)
    [DIRECT THREE-BODY PREDICTION #h(1fr) RETURN BOXES  ·  VERSION 1]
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

= What changes for a specified launch?

An orbit can return near its starting phase after rotating one
variation into another. A different return can stretch the first
variation. A single smoothly varying quadratic form has to pay for
both effects at almost the same point. Instead, store the two
linear maps separately. In this paper the maps act on *errors*
about a trial torus; no positions of the sought orbit are sampled.

#note[
*Conditional Newtonian result (§§2–6).* Fix positive rational
masses and a rational spatial launch with distinct positions. Assume
the centered launch lies on an ordinary analytic immersed torus of
two independent frequencies. Let the ratio be of bounded type,
or satisfy the polynomial basis bound of §2. Assume uniform real
polynomial variational growth in both directions after exact launch
constraints as below. Then the R9–R14 search with the following
verifier gives all 18 coordinates at signed rational time $T$ to
absolute error $2^(-p)$ in polynomial bit work in
$m=2+p+"bits"(T)$ for this fixed launch. No complex growth hypothesis,
normal frequencies, metric, torus or bounds are supplied.
]

Use turns as angles. In twelve centered canonical coordinates write
$K(0)=x_0$, $D K=f(K)$, $D=omega dot partial_theta$, for the ordinary
Newtonian field with gravitational constant one. Restore center drift
exactly. As in #rows §§2–3 allow any finite algebraic polynomial
cofactor list on the reciprocal-distance graph, vanishing at launch,
including the empty list. Its physical functions $h$ satisfy
$h(K)=0$ by uniqueness and density. Put $G=h'(K)$,
$A=f'(K)$ and $V=ker G$. Assume transport on $V$ is bounded by
$C(1+abs(t))^b$ at every real phase. For either requested sign,
reverse field and frequency together if needed. By #metric §2,
$B=A-kappa G^top G$ for sufficiently large fixed integer $kappa$
has polynomial forward growth on the full space. Only this forward
bound is used for products. The same method works in higher dimension
with the extra hypothesis of §5.

*Limitation of the earlier method (§§7–9).* For an abstract analytic
trace-free two-dimensional variational equation on a bounded-type
two-torus, uniform polynomial growth need not imply any short
Fourier metric. We give a power-of-time lower bound using a
computer-assisted theorem of #koch. The section products of this
example meet the new bounds. Neither a Newtonian realization of the
obstruction nor a rational two-frequency Newtonian example is claimed.

#pagebreak()
= Geometry that can be checked using integers

Use a nonzero angle speed as section clock, reflecting the angle if
necessary. In one turn, the other $r=d-1>=1$ angles advance by
$beta in RR^r$. Write $U_n(x)$ for the forward product of $n$ section
maps of the auxiliary linear equation starting at transverse phase $x$.
Thus $U_(n+l)(x)=U_l(x+n beta) U_n(x)$. In the verifier everything,
including $beta$, comes from a finite trial with rational frequencies.
Use maximum norms for boxes; take a submultiplicative matrix norm.

For $j=0,...,J$ let $rho_j=2^(-j)$ and $L_j=2^(r j)$.
Choose the least $J>=0$ with $L_J$ covering the number of whole
turns needed through $abs(T)$, rounded up with two spare turns.
On good branches $J=O(m)$. Use the covolume-one lattice of
vectors
$ (n/L_j, (n beta-z)/rho_j), quad (n,z) in ZZ times ZZ^r. $

*Arithmetic hypothesis.* For the true ratio there are bases with
entries bounded by a fixed polynomial in $1+j$. Bounded type
$inf_(n>=1) n^(1/r) "dist"(n beta,ZZ^r)>0$ suffices by compactness
of the scaled lattices (equivalently Dani's correspondence;
#link("https://arxiv.org/abs/math-ph/0509007")[Khanin–Lopes Dias–Marklof §2.5],
using the dual lattice if needed). The polynomial version still
implies a Diophantine lower bound. Indeed the dual contains
$(L_j (k-u dot beta),rho_j u)$ for integer $k,u$. A nonzero dual
vector pairs nontrivially with some basis element, so has size
at least inverse polynomial in $1+j$. For $u!=0$ choose
$j=ceil(2 log_2(2+norm(u)))$ plus a sufficiently large constant.
This gives an inverse power bound on $abs(k-u dot beta)$.

*Finite check and construction.* Guess a polynomial cap $S>=1$
in $m$ for all trial bases. Check integer labels, determinant $plus.minus 1$
and entry bounds. At level zero use the defining columns, allowing
for $beta$. Between levels the coordinate scaling is fixed. Relative
to the rescaled previous basis, all possible next columns of size
$S$ have integer coordinates of size $O_r(S^(r+1))$ by cofactors.
Enumerate these and test tuples; any passing basis works. Exponentially
accurate trial ratios preserve good true bases up to a factor two:
the shear is at most $L_J norm(Delta beta)/rho_J$. Labels have
$O_r(J+log S+log(2+norm(beta)))$ bits.

Set $D_0=(r+1) S$. Rounding basis coordinates gives, at any target
time and transverse displacement, a lattice label within
$D_0 L_j$ in time and $D_0 rho_j$ in displacement. This applies
also to rational rotations: only the finite list of bases is tested.

#pagebreak()
= A table of forward products

Write $D_*=D_0$, $k_*=2^(r+1)$ and $R=8 k_* D_*$, rounding caps up
to integers. At level $j$ store one matrix polynomial for each label
$0<=n<=R L_j$, $w=n beta-z$, $norm(w)_infinity<=2D_* rho_j$.
Its domain is the closed box
$ X_(j,w)={x: norm(x)_infinity<=D_* rho_j,
                       norm(x+w)_infinity<=D_* rho_j}. $
Multiple lifts do no harm. Drop constant coordinates on degenerate
boxes. Enumerate exhaustively in basis coordinates using the inverse
bound of §2. There are only polynomially many labels, even though
$n$ can be exponential. The target is $U_n(x)$.

*One split for the whole box.* For $j>0$ pass a short label
$n<=R L_(j-1)$ unchanged to level $j-1$. Otherwise use $k_*-1$
interior targets at equal subdivisions of time, rounding each
independently at level $j-1$. Aim at displacement zero.

#note[
Round the target displacement using a basis with rounding error
at most $D_* rho_(j-1)/2$. This already follows from §2: nearest
integer errors are at most $1/2$ per basis coordinate. The parent
start contributes the other half. Thus *every* child endpoint is
in the child box, uniformly over the parent domain.
]

The target gap is greater than $8D_* L_(j-1)$ and at most
$R L_(j-1)/2$. Even allowing $D_* L_(j-1)$ time error at each end,
all child durations are positive and at most $R L_(j-1)$.
Take successive differences of the labels, including the prescribed
first and last endpoints. The parent is the ordered product of
the child functions at the translated arguments. All children point
to the previous level. No inverses occur.

*Arbitrary starting phase and duration.* For any whole-turn interval
of length at most $L_J$, mark its two endpoints as free. Apply
the same splits, now targeting displacement $-x$ from the current
start; that start can be arbitrary. Newly created endpoints are boxed.
Carry a nonfree endpoint with its chosen lift. Use the table as soon
as neither endpoint is free. Short intervals can descend unchanged.
At most two paths per level continue, one per free endpoint. Level
zero uses a crude bound for at most $R$ steps. This argument only
bounds products; no path for an actual phase has to be generated.

#pagebreak()
= A certificate independent of the analytic estimates

Fix the trial and the checked geometry. Use rational polynomials on
affinely normalized boxes. Bound each stored norm by $M-1$, $M>=2$,
and its discrepancy from the ordered product of the stored children
by $delta_*$, in sup norm. The tests are polynomial: use the sum of
absolute tensor Chebyshev coefficients, with a fixed dimension factor
for matrices. Conversely this check loses at most a polynomial in
degree versus the true maximum by cosine orthogonality. Translate
and multiply exactly before testing. Rational endpoints and
polynomial degrees give polynomial bit cost per test; translations
into child coordinates map the parent into the unit box.

Certify the leaf errors by the same tolerance. Until the error bound
exceeds one, replacing the factors one by one gives
$ E_0=delta_*, quad E_j=delta_*+k_* M^(k_*-1) E_(j-1). $
Reject if any $E_j>1$. Hence all tabulated products have norm at
most $M$. Increase $M$ beforehand to cover arbitrary durations up
to $R+2$ turns by the exponential of a checked generator bound
in turn time. With $b_0$ free ends, the bound in §3 is
$M^(1+k_* j b_0)$ by induction: a split into $k<=k_*$ parts
distributes the free ends without increasing their number, and
$k+k_* (j-1)b_0<=1+k_* j b_0$ for $b_0>=1$. Two partial turns
therefore give a uniform forward bound
$ W=M^(3+2 k_* J) $
on every subinterval through the date. Use consistent norms or
include fixed conversion factors in $W$.

*Exact-launch test.* As in #metric §3 certify a collision-free
radius-$s$ neighborhood of the trial, a launch error $delta$,
uniform field and identity defects $eta,gamma$, and a bound $C$
for half the second derivatives of field and identities. Until
first exit the actual error solves $dot(e)=B e+b$ with
$ norm(b)<=F=eta+C s^2+kappa norm(G)_infinity (gamma+C s^2). $
Indeed the actual identities vanish and Taylor's formula bounds
$G e$. Variation of constants gives the test
#note[
*Accept if* $W(delta+abs(T) F)<s$, with $s$ small enough for
output conversion. Check final phase evaluation and rounding as
well. Compact containment in the ordinary domain gives existence.
]

This uses no arithmetic or growth promise about the true motion.
In particular, the trial need not be an exact invariant torus.

#pagebreak()
= Why polynomial degrees suffice

For $r=1$ consider the true section map, analytic and bounded
on some fixed closed strip of half-width $h>0$. A product of $n$
factors there costs at most $exp(C n)$ in norm. On the real axis
it costs $exp(b_n)$ with $0<=b_n=O(log(2+n))$ by §1. Apply
Hadamard three-lines separately above and below the axis to its
entries. At depth $h/(1+n)$ the logarithmic bound is at most
$b_n+C$, up to a fixed norm conversion. The same estimate holds
for all shorter products. This strip is too narrow for an economical
*global* Fourier expansion. On a level-$j$ box, however, the ratio of
box width to strip width is $O(D_* (1+R))$.

*Higher rank.* For $r>1$ assume additionally, for both signed
auxiliary equations with suitable fixed damping, that for every
$N>=2$ the true section products of lengths $0<=n<=N$ satisfy
$ norm(U_n(x))<=exp(q(log N)), quad
  norm(Im x)_infinity<=N^(-1/r) / q(log N) $
for some polynomial $q>=1$. Again the box-to-strip ratio is
polynomial in $m$ at $N=max(2,R L_j)$. Real polynomial growth
alone gives only the narrower inverse-length strip by the preceding
argument. This is the remaining scale question.

*Rational trials.* On the good pinned branch, at cutoff $l$ the
trial embedding and frequencies have error $exp(-c l)$ on a smaller
fixed strip (#torus §§3–5, #rows §5, #metric §2). Bounded-time
integration and Cauchy estimates give the same for section maps,
after narrowing. The shift at factor $i$ costs an additional
$O(i exp(-c l))$. For every segment of at most $N$ factors in the
strip just obtained, all true subproducts are bounded by
$Z=exp(op("poly")(m))$ uniformly, including translated starts.
Expand by the subset of replaced factors. With individual errors
$epsilon<=C (1+N) exp(-c l)$, trial products are bounded by
$Z(1+Z epsilon)^N<=2Z$ for sufficiently large polynomial $l$.
Take strips inside the common fixed strip. This proof never applies
a length-$N$ crude exponential condition number to trial errors.

After affine normalization a tensor Bernstein ellipse with parameter
$1+1/op("poly")(m)$ fits these strips. Indeed its imaginary semiaxis
is $(lambda-lambda^(-1))/2$ for parameter $lambda$. Cauchy applied
after $x=(z+1/z)/2$ bounds each tensor coefficient by
$2^r (2Z) lambda^(-norm(k)_1)$. Hence errors $2^(-P)$ require only
polynomial degree for every polynomial $P=P(m)$.

#pagebreak()
= Obtaining the table without long products

*Leaves.* Work in turn time. For $n<=R$ approximate the trial
generator on $[0,n] times X_(0,w)$ by a rational polynomial.
Its arguments are affine in time and phase. Use the uniform Fourier
approximant of #metric §6 (binomial series on a checked positive
distance range, convolutions and algebraic rounding). Convert
trigonometric terms by Taylor with certified rational bounds for
$pi$. On the good branch arguments, log coefficient sums, degrees
and the requested number of bits are polynomial, so factorial tails
cost polynomial work. With generator norm at most $J_0$ and error
$epsilon<=1$, Duhamel costs at most
$R epsilon exp((J_0+1)R)$. For the polynomial generator compute the
ordered integral series by repeatedly multiplying and integrating
polynomials from zero to the time variable. Truncation through $a$
costs at most $exp(u)u^(a+1)/(a+1)!$, $u=(J_0+1)R$. Degree, term
count and bit lengths are polynomial: use a common coefficient
denominator per multiplication and a factorial of the maximum
degree per integration. Zero turns give identity. This proves the
leaf bound and constructs leaf polynomials, with arbitrary polynomial
guard bits. No long interval is integrated.

*Higher levels.* Multiply the already rounded child polynomials
exactly and truncate in tensor Chebyshev coordinates to a common
degree $a_*$, rounding retained coefficients to dyadics. Truncate
leaves too, charging that residual. The projection has real sup
norm at most $C_r(1+a_*)^r=:P_*$. If true tails and aggregate
rounding are at most $tau$, the construction error at a new level
is at most
$ e_j<=2tau+P_* k_* (2Z+1)^(k_*-1) e_(j-1) $
while errors are at most one. Start with leaf approximation error
at most $tau/P_*$. The checked local residual is bounded by the new
error plus the unprojected product error, times a polynomial in
degree for the coefficient test. Choose $log M$ polynomial to
dominate the leaf bound and true products with room for these norm
tests. The logarithmic loss through both recursions is
$O((1+J)(log M+log(2+a_*)))$. Thus a sufficiently large polynomial
degree and polynomial rounding precision beat all losses by §5.
Each stored denominator is reset; stages never expand the tree.

*Search.* Choose $s=2^(-P(m))$ to suppress the quadratic term
against $W(1+abs(T))$ and meet the requested accuracy, then take
the torus cutoff large enough for the linear defects. All bounds
above admit polynomial caps independent of that larger cutoff on
the good branch. Interleave finite guesses, padded budgets, seeds
and checks as in #torus §5. One fixed description works for all
dates. This gives §1, including all setup and checking costs.

#pagebreak()
= Two returns that resist a common form

Here the section has one angle. Take
$ alpha=(sqrt(5)-1)/2, quad xi=alpha/2-1/4, quad
  A(x)=mat(-2 cos(2pi (x+xi)), -1; 1,0). $
These are the critical almost Mathieu factors at zero energy. Denote
their signed transport by $U_n(x)$ over $x |-> x+alpha$; negative
times use the inverse at the earlier point. Begin with the commuting
maps $F=(1,I)$, $G=(alpha,A)$ on the real line times the plane.
The first coordinate denotes translation, the second the fiber map.

*External input.* Use #koch, _Asymptotic scaling and universality
for skew products with factors in_ $op("SL")(2,RR)$, Thms 2.2–2.3
and their proof (§5.2, Thm 6.3). At the zero parameter the even
iterates of his three-step renormalization converge to the
anti-reversible fixed pair, locally uniformly in rescaled phase.
This input is computer-assisted. We use (3.1)–(3.5) for the signed
iterates; the commutator and determinant corrections do nothing on
commuting determinant-one pairs. Constant signs in Remark 1 do not
affect norms or quadratic forms. Fiber changes are orthogonal in a
common basis, including (3.6).

*Orientation.* Let $lambda=alpha^(6j)$, $Q=1/lambda$ and
$ C=mat(-1,2;2,-3). $
The two columns in (3.2) are precisely those of $C$. Thus for each
column $(p_i,n_i)$ of $C^(2j)$ the base shift is
$p_i+alpha n_i=lambda d_i$, $(d_1,d_2)=(1,alpha)$.
The eigenvalues of $C$ are $alpha^3,-alpha^(-3)$.
For $j>=1$, $n_1<0<n_2$, both magnitudes comparable to $Q$.
The rescaled factors are therefore $U_(n_i)(lambda x)$ up to the
common orthogonal conjugacy and signs. In particular the first
*forward* map uses the inverse, not the same starting phase.

*Centered factors.* At $x=-d_i/2$ the first factor is symmetric
and the second skew by (2.4), (3.7). Thus the second is a quarter
turn up to sign. The limiting first factor is nonscalar: the
normalization in (3.13)–(3.14) divides by
$sqrt((u+v)^2+(a-d)^2)$ at the fixed point (Lemma 3.1).
It rotates the symmetric matrix, preserving the nonzero gap.
Consequently its determinant-one eigenvalues have distinct moduli.
For all large $j$ the forward first return stretches some unit
eigenvector by squared factor at least $1+g$ for fixed $g>0$.
Both returns have endpoints within $1/Q$ of zero.

#pagebreak()
= From local convergence to uniform growth and a width bound

*All phases, both signs.* Fix a constant $D$. Whenever
$abs(n)<=D Q$, $abs(p+alpha n)<=D/Q$ and $abs(x)<=D/Q$, the norm of
$U_n(x)$ is bounded independently of $j$. Indeed $(p,n)$ has
bounded integer coordinates in the column basis of §7: rescale the
two rows $(p+alpha n,n)$ by $(Q,1/Q)$ to get a bounded basis with
determinant one. Compose a bounded number of signed generators,
remaining within a bounded rescaled interval. Use local uniform
convergence there and determinant one for inverses.

To bound an arbitrary product from time zero to $N>=1$, use these
geometrically spaced scales through the first $Q>=N$. At each end
choose an integer time within $O(Q)$ of that end whose phase has
a lift of size $O(1/Q)$: round the time and displacement to zero
phase in the same bounded rescaled basis. Join each end to its
successive choices, join the two top choices, then descend at the
other end. Adjacent scales have fixed ratio, so each link meets
the preceding bounds with a common $D$, including the initial
scale $Q=1$. Signed products telescope even if times are unordered.
Thus $O(log(2+N))$ bounded factors give
$norm(U_(plus.minus N)(x))<=C_0(1+N)^b$ uniformly in $x$.

*Width.* Suppose a positive definite form $P(x)$ on the circle obeys
$ U_l(x)^top P(x+l alpha) U_l(x)<=exp(l/(2H))P(x) $
for positive integers $l$. Normalize its maximum trace to one.
Suppose $norm(P')_infinity<=C_1 w$ with $w>=1$.
If $w>=H$ there is nothing to prove. Otherwise a forward visit from
zero within $c/w$ of a trace maximizer takes $O(w)$ steps by the
same lattice rounding (target a sufficiently large positive time).
For small fixed $c$ the trace there is at least $1/2$. Transporting
back and using the inverse bound gives
$ p=op("tr")P(0) >= c_0 w^(-2b). $

Choose the largest scale $Q<=eta H$ for a small fixed $0<eta<1$.
In the expanding unit direction and its orthogonal mate let the
weights of $P(0)/p$ be $x,y$. At the four endpoints replacing the
form by $P(0)$ costs $O(w/Q)$. Return norms are bounded and
$exp(l/(2H))=1+O(eta)$ there, so
the quarter turn and stretch give
$ x+y=1, quad y<=x+epsilon, quad (1+g)x<=x+epsilon,
  quad epsilon=C_2 (eta+w/(Q p)). $
Hence $g<=(2+g)epsilon$. Fix $eta$ small enough to absorb its
term. Then $w>=c_3 Q p$ and $w^(1+2b)>=c_4 H$.

#pagebreak()
= An analytic flow with this obstruction

An analytic suspension is needed: a discrete return matrix alone
is not the continuous-time R14 comparison. Here is a direct
construction for these factors. On $0<=t<=1$ take the determinant-one path
$ X(t,x)=mat(1,-2t cos(2pi(x+xi));0,1) R_(pi t/2), $
where $R$ rotates counterclockwise. It runs from identity to $A(x)$.
Extend continuously by $X(t+1,x)=X(t,x+alpha)A(x)$, preserving
periodicity in $x$. On any fixed narrow complex phase strip this
grows at most exponentially in $abs(t)$ by multiplication and
inversion.

Convolve in real time with a narrow centered Gaussian of total
mass one. This preserves the functional equation and gives joint
analyticity: on compact complex time and phase sets the Gaussian
dominates the exponential tails. The result is uniformly close to
$X$ on the real fundamental rectangle, hence of positive determinant
there and everywhere real by equivariance. Divide by the positive
square root of the determinant, retaining equivariance. Call the
result $Y$, and put $S(x)=Y(0,x)$.

The generator
$ B(t,z)= (partial_1 Y)(t,z-alpha t) Y(t,z-alpha t)^(-1) $
is real analytic, periodic in both angles and trace free. Along
frequency $(1,alpha)$ its time-one map from $(0,x)$ is
$S(x+alpha) A(x) S(x)^(-1)$. Bounded partial turns and §8 give
uniform real polynomial growth for the flow. This argument needs
only a section conjugacy, not a prescribed initial analytic frame.

#note[
If a positive definite Fourier matrix $P_0$ of width $n$ satisfied
$D P_0+B^top P_0+P_0 B <= P_0/(2H)$, integrate along homogeneous
solutions. Its section pullback $S^top P_0(0,dot) S$ satisfies §8.
After trace normalization the restricted entries of $P_0$ are
uniformly bounded since $S^(-1)$ is bounded. Bernstein's trigonometric
inequality and the fixed gauge derivatives give $w=1+n$. Thus
$(1+n)^(1+2b)>=c H$ regardless of coefficient size.
]

Even the weaker homogeneous inequality fails at polynomial width
in $log H$. For the two row families in #metric §5 this means zero
distance of their convex hull from zero at those widths. The proof
uses no lower bound for evaluating the state. In particular the
shrinking-box method needs no common metric. The example concerns
abstract linear transport with no constraint rows; a Newtonian
obstruction would have to respect the exact launch and its dynamics.
The companion Lean file checks individual inequalities, including
three-lines, child products and first exit. The global arguments
and cost estimates are paper proofs for review.
