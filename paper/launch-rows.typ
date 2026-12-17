#let title = [What exact launch data can certify]
#let prev = "https://github.com/stefan-ernst/three-body/blob/9bd4a7f73c93d47db138ce8033af91baf4819fb7/"
#let torus = link(prev+"paper/pinned-torus.pdf")[Pinned torus]
#let win = link(prev+"paper/cluster-window.pdf")[Cluster window]
#let hu = link("https://arxiv.org/abs/2308.00338")[Hu–Liu–Ou–Salomão–Yu]
#let ink = rgb("#14273b")
#let accent = rgb("#12625d")
#let muted = rgb("#596a76")
#set document(title: title, date: datetime(year: 2026, month: 12, day: 17))
#set page(paper: "a4", margin: (x: 23mm, top: 23mm, bottom: 22mm),
  header: context {
    set text(size: 8.5pt, fill: muted)
    [DIRECT THREE-BODY PREDICTION #h(1fr) LAUNCH RELATIONS  ·  VERSION 1]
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

#text(size: 20pt, weight: "bold")[#title]

= Two ways to specify the same orbit

Take three labeled positive masses in space, $G=1$. Subtract free
center motion and use canonical Jacobi coordinates $x$ in dimension
twelve, with constant symplectic matrix $Omega$. Write $f$ for the
Hamiltonian field away from pair collisions. We ask whether a distant
state can be certified with no sampling of the intervening orbit.

#note[
*Exact input (§§2–5).* Fix rational masses and rational launch data
$x_0$. Suppose the motion is on an ordinary analytic immersed
$d$-torus with subexponential small-divisor loss as in §2. Take the
common kernel $V$ of the physical gradients at launch of all polynomial
identities of the orbit, allowing reciprocal lengths. If
$ d = dim V - frac(1,2) op("rank")(Omega|_V), $
then a single search using only the launch, signed rational date and
precision certifies the state in polynomial bit work in date length
and precision for this fixed launch. No stability condition is imposed
on variations leaving the identities. The check is sound even when
the torus hypothesis is false.
]

#note[
*Rounded information (§§6–8).* There is one rational elliptic Euler
launch satisfying the test and a sequence of rational alternatives
with the same masses, positions, energy and angular momentum. All
stay in a common compact ordinary set. At rational dates $T$ tending
to infinity a position differs by a fixed amount. Even infinite
gamma integrals of the #win signals with orders and inverse rates
polynomial in $log T$ can agree to $Omega(T/op("polylog")(T))$ bits
in the bounded-error sense. Moreover, at accuracy $1/T$ the spectral
scale of §8 must be at least $c_b T$ for the alternatives, for any
fixed cluster size $b$.
]

The first result gives an independent pointwise check of a prediction,
or a direct calculation in its own right. It does not certify a
spectral expansion on the infinite ray. The second result limits the
information one can substitute for an exact launch. The alternatives
vary and have long rational descriptions. This gives no complexity
lower bound for reading a fixed rational input exactly.

#pagebreak()
= Finding the exact rows

Use $D=omega dot partial_theta$ on a torus of period $2pi$. Assume
$ D K=f(K), quad K(0)=x_0, quad
  Delta_N=min_(0<norm(k)_infinity<=2N) abs(k dot omega)>0, quad
  log^+(1/Delta_N)=o(N) $
for integer vectors $k$, with $K$ real analytic, immersive and
collision-free everywhere. These are sufficient cost hypotheses,
not supplied data. Write $L=partial_theta K$, $A=f'(K)$.

*Polynomial lift.* Use rational linear Jacobi coordinates and adjoin
each reciprocal edge length $u=1/norm(r)$ with
$dot(u)=-u^3 r dot dot(r)$. The resulting field is polynomial. Write
$j(x)$ for the physical graph, $cal(D)$ for the lifted Lie derivative.
The ideal of polynomials vanishing along the lifted launch is closed
under $cal(D)$. At each fixed degree its real coefficient space has a
basis with real algebraic entries: it is the kernel of the rows
$ (cal(D)^n p)(j(x_0))=0, quad n>=0, $
by analyticity, and finitely many rows span. Noetherianity now gives
finite algebraic generators $g$ of the full real ideal. Polynomial
cofactors $U$ in $cal(D)g=U g$ can likewise be taken algebraic by
linear equations at a sufficient degree.

Enumerate finite algebraic lists $g,U$; check that identity as
polynomials and $g(j(x_0))=0$ exactly. Each accepted list vanishes
throughout ordinary motion by linear uniqueness. This uses the
classical vectorial differential invariant rule
(#link("https://arxiv.org/abs/1802.01226")[Platzer–Tan §4.2]).
Compare #link("https://arxiv.org/abs/1708.05377")[Boreale §4,
Theorem 1 and Corollary 2] for the stronger template algorithm.
Neither a stopping rule for the full ideal nor a uniform cost bound
in launch length is needed.

*Rank transport.* For any accepted list put $h=g compose j$,
$G=h'(K)$ and $V(theta)=ker G(theta)$. Density gives $h(K)=0$,
so $G L=0$. Restricting the cofactor identity to the graph and
differentiating gives
$ D G+G A=(U compose j)(K) G. $
Thus the variational flow carries kernels onto kernels by invertible
symplectic maps. Rank of $G$ is constant: its maximum-rank locus is
open and every frequency line meets it. The kernels now form a
continuous bundle; the same argument works for the restricted
skew rank. In particular these ranks can be computed at launch for
any specified list. For full generators the kernel there is exactly
the one in §1, by differentiating polynomial combinations at a zero.

#pagebreak()
= What the rows have to determine

Since $D L=A L$ and $A^top Omega+Omega A=0$, the matrix
$L^top Omega L$ is constant by density. It is zero by exactness of
the canonical form, integrating each entry on a coordinate two-torus.
Thus $I=im L$ is isotropic in $V$. In a space of dimension $m$ with
skew rank $2s$, a largest isotropic space has dimension $m-s$:
quotient by the radical and use a symplectic basis. Every maximal
isotropic space contains the radical and projects to a Lagrangian
space. Consequently the equality in §1 is equivalent to
$ ker G inter ker (L^top Omega) = im L. $
Indeed any extra vector on the left could be adjoined to $I$.
If the full ideal leaves such a vector, no subset of its identities
can remove it by these rows. If equality holds, some finite list
passes at all phases by §2. No rank computation on the unknown
full ideal is used as an acceptance criterion.

*A launch-only count.* Equivalently, seek
$ op("rank")(G Omega^(-1) G^top)=12-2d quad "at phase zero". $
In fact if $G$ has rank $r$ and this Poisson matrix has rank $s$,
the symplectic orthogonal of $V$ is the image of $Omega^(-1)G^top$,
and its intersection with $V$ has dimension $r-s$. Thus the maximum
isotropic dimension is $((12-r)+(r-s))/2=6-s/2$. Redundant rows
are harmless. Commuting identities alone give no improvement in this
count. The bracket of functions vanishing on one orbit need not vanish
there. No derivatives of the future state enter the count.

*Readout off the tangent.* Write $C=(L^top L)^(-1)L^top$ and
$N=1-L C$. There is a uniform $M>=1$ such that
$ norm(w)<=M(norm(G w)+norm(L^top Omega w)) quad (L^top w=0). $
This follows by compactness and the kernel identity. It is a strict
test after increasing $M$; e.g. bound the least singular value of the
stack of $G,L^top Omega,L^top$. Also bound $L,C,D C,A$ by $M$.
The test uses no propagator normal to the constraint set.

*Examples of the dimension count.*

- For a torus in a symplectic linear invariant subspace of dimension
  $2d$ defined by linear equations with algebraic coefficients, the
  count follows immediately.
  This includes a four-frequency planar torus in centered spatial
  variables with an algebraic plane. For the rotating spatial
  isosceles symmetry of §6 the fixed space has dimension six:
  a planar half-base and an axial displacement, with their momenta.
  A three-frequency torus there also suffices.
- At nonzero spin the two transverse angular momentum rows leave a
  symplectic ten-plane since their bracket is nonzero. Five frequencies
  therefore suffice, as in #torus §2. Additional rows cannot decrease
  the maximum below the dimension of $I$.

These are implications for tori through the given point, not claims
of rational examples at those ranks. Section 6 provides a rank-one
witness where instability really occurs.

#pagebreak()
= Checking a finite date

Now $K,omega$ are finite Fourier and rational *trials*. Use $T>=0$,
reversing the field and frequency if needed. Certify a positive gap
on the radius-$r$ tube, $0<r<=1$. Check the bounds of §3 including
the stack and immersion, taking $M>=1$ also bounding half the second
derivatives of $h,f$ on the tube. Take $norm(Omega)=1$. Set
$ delta>=norm(K(0)-x_0), quad eta>=norm(D K-f(K)), quad
  epsilon>=norm(D L-A L), $
$ gamma>=norm(h(K)), quad xi>=norm(G L)+norm(L^top Omega L) $
uniformly on phase. Follow the line $theta=omega t$ in the proof
only. Until first exit the actual error $e=x-K$ satisfies
$ dot(e)=A e+b, quad norm(b)<=B=eta+M r^2, quad
  norm(G e)<=gamma+M r^2 $
by Taylor's theorem and $h(x)=0$. Use two monitors
$ y=L^top Omega e, quad z=C e, quad w=e-L z. $
Then $L^top w=0$, $norm(z)<=M r$, and the stack inequality gives
$ norm(w)<=R+M norm(y), quad R=M(gamma+M r^2+xi M r). $
Writing $F=D L-A L$, direct differentiation gives
$ dot(y)=F^top Omega e+L^top Omega b, quad
  dot(z)=(D C+C A)w-C F z+C b. $
The second cancellation follows by differentiating $C L=1$. Hence
$ norm(dot(y))<=D_0=epsilon r+M B, quad
  norm(dot(z))<=P+Q norm(y), $
$ P=(M+M^2)R+M^2 epsilon r+M B, quad Q=(M+M^2)M. $

#note[
*Accept* if $delta<r$ and, putting $a=M delta$,
$ Y=a+T D_0, quad Z=a+T(P+Q Y), quad R+M(Y+Z)<r. $
]

Indeed $y,z$ start at size at most $a$; integrating in order gives
the indicated bounds. At first exit $norm(e)<=R+M(norm(y)+norm(z))$
contradicts the test. Compactness gives continuation through the date.
No identity is inferred from a floating-point fit. The test applies
to any trial, including those with spurious frequencies. Certify
the final rounding and coordinate conversion separately. An external
window answer may also be checked against this enclosure by triangle
inequality. The verifier needs no claim about future spectral tails.

#pagebreak()
= Why a successful search has polynomial cost

Use the rectangular Fourier solve of #torus §§3–4, adding $h(K)=0$
through modes $2N$ to the residual and keeping the phase-zero row.
We give the replacement for its left-inverse estimate; its argument
with the full principal matrix would fail here.

At the true torus take a box variation $H$ of width $N$ and frequency
change $v$. Write $u=H+t L v$ along the frequency line. Then
$ dot(u)=A u+b, quad b=(D-A)H+L v, quad G u=G H. $
Let $S$ be the sum of $norm(H(0))$ and the sup norms of $b,G H$.
With the exact frame, the argument of §4 is now linear:
$norm(dot(y))<=M S$, $norm(w)<=M(S+norm(y))$, and
$norm(dot(z))<=(M+M^2)norm(w)+M S$. Hence
$ sup_(0<=t<=ell) norm(u)<=C_0(1+ell)^2 S. $
Choose $ell=max(1,C_1(2N+1)^d/Delta_N)=exp(o(N))$. The degree-one
Gram estimate of #torus §3 bounds the coefficient norm of
$H+t L_N v$ by a constant times its line sup; $L_N$ denotes truncation.
Its degree-one coefficients control $v$ by immersion. Replacing $L$
by $L_N$ costs $O(ell exp(-c N) norm(v))$. Also $S$ is bounded by a
polynomial in $N$ times the truncated derivative residual norm plus
$exp(-c N)(norm(H)_"coef"+norm(v))$, reducing $c>0$ by strip decay
of $A,G,L$. Absorb both tails. This gives least singular value
$>=exp(-o(N))$, stable under exponentially small truncation errors.

*Search and checking.* For each accepted algebraic list enumerate
dyadic seeds, dimensions, starting widths and rational bounds as in
#torus §§4–6. On one branch pad from $N$ to $n=floor(3N/2)$ and take
one rounded least-squares Newton step. The true truncation is a
competitor: from error $exp(-a N)$ the next error is bounded by
$exp(o(n))(exp(-c n)+exp(-2a N)+2^(-n^2))<=exp(-a n)$
for small $a>0$ and large starting width. The new fixed analytic rows
have the same polynomial second derivative bounds on boxes. Full
defects in §4, including $xi$, are exponentially small on this branch.
Use absolute Fourier sums after convolution and the inverse-distance
binomial bounds of #torus §6. A fixed fine phase grid with derivative
margins verifies immersion, stack and tube bounds with slack; compute
$D C$ by differentiating the inverse. Rational interval arithmetic
suffices. Choose $r=2^(-floor(a' N))$ for sufficiently small rational
$a'>0$. The $T^2$ loss costs $O(1+p+"bits"(T))$ width for $p$ bits.
Interleave branches and checks as in #torus §5. Fixed successful
algebraic work is charged once; no launch-uniform bound follows.

#pagebreak()
= The same point with and without exact relations

Take base masses $4,4$ and axial mass $m>0$. In centered variables the
base positions are $(plus.minus q,mu z)$ and the third is
$(0,0,-(1-mu)z)$, with $q$ planar, $mu=m/(8+m)$. Put $r=norm(q)$,
$l=r^2 dot(theta)>0$ for the polar angle of $q$. Energy per unit
total base mass is
$ E=frac(dot(r)^2+mu dot(z)^2,2)+frac(l^2,2r^2)-1/r-m/sqrt(r^2+z^2). $
These equations follow by substitution; see
#link("https://arxiv.org/abs/2501.03517")[Santos (1)–(6)].
For $z=dot(z)=0$ the base is Kepler with parameter $k=1+m$. Take
$ 1/2<l^2 abs(E)<k^2/2, quad E<0. $
The energy surface at fixed spin is compact and ordinary: the effective
potential dominates $l^2/(2r^2)-k/r$, bounding $r$ above and away
from zero. Also $l^2/(2r^2)-1/r>=-1/(2l^2)$, excluding unbounded
$z$. Velocities are then bounded. Compare
#link("https://doi.org/10.1017/S025292110007264X")[Chesley (4)–(6)].

*Existing instability theorem.* In #hu (1.1)–(1.2) take mass ratio
$4/m$ and canonical height $sqrt(mu) z$. Their parameters are
$beta=1/k$ and eccentricity $sqrt(1+2E l^2/k^2)$. Theorem 2.9(ii)
and §7.4 give an open subset of this compact regime with negative
hyperbolic Euler return. Choose a non-turning point where the vertical
speed direction is not stable. Indeed vertical variations decouple
with $dot.double(z)=-(8+m)z/r^3$ at linear order; a stable solution's
height has isolated zeros by uniqueness. The section $r=r_0$ with
specified radial sign has vertical coordinates $(z,dot(z))$ at fixed
energy and spin. Its derivative is that monodromy since the base
height and speed vanish. The conditions persist on an open set of
$m,r_0,l,v=dot(r)(0)$, hence choose all four rational. Launch on
the first planar axis with tangential speed $l/r_0$.

*Exact certificate.* The ellipse is an analytic one-frequency orbit.
Linear identities reduce to planar Kepler space of dimension four.
Fix spin and energy there: their gradients are independent since
$v!=0$. The eccentricity vector
$(norm(dot(q))^2-k/r)q-(q dot dot(q))dot(q)$ divided by $k$ is
constant and nonzero. Some component detects infinitesimal rotation,
which leaves both previous scalars fixed. All are polynomial on the
lift (use a base-to-axial reciprocal). Thus $dim V=1$, since velocity
along the orbit remains in the kernel. Section 1 applies.

#pagebreak()
= Rational alternatives and an oracle bound

Hold the masses, positions and tangential speed fixed. For $s=2^(-n)$
replace radial and vertical speeds by
$ v_s=v frac(1-mu s^2,1+mu s^2), quad w_s=frac(2v s,1+mu s^2). $
Then $v_s^2+mu w_s^2=v^2$. The centered Cartesian data are rational
of length $O(n)$ with exactly the same energy and spin vector. The
compactness bounds hold for all time. On the section the launch curve
has nonzero unstable derivative by §6.

In real eigen-coordinates $(u,w)$ of the local return map the initial
$abs(u)$ is comparable to $2^(-n)$ and $abs(w)<=K abs(u)$ for a
fixed $K>0$. For eigenvalues $abs(lambda)>1>abs(nu)$ the nonlinear
remainders in this cone are bounded by $delta abs(u)$ in a sufficiently
small neighborhood. Choose $delta>0$ with $abs(lambda)-delta>1$ and
$abs(nu) K+delta<=K(abs(lambda)-delta)$. Thus the cone persists
and the unstable coordinate grows in modulus by a factor between
$abs(lambda)-delta$ and $abs(lambda)+delta$. Stop at a fixed small
threshold so that the last image still belongs to the chart. This
takes $Theta(n)$ returns with times bounded above and below.

At this crossing $(z,dot(z))$ stays away from zero. Uniform velocity
and acceleration bounds therefore give a fixed length interval within
bounded additional time on which $abs(z)$ exceeds a positive constant:
if height is small, vertical speed keeps its sign long enough to move
it. Select a date $T=T_n$ on a fixed fine dyadic grid in that interval
with a fixed length left margin. Then $T=Theta(n)$ and has $O(log n)$
bits. Label one base body zero and use height as its first Cartesian
coordinate. Its signal $f_n=mu z$ has squared integral bounded below
on that last margin, while the reference height is zero.

*Information bound.* A common Lipschitz estimate on the compact region
gives $O(2^(-n) exp(C t))$ differences for all the signals of #win §2
(use bounded derivatives on a tube, then the global size bound).
Thus through $tau=c T$ for sufficiently small fixed $c>0$ differences
are $O(exp(-c' T))$. A normalized gamma filter of order $j>=1$, rate
$a>0$ and any real modulation adds at most $2B 2^j exp(-a tau/2)$
from the tail by taking the exponential moment at $a/2$; $B$ bounds
both signals. For $j,1/a<=P(log(2+T))$ with fixed polynomial $P>=1$,
all answers can therefore agree to $floor(c'' T/P(log(2+T)))$ bits
for small $c''>0$. Even adaptive absolute-error queries admit the
same transcript by rounding the reference with slack. This includes
rounded launch queries and exact common invariants, but excludes the
exact velocity fractions or an equality oracle. No single answer
can enclose both heights to small fixed tolerance.

#pagebreak()
= A lower bound on the spectral promise itself

Fix $b>=1$. Suppose a finite sum $S$ of pure real-frequency lines fits
$f_n$ to uniform error $1/T$ on $[W,T]$, with at most $b$ distinct
frequencies per closed interval of length $1/W$, $W>=1$. We claim
$W>=c_b T$ for all large $n$. There is no bandwidth or amplitude cap.
In particular the #win promise at $q=ceil(log_2 T)$ cannot hold with
a common polynomial $W(q)$ for these rational launches.

*Uniform Gram comparison.* Use $c$ of §7, reduced below $1/2$.
For a sufficiently large constant $R$ suppose $W<=T/R$ and rescale
$u=R(t/T-c/2)$. Frequencies in $u$ have at most $b$ points per unit
interval. Group consecutive gaps below $1/b$ into chains. Each chain
has at most $b$ points, spans at most one, and chains $k$ places apart
have convex hulls separated by at least $k/b$. In each chain use the
successive exponential divided differences on its prefixes. By
#link("https://arxiv.org/abs/math/0103160")[Avdonin–Ivanov (4), Thm 2],
these span the same sum, extend continuously to coincidences and are
independent even there. Each order $j$ is $(i u)^j$ times a simplex
integral of exponentials at convex combinations of its nodes.

Take a nonnegative smooth cutoff $psi(u/R)$ at most one supported
in $(-c/4,c/4)$ in its argument and equal to one near zero. In this
weighted squared integral each chain's diagonal Gram block is bounded
below by a fixed positive multiple of identity: restrict to $[-1,1]$,
remove the common modulation and use compactness of node lists.
Between chains $k$ places apart each entry is bounded by
$ C_N R^(2b-1) (1+R k/b)^(-N) $
by the simplex formula and integration by parts after scaling. Take
$N>2b+1$; absolute off-block row sums go to zero uniformly. Thus
the early integral controls the sum of squared coefficients. Using
a second smooth compact cutoff at least one on $[-1,1]$ in its
argument gives a finite upper bound times that same sum for the full
interval, since $R$ is now fixed. This is a finite-list version of
#link("https://arxiv.org/abs/0903.3361")[weakened-gap Ingham theory §3].

Returning to physical time, for $R>4/c$ we get
$ integral_W^T abs(S)^2 dif t <= C integral_(c T/4)^(3c T/4) abs(S)^2 dif t. $
The right side tends to zero by §7 and the assumed error. The last
margin gives a fixed positive lower bound on the left, a contradiction.
This proves the claim. It concerns a varying family, not whether each
member separately admits launch-dependent bounds.

#pagebreak()
= Scope and remaining question

The examples in §§6–8 have a common compactness certificate. They
agree exactly on the conserved scalars used to obtain it. The standard
unstable-orbit input argument in
#link(prev+"research/R10.md")[R10's setting] concerns
sensitivity; compare the
#link("https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/fast_forecast.md")[foundation's AA, final argument].
Here even rounded integrals with infinite support can hide the
departure. Independently of the observation rule the departure itself
forces either a late start or crowded spectral lines. Taking the
Newtonian equations as given does not remove ambiguity if the only
launch information is a common set of error bars. Conversely a single
exact equality, such as zero vertical speed in this example with the
specified positions, can distinguish the alternatives.

The general positive result is about the rank of *all* relations,
not a catalogue of special motions. To use it one need not decide
whether the launch lies on a torus. A successful finite check bounds
the entire error to the requested date. The hypotheses guarantee that
some search branch succeeds cheaply in asymptotic bit length. For
fixed nonzero spin the meter and root-phase arguments of #torus
§§7–8 also apply: they use just the uniform state tube, field defect
and phase representation, all available in §4. Thus the same hypotheses
suffice for arbitrary precision in the 26 entries of
#link(prev+"research/R6.md")[R6]. No such extension is asserted for
uncontracted launch derivatives.

#note[
*Remaining question.* Suppose the common kernel $V$ has isotropic
capacity strictly greater than $d$. Can an exact launch certificate
control just the remaining directions
$ (V inter I^(perp Omega))/I $
at a finite date, without paying for unstable growth in the ambient
phase space? A nearby invariant torus or a small differential residual
alone does not certify the launch. For more general recurrent motion
the phase representation itself may fail.
]

*Proof status.* The Lean companion checks the rank-nullity count
given equal row and Hamiltonian-column ranks, pairing and phase
derivative identities, the two-monitor first-exit estimate, the conic,
the return cone estimate and the final Gram budget implication. It
does not formalize the torus search, the hyperbolicity theorem, the
analytic Gram bounds or the full prediction and obstruction theorems.
These are paper arguments for review.
