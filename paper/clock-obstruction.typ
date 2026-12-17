#let title = [Can a change of clock make three-body motion D-finite?]
#let repo = "https://github.com/stefan-ernst/three-body"
#let pin = "https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/"
#let proof = repo + "/blob/586f43e48697cf1542fdd21f387b5d7d08c3d3e2/ThreeBody/ClockPole.lean"
#let ink = rgb("#14273b")
#let accent = rgb("#12625d")
#let muted = rgb("#596a76")
#set document(title: title, date: datetime(year: 2026, month: 12, day: 17))
#set page(paper: "a4", margin: (x: 23mm, top: 23mm, bottom: 22mm),
  header: context {
    set text(size: 8.5pt, fill: muted)
    [DIRECT THREE-BODY PREDICTION #h(1fr) RESEARCH NOTE R4  /  VERSION 1]
    line(length: 100%, stroke: 0.4pt + muted)
  },
  footer: context {
    set text(size: 8.5pt, fill: muted)
    [Research draft  ·  17 December 2026 #h(1fr) #counter(page).display("1 / 1", both: true)]
  })
#set text(font: "Libertinus Serif", size: 11pt, fill: ink, lang: "en")
#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.")
#show heading: set text(fill: accent)
#show link: set text(fill: accent)
#show raw: set text(size: 9pt)
#let boxnote(body) = block(width: 100%, fill: rgb("#eef5f4"),
  stroke: (left: 2pt + accent), inset: 9pt, body)
#let src(name) = link(pin + name + ".lean")[#raw(name)]

#text(size: 21pt, weight: "bold")[#title]

*Abstract.* Eccentric anomaly makes an elliptic Euler orbit trigonometric.
Can a clock do something similar for general spatial launches, allowing
any linear ordinary differential equation with polynomial coefficients?
We give a negative result for a single analytic clock chart spanning
unbounded physical time on a reference ellipse. The test uses only one
Cartesian output. Its first launch variations force the eccentric phase
to be algebraic in the clock if those variations are D-finite. This
is incompatible with infinitely many turns.
The argument extends to a prescribed quotient of two analytic families.
For the normalized series of #link("https://github.com/flyryan/three-body-lean")[`flyryan/three-body-lean`],
this rules out simultaneous polynomial recurrences of the linear kind
for almost every launch. The proof concerns representation, not runtime.

= The question and the quantifiers

Fix arbitrary positive masses, $G=1$, and a Cartesian coordinate of one
body. Launch data $L$ are all positions and velocities in $RR^3$ with
distinct positions. Write $F(s,L)$ for the chosen coordinate at physical
time $t(s,L)$. The clock is jointly real analytic near $s=0$ over a
connected open launch set $U$, with $t(0,L)=0$. Thus $F$ is analytic
there by ordinary analytic ODE theory. A germ $f(s)$ is *D-finite* if
$ sum_(k=0)^N p_k(s) f^((k))(s)=0, quad p_k in CC[s], $
with some nonzero coefficient. Equivalently its derivatives span a
finite-dimensional space over $CC(s)$, or its Taylor coefficients are
P-recursive (a linear recurrence with polynomial coefficients in the
index). Coefficients, degrees and orders may depend on the launch.

#boxnote[
*Theorem.* Suppose $U$ contains the eccentric Euler launch of §2,
with the observed axis normal to the orbital plane and the observed
body outermost. At that launch assume the clock extends real analytically
on one interval containing zero with unbounded physical image. Then
the launches where $F$ is D-finite lie in a countable union of proper
real analytic zero sets in $U$. The same conclusion holds for
*simultaneous* D-finiteness of any specified jointly analytic $A,B$
with $A=F B$ and $B$ a nonzero germ at the reference launch.
]

In particular the exceptional set is meagre and Lebesgue-null. The
theorem needs no rotation symmetry of the clock, no clock equation
and no common complex continuation domain. It applies to each fixed
clock family, not to an uncountable union over clocks. It does not
exclude a separate quotient chosen without analytic dependence on
launch, or a chart restricted to a short arc. We first prove the
obstruction at the level of first variations, then pass to launches.

#pagebreak()
= What a transverse observation sees

Place the observed body at one end of a centered Euler configuration
$c$ on the line. For completeness minimize
$ sum_(i<j) (m_i m_j)/abs(c_i-c_j) + 1/2 sum_i m_i c_i^2 $
in the chosen ordering chamber. The objective diverges at its boundary
and at infinity, so it has an interior minimum. Stationarity gives
$ A c=c, quad (A b)_i=sum_(j != i) m_j (b_i-b_j)/abs(c_i-c_j)^3. $
Here $A$ denotes a matrix, distinct from the numerator in §1. It is
self-adjoint for the mass inner product; its quadratic form is a sum
of positive weights times $(b_i-b_j)^2$. Its kernel consists of constant
vectors, so $c$ is centered. The remaining eigenvalue $lambda$ is
positive and different from one: otherwise $A$ is the mass-orthogonal
projection onto the centered plane. Comparing off-diagonal entries
forces all three cubed distances to equal the total mass. This is
impossible on a line. A remaining eigenvector $b$ has no zero entry,
since $sum m_i b_i=sum m_i c_i b_i=0$ and the $c_i$ are distinct.

Choose $0<e<1$, $r=1-e cos E$, and take
$ q_i=c_i (cos E-e, sqrt(1-e^2) sin E,0), quad t=E-e sin E. $
The planar vector has length $r$ and physical acceleration equal to
its negative divided by $r^3$, which verifies Newton's equations.
The launch is at $E=0$. For a different semimajor scale multiply
positions by $a>0$ and time by $a^(3/2)$ throughout; this only changes
constant factors. The observed vertical coordinate vanishes identically.
Hence its launch derivative has no clock variation term: the factor
multiplying $partial_L t$ is the reference vertical velocity, zero.

*Five directions suffice.* Two infinitesimal tilts give nonzero
multiples of $cos E-e$ and $sin E$ because the outer $c_i$ is nonzero.
A common vertical velocity increment gives $t$. Finally vertical
variations $b w$ decouple because vertical displacement does not
change planar distances to first order [1]. They satisfy
$ dot.double(w) = -lambda w/r^3, quad
  r delta^2 w-(delta r) delta w+lambda w=0, quad delta=dif/(dif E), $
where dots denote physical time and $(dif t)/(dif E)=r$.
Take the fundamental pair $w_1,w_2$ with identity initial data in
$(w,delta w)$, using velocity variation $b/r(0)$ for the second column.
The output sees both. Differentiate once, using $delta^2 r=1-r$:
$ v=delta w, quad delta^2 v=Q v, quad Q=(1-lambda)/r-1. $
For $W(f,g)=f delta g-g delta f$, the two equations give
$W(v_1,v_2)=(lambda W(w_1,w_2))/r$, a nonzero constant.

#pagebreak()
= The phase must be algebraic

Write $D=dif/(dif s)$ and $z=exp(i E)$. We work with meromorphic
germs, moving off isolated singularities when necessary. The clock
at the reference launch is nonconstant. We use the Harris–Sibuya
theorem [2]: if $y$ and $1/y$ are D-finite, $(D y)/y$ is algebraic
over $CC(s)$.

== Direct D-finite variations

Suppose the two tilts and the two normal responses are D-finite.
The tilts give $z$ and $1/z$, so $D E$ is algebraic. Put
$K=CC(s,D E)$, a finite differential extension. Finite derivative
spans over $CC(s)$ give finite $delta$-derivative spans over $K$,
since $delta=(D E)^(-1)D$. Suppose $z$ transcendental over $K$.
In $K[Z]$, with $delta Z=i Z$, write
$ h=2Z-e(Z^2+1), quad g=2(1-lambda)Z-h, quad Q=g(z)/h(z). $
At either root $alpha$ of $h$, both $delta h$ and $g$ are nonzero.
The following algebraic argument never has to continue an orbit to
that complex root.

#boxnote[
*Pole lemma.* The vectors $(delta^(n+2)v_1,delta^(n+2)v_2)$, $n>=0$,
are linearly independent over $K$. Write
$ h^(n+1) delta^(n+2)v = A_n v + B_n delta v $
after substituting $Z=z$. Start with $(A_0,B_0)=(g,0)$ and iterate
$ A_(n+1) &= h delta A_n -(n+1)(delta h) A_n + g B_n, \
  B_(n+1) &= h(A_n+delta B_n) -(n+1)(delta h) B_n. $
Consequently $B_n(alpha)=0$ and $A_n(alpha) != 0$ by induction.
Project the vector onto the coefficient of $(v_1,v_2)$ along
$(delta v_1,delta v_2)$, using the nonzero Wronskian. The resulting
fractions $A_n/h^(n+1)$ are independent: clear the largest denominator
and evaluate at $alpha$. Transcendence makes substitution injective.
]

This contradicts finiteness of the paired span. Thus $z$ is algebraic
over $CC(s)$. The #link(proof)[Lean proof] checks the pole lemma
abstractly, including the differentiated recurrence and independence.
The Newtonian reduction and the following extension are paper proofs.

*Local converse.* If $z$ is algebraic, then $D E=(D z)/(i z)$ lies in
$CC(s,z)$. Each vertical mode and its $E$-derivative satisfy a linear
system over that finite extension. The translation modes are $1,t$ with
$D t=r D E$. Restricting scalars proves D-finiteness of all first
variations of this vertical output; planar variations give zero.

#pagebreak()
== Quotients of D-finite variations

Suppose instead that each of the five responses in §2 is a quotient
of two D-finite germs. The tilts give $z$ and its inverse, and the
common boost supplies $t$, hence $E=t+e sin E$. Work in a single
Picard–Vessiot field over $CC(s)$ containing these germs and the
two normal responses. To construct it, take the direct sum of the
linear systems for all numerators and denominators and a fundamental
matrix at a common nearby ordinary point. The field of meromorphic
germs there has no new constants.

Let $R$ be the corresponding Picard–Vessiot ring. It is a differentially
simple, finitely generated domain and the coordinate ring of a torsor
under a linear algebraic group [3]. In characteristic zero the torsor
is smooth (after extension to an algebraic closure it is the group).
Thus $R$ is normal, and is the intersection of its height-one discrete
valuation rings in its fraction field. Every element of $R$ is D-finite:
the generating matrix satisfies a linear system, the inverse determinant
a scalar linear equation, and finite derivative spans are closed under
addition and multiplication.

*Valuation rule.* At such a prime, $D$ preserves the local ring. For
a uniformizer $pi$, $D pi$ is a unit: otherwise the maximal ideal is
differential, and contraction contradicts differential simplicity.
Writing $f=pi^k u$ for a unit $u$ now gives
$ nu(D f)=k-1 quad "if" k=nu(f) != 0. $
Derivatives of regular elements are regular. In particular an exact
derivative never has order $-1$. Since $(D z)/z=i D E$, we must have
$nu(z)=0$ everywhere. Thus $z$ is a unit of $R$.

*A second unit.* Let $alpha$ be either root from §3.1. If
$m=nu(z-alpha)>0$, put $a=D E$ and $b=a Q$. Then $nu(a)=m-1$
and $nu(b)=-1$. Each column $(v,u)=(v,delta v)$ satisfies
$ D v=a u, quad D u=b v. $
A pole of $v$ of order $k>0$ forces a pole of $u$ of order $k+m$,
inconsistent with the second equation. So $v$ is regular. Then $u$
is regular too, since a pole would make $nu(D u)<=-2$. Now $b v$
is regular, forcing $v$ to vanish modulo the prime. Both columns
would make the nonzero constant Wronskian vanish, a contradiction.
Thus $z-alpha$ is a unit as well.

Apply Harris–Sibuya to both units. The logarithmic derivatives
$(D z)/z$ and $(D z)/(z-alpha)$ are algebraic. Their ratio gives
$(z-alpha)/z$ and $alpha != 0$, so $z$ is algebraic. This conclusion
uses the common translation direction; it is not a claim about arbitrary
quotients on a reduced launch space.

#pagebreak()
= From one reference orbit to an open set

*Winding.* An irreducible relation $P(s,z)=0$ extends along the real
clock interval by analyticity. Since $z$ is nonconstant, $P(s,1)$ is
not identically zero. At most $deg_s P$ clock values can have $z=1$.
Unbounded physical time forces unbounded continuous $E$ and infinitely
many such visits. Thus the five quotient responses cannot coexist.
The unbounded-image hypothesis matters: $E=2N arctan s$ gives rational
$z=((1+i s)/(1-i s))^N$ and arbitrarily many finite turns as $N$ grows.

*Specialization without choosing an equation.* For fixed order and
degree bounds $N,d$, take the infinite Taylor matrix whose columns
are the coefficients in $s$ of $s^j D^k A$, $0<=j<=d$, $0<=k<=N$.
The desired linear equation exists precisely when all maximal minors
vanish. Each is analytic in launch. Use a second matrix for $B$ with
its own bounds. If every such minor for both matrices vanished
identically on $U$, then $B$ at the reference launch would be D-finite.
There $A=0$. Along any launch line through that point, divide each
column of the first matrix by the displacement parameter and take
the limit. All maximal minors still vanish, so the directional derivative
of $A$ is D-finite. Since $A=F B$ and $F=0$ at the reference launch,
each derivative of $F$ is this derivative divided by the same nonzero
germ $B$. This contradicts §3.2. One nontrivial analytic minor thus
suffices for each tuple of bounds. Take the countable union and use
the zero-set theorem [4]. The direct case takes $B=1$.

= Consequence for a launch-derived series

Consider the 26 normalized series in #src("SpatialFormula") [5].
*For fixed positive masses, outside a null meagre set of spatial launches,
for every valid seed choice at least one component is not D-finite in
the disk parameter.* This is a joint obstruction. It does not identify
a particular component. Here are details accounting for the choices
and absolute values in that construction.

For each edge $x$ fix a sign in #src("SpatialSeeds") and require
$norm(x) plus.minus x_3>0$ for that sign. On this open chart the seeds
are analytic. Treat separately the three positive expressions for the
weight in #src("SpaceMajorBase"): $1,C+cal(E),C-cal(E)$, where
$cal(E)$ is centered energy and $C$ is the positive mass-dependent
part. Allow the chosen expression to vary on its whole positivity
domain, even where it is not selected by the maximum and absolute
value. The disk width is its reciprocal divided by 20480.

#pagebreak()
The seed domain is path connected: the excluded sets lie in finitely
many linear subspaces of codimension two, and an intermediate point
for a two-segment path can be chosen to miss all the excluded rays.
Indeed for each endpoint and subspace avoid their linear span.
Imposing positivity of a weight preserves path connectivity. Scale a
compact connecting path by $(q,v) mapsto (a q,v/sqrt(a))$ for a
sufficiently large common $a$. This divides energy by $a$ and preserves
the charts. Join both endpoints to their scaled copies by the same
scaling, which preserves positivity from each endpoint.

Every such domain contains a sufficiently enlarged Euler launch in
the horizontal plane, with nonzero angular momentum. By
#src("SpatialSeries") the normalized motion is the polynomial-field
solution with parameter $s=delta_0 op("artanh")(u)$, where $delta_0$
is the chosen width. This gives joint analyticity near $u=0$.
Changing the positive width just rescales this real parameter, so
the physical stamp on the reference ellipse remains analytic and
unbounded on $-1<u<1$. No global complex disk bound is needed for
the alternative widths.

In #src("SpatialRead") and #src("SpaceCertificate") the stamp is
$X/h$, and centered position is quadratic in normalized edge variables
divided by $h^2$; center motion is affine in the stamp. Hence $B=h^2$
and $A=B F$ are polynomial readouts of the normalized series with
launch-dependent constants, and $h(0)>0$. If all components were
D-finite, both readouts would be. Apply §4 and take the finite union
over charts and weight choices. This proves the assertion. It neither
contradicts convergence of the published nonlinear recurrence nor
excludes exceptional rational launches.

Each nontrivial minor here is algebraic over the rational functions of
launch entries and masses. The seed and weight formulas use algebraic
operations, and the finite recurrence in #src("SpatialSeries") preserves
them. For fixed masses, clear denominators in the minimal polynomial
of a nonzero minor over $QQ(m_1,m_2,m_3)(L)$. Its constant term is a
nonzero polynomial vanishing wherever that minor vanishes. Thus the
exception lies in countably many proper algebraic hypersurfaces. This
still does not decide any particular rational launch.

#boxnote[
*Open question R4.* Can one evaluate a large block of the nonlinear
coefficient recurrence by a launch-derived identity without generating
its entire prefix? Include the cost of building the block representation,
selecting the physical date and checking the result. The theorem excludes
one linear route to that goal, not nonlinear summation or implicit inversion.
]

#text(fill: accent, weight: "bold")[References and scope]
#set text(size: 9.6pt)
#set par(leading: 0.52em)
\[1\] Chenciner and Féjoz, #link("https://arxiv.org/abs/0807.0427")[Unchained polygons and the $N$-body problem], §1.1.
For elliptic Euler configurations see #link("https://arxiv.org/abs/1510.06822")[Zhou and Long], §2.1.

\[2\] Harris and Sibuya, #link("https://doi.org/10.1016/0001-8708(85)90113-6")[The reciprocals of solutions of linear ordinary differential equations] (1985).
See #link("https://arxiv.org/abs/math/0309124")[Hillar], Prop. 1.1.

\[3\] Singer, #link("https://arxiv.org/abs/0712.4124")[Introduction to the Galois theory of linear differential equations], Def. 1.3.2 and Prop. 1.3.20.

\[4\] Mityagin, #link("https://arxiv.org/abs/1512.07276")[The zero set of a real analytic function].

\[5\] #link("https://github.com/flyryan/three-body-lean/tree/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec")[`flyryan/three-body-lean`, revision `dcfa48c4`].
See the #link(repo + "/blob/main/RESEARCH.md")[research register] for related questions. Draft for review; no priority claim.
