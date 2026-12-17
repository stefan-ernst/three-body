#let title = [Predicting from a distance torus without a frequency gap]
#let prev = "https://github.com/stefan-ernst/three-body/blob/5db12cc71bd25cb99c0b4a052ce4b363de5a50a6/"
#let shape = link(prev+"paper/shape-drift.pdf")[Shape and drift]
#let blocks = link(prev+"research/R16.md")[R16]
#let full = link(prev+"research/R16a.md")[R16a]
#let rows = link(prev+"paper/launch-rows.pdf")[Launch relations]
#let ink = rgb("#14273b")
#let accent = rgb("#12625d")
#let muted = rgb("#596a76")
#set document(title: title, date: datetime(year: 2026, month: 12, day: 17))
#set page(paper: "a4", margin: (x: 23mm, top: 23mm, bottom: 22mm),
  header: context {
    set text(size: 8.5pt, fill: muted)
    [DIRECT THREE-BODY PREDICTION #h(1fr) ROTATION SLICE  ·  VERSION 1]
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

#text(size: 17pt, weight: "bold")[#title]

= A torus downstairs is enough at maximal rank

Suppose a bounded three-body motion repeats its shapes with several
independent frequencies. The net rotation can be an integral of a
function of those phases. Replacing that integral by a constant drift
and a periodic correction would require a small-divisor argument.
Instead we retain the integral until the date is specified.

Fix positive rational masses, distinct rational initial positions in
three-space and rational velocities, with gravitational constant one.
Suppose on an open time interval about launch that
$ (r_(01)^2,r_(02)^2,r_(12)^2)(t)=b(omega t), $
where $b$ is real analytic with strictly positive components on the
$s$-torus of period $2pi$. Require that its joint Fourier support
span $RR^s$ and $k dot omega != 0$ for every nonzero integer vector
$k$. There is *no quantitative lower bound*. Planar or spatial refers
to dimension two or three of the span of all centered position and
velocity vectors together. Shape includes size.

These hypotheses imply ordinary motion for all real time. Analytic
uniqueness extends the distance identities throughout the maximal
ordinary interval. The compact positive range bounds the centered
positions and, by energy, velocities. With gaps bounded below there
can be no finite endpoint of that interval.

#note[
*State theorem for review.* One algorithm given just the launch,
signed rational $T$ and $p>=0$ certifies all 18 coordinates within
Euclidean error $2^(-p)$ in bit work polynomial in
$1+p+"bits"(T)$ for this fixed launch in the following cases:

– planar with $s=3$, or spatial with $s=4$;

– spatial with $s=3$ if the residual symplectic pair in §5 has
an analytic invariant real line and uniform real polynomial forward
growth. A different sufficient condition uses extra launch identities
in §4.
]

More generally §5 gives a finite strip condition on the residual
alone. The algorithm is not given a frequency, torus, normal line,
stability constant or sampled trajectory. No rational instance at
these ranks is asserted. We do not assume the inertial motion lies
on a torus. Compare #link("https://arxiv.org/abs/1411.7976v3")[Fassò,
García-Naranjo and Giacobbe §§1,3] on reducibility of reconstruction.

The two divisions in #shape §§2,4 play different roles. The first
can be replaced by an observation identity. The second can be
avoided by learning time blocks of a different polynomial field.
The cost proof uses #blocks and #full; §6 specifies the transfer.

#pagebreak()
= Observing the last Gram entry

Use mass-normalized Jacobi columns $Z=(X,Y,P,W)$ with
$dot(X)=P$, $dot(Y)=W$. In an inertial frame,
$ dot(P)=a X+e Y, quad dot(W)=e X+c Y. $
The coefficients are analytic functions of the three squared
distances, by differentiating the potential in position products.
See #link("https://arxiv.org/abs/2504.01272")[Dullin–Montgomery §§2,6].
Write $D=omega dot partial_theta$. The three position products are
fixed linear combinations of $b$. Differentiate once to get
$X dot P$, $Y dot W$ and $m=X dot W+Y dot P$. A second derivative
gives the three velocity products by subtracting acceleration
terms. These operations preserve analyticity without inverting $D$.

Let $d=X dot W-Y dot P$. In the following equations the left
sides are now known analytic functions of phase:
$ u&=D(P dot P)-2a X dot P-e m=-e d, \
  v&=2D(P dot W)-2e(X dot P+Y dot W)-(a+c)m=(a-c)d. $
These identities follow from the two acceleration equations. Compare
#link("https://perso.imcce.fr/alain-albouy/Albouy_Nankai09_2004.pdf")[Albouy §1,
equation (5)] for the skew term in the rates of squared edge speeds.
On the open set $O$ where $e^2+(a-c)^2>0$ set
$ d_O=frac(-e u+(a-c)v,e^2+(a-c)^2). $
Along the actual orbit the skew has derivative
$ g=e(norm(X)^2-norm(Y)^2)+(c-a) X dot Y. $

*Extending through all exceptional phases.* If $O$ is empty, $g=0$
and the launch value is constant. Otherwise for any phase $theta$
choose a finite real $l$ with $theta+l omega in O$ by density.
Use the same $l$ on a neighborhood and put
#note[
$ d(theta)=d_O(theta+l omega)-integral_0^l g(theta+t omega) dif t. $
]
For fixed $l$ this is analytic by integration on a compact interval
in a common complex neighborhood. On every visit of the actual
orbit to the neighborhood it equals the physical skew, by the
fundamental theorem of calculus. Visits are dense in each overlap,
so the germs agree. This construction proves existence only: the
algorithm never chooses $l$, integrates to a visit or divides by
a small value of the denominator.

Thus the full Gram matrix $G=Z^top Z$ is analytic. Its equation
$D G=C^top G+G C$, from $dot(Z)=Z C$, holds by density. Invertible
congruence along each dense line makes the maximum rank constant.
The physical column span is fixed. Rank one is impossible since a
fixed extreme body on a line would have acceleration toward the
others bounded below in magnitude, contradicting bounded velocity.

#pagebreak()
= A polynomial field with one direction held fixed

Use the marker of #shape §3. In three dimensions take the spin
axis as third axis; the spin is nonzero since otherwise the three
independent rows of $Z$ would be isotropic in symplectic four-space.
For axial row $z$ the marker is
$ Z (-z_2,z_1,z_4,-z_3)^top. $
It is transverse. Its oriented area with the marker made from the
canonical quarter turn of this coefficient vector is $norm(z)^2$
times the spin magnitude, hence nonzero. The Gram contractions
of that section recover $z z^top$ and the signed transverse areas.
Doubling periods kills sign monodromy for $z$. In the plane use
$X$ instead, and the fixed plane normal as axis, also at zero spin.
At zero spin use the analogous sign cover for planar oriented areas.
The entire argument after obtaining $G$ in §§2–3 there is algebraic
and local analytic, with no frequency division.

Choose orthonormal axes with the launch marker pointing along the
positive first axis. This is algebraic from the launch. Write
$(x,y)$ for the transverse marker coordinates, $U$ for the rotation
generator and $S$ for the representative obtained by keeping $y=0$,
$x>0$. Thus $S$ is analytic on the cover with $S(0)$ the centered
launch; use standard periods again, rescaling $omega$ accordingly.
Compactness bounds $x$ below. Equivariance gives $d y(U Z)=x$.

Lift the centered Newtonian field $f$ by the three reciprocal
lengths $w_i$ with rates $-w_i^3 r_i dot v_i$ for edge vectors
$r_i$ and their physical relative velocities $v_i$. Let $U$ act
trivially on these extra variables. Add a scalar
$r$ initialized at $1/x$. Define the polynomial field
#note[
$ v=d y(f), quad lambda=r v, quad F=f-lambda U Z, quad
  dot(r)=-r^2 d x(F). $
Here $F$ includes the three reciprocal rates. Below $F$ denotes
the whole lifted field including $dot(r)$ when acting on the lift.
]
On the graph $D S=f_"phys"(S)-lambda U S$ by differentiating
the alignment along the physical line and then using density.
Compare #link("https://arxiv.org/abs/1405.1096v2")[Budanur et al. (6)–(8)].
Conversely, integrating $lambda$ from zero and rotating *all four*
columns restores the physical solution by the product rule and
equivariance. For either sign $sigma=plus.minus 1$ use $sigma F$
and rate $sigma lambda$ in positive elapsed time.

#pagebreak()
= Fixed momentum restores the pairing

Use the following exact constraints $g$ on the polynomial lift:
the three reciprocal graph equations, $r x-1$, $y$, and the spin
components minus their initial values. In the plane use just the
signed normal spin and work in planar coordinates. Each has a
polynomial cofactor identity. Indeed for $F$,
$ dot(y)=-v(r x-1), quad frac(d,dif t)(r x-1)=-r d x(F)(r x-1). $
The graph row $w_i^2 norm(r_i)^2-1$ has multiplier
$-2w_i^2 r_i dot v_i$ since rotation drops out. Pair torques
cancel for free reciprocals, so the spin vector $J$ has rate
$-lambda U(J-J_0)$ since the initial vector $J_0$ is axial.
The graph derivatives in the added coordinates are invertible
on the torus. Thus the lifted kernel is the graph differential
of the physical space $V$ cut out by fixed momentum and $d y=0$.

*Two final cuts.* Spatially remove the transverse spin rows first.
Their bracket is the nonzero axial spin up to sign, so the kernel
is symplectic of dimension ten. In the plane start with dimension
eight. In either space the axial generator $u=U S$ lies in that
space. The two final rows are $Omega(u,dot)$ up to sign and $d y$.
Since $d y(u)=x>0$, they are independent with symplectic kernel.
Thus $dim V=8$ spatially and $6$ in the plane.

*Variations.* On the physical graph the derivative is
$ A=f'_"phys"(S)-lambda U-u d lambda. $
Only the first two terms are manifestly Hamiltonian. In pairing
two variations in $V$ the last term contributes zero since each
has fixed axial momentum. The flow therefore transports $V$
symplectically. The columns $L=partial_theta S$ obey $D L=A L$
and lie in $V$. A dependence propagates along a dense line and
would annihilate the entire distance map, impossible by its Fourier
support. Their pairings are constant by transport and vanish by
integrating the exact pulled-back form on coordinate two-tori.
Thus $I=im L$ is isotropic.

At maximal rank $I$ is Lagrangian in $V$. More generally allow
extra checked polynomial cofactor rows vanishing at launch for the
slice field. Their restrictions cut $V$ to $V_*$ containing $I$
by density. Poisson rank $dim V-2s$ of the extra differentials
using the symplectic form on $V$ at launch suffices for
$V_* inter I^(perp Omega)=I$ by #rows §3. The ranks are constant
by transport on $V$ and density. In particular rank two suffices
for spatial $s=3$.

#pagebreak()
= The analytic bound, including one real line

First suppose $V_* inter I^(perp Omega)=I$, allowing $V_*=V$.
All identities on phase extend analytically to a smaller fixed
strip using bilinear transpose. For a variation $a$ in $V_*$ put
$C=(L^top L)^(-1)L^top$, $w=a-L C a$. Then
$ norm(w)<=C_0 norm(L^top Omega a), quad
  frac(d,dif t)(C a)=(D C+C A)w. $
Indeed the pairing is injective on the complement $C w=0$ in
$V_*$, uniformly by constant rank and compactness, and $C L=1$.
The pairing on the right of the inequality is constant by §4.
These arguments hold on the strip: the relevant minors persist
locally, and excess minors vanish identically. The transport thus
costs $O(1+abs(t))$ for both signs.

*Residual criterion.* Otherwise use just the original rows. On
$W=(V inter I^(perp Omega)) slash I$, a sufficient condition through
$H=2^m$ is forward transport at most $exp("poly"(m+1))$ on a phase
strip of width $1/"poly"(m+1)$ uniformly in starts and durations.
Here and below take bounded analytic orthogonal representatives
as in #shape §§9,11. The reverse estimate follows by the symplectic
adjoint there. In the flag $I subset.eq V inter I^(perp Omega)
subset.eq V$ the outside products are bounded by the frame and
pairing coordinates. The two possible strict block changes cost
only polynomial factors in $1+H$, by convolution with bounded
couplings. This gives the same type of bound on $V$.

*Spatial $s=3$.* Now $W$ has rank two. Assume an invariant real
analytic line for the continuous transport and uniform forward bound
$C_1(1+t)^b$ on $W$ at all real phases. On a sign cover take an
analytic unit vector along the line. Complete to a symplectic frame
using its metric-dual pairing vector, rescaled to pairing one.
In that frame the equation is triangular with real analytic diagonal
$a,-a$ by preservation of area. For $0<=t<=H$ let
$ B_t(theta)=integral_0^t a(theta+omega u) dif u. $
Both diagonal multipliers $exp(plus.minus B_t)$ are polynomially
bounded on real phases. Thus $abs(B_t)<=C_2(m+1)$ there. On a fixed
strip $abs(B_t)<=C_3 H$. Apply three-lines to *$B_t$* along each
imaginary displacement, at relative depth $1/(m+1)$. The result
is still $O(m+1)$, since $(C_3 H)^(1/(m+1))=O(1)$. Exponentiate
and integrate the bounded off-diagonal coupling once. This proves
the criterion with polynomial growth on width $c/(m+1)$, without
a periodic primitive or an orientability assumption.

#pagebreak()
= What the algorithm actually learns

Use #blocks §§2–5 and #full §§3–6 on the lifted slice field, with
$H=2^m>=abs(T)$, $m>=1$ minimal. For each sign enumerate fixed integer
damping choices and, if used, finite algebraic polynomial rows and
cofactors checked exactly. Damping changes the polynomial field to
$ F_sigma=sigma F-kappa (d g)^top g. $
On the launch the rows remain zero by their homogeneous equation,
so this does not alter the signed slice solution. Neither the
unbounded angle nor its sine is part of this field.

*Why the transfer applies.* The analytic phase map of the slice
including reciprocals is immersive by §4. Coincidences are translation
symmetries by uniqueness and density, with finite fibers by immersion.
Together with compactness this gives the embedded image and uniform
local charts used in #full §4. The graph differential carries the
physical transport to the kernel of $d g$, with bounded inverse by
projection. For a sufficiently large fixed $kappa$ the orthogonal
complement component decays exponentially, by the moving projection
argument of #full §3. The strict decay persists in the continued
range on a smaller strip, and the forced kernel component preserves
§5's bounds by convolution. No ambient symplectic claim is used.

In detail let $n=m+d$, $h=2^(-d)$ a small fixed cell length.
Take a polynomial $P(n)>=n+1$ bounding log transport costs and
inverse strip width. The first four initial-state derivatives on
the torus have phase extensions bounded by $exp(O(P(n)))$ by the
forced jet equations. On real balls of radius $exp(-C P(n))$
variation of constants gives the same kind of bound through order
five. For $l>=P(n)^2$ sufficiently large, Taylor expansion to order
four in displacement from a local analytic retraction therefore
costs at most $exp(O(P(n)))2^(-5l)$ on radius $2^(-l)$ balls.
Chart Taylor truncation and the binomial gluing of #full §5 give
one polynomial per duration with error $2^(-4l)$ on the union
of these balls, degree and log height polynomial in $n+l$.

As in #full §6 take $l=C(P(n)+p+1)^3$, enlarging the precision
for §7. The determinant exchanges at each height are polynomially
many. The state and two-address transport products are built by
splitting only failed interpolations. The signed field has fixed
dimension, degree and algebraic coefficients; the local series,
rounding and bit charges there apply verbatim. Dovetail all fixed
budgets. The independent residual check of #blocks §2, including
the joins, gives a uniform state radius $rho$ through $H$. This
check needs no proof about the true phase map. Nonzero marker and
positive reciprocals persist by the graph identities and continuity.

#pagebreak()
= One contraction and one rotation

The checked state is a family of repaired cell polynomials $Y_i(u)$
for $0<=u<=1$, with coefficient arrays given by products indexed
by the $n$ bits of $i$. For the specified $abs(T)=(j+v)h$ take
$0<=v<=1$ and use the last right endpoint if necessary. Form
#note[
$ hat(phi)=sigma h (sum_(i<j) integral_0^1 lambda(Y_i(u)) dif u
             + integral_0^v lambda(Y_j(u)) dif u). $
]
The speed $lambda$ is a fixed polynomial on the lift. Thus each
coefficient uses a polynomial number of additions and products of
bounded arity on the cell arrays. Direct sums and Kronecker products
keep widths polynomial. Integrate monomials exactly. For the whole
cells adjoin a three-state comparison with the bits of $j$ and sum
each transition matrix over the two possible input digits. Their
ordered product gives the entire prefix by distributivity. One word
gives the last cell. No quadrature over successive states is needed.
Equivalently, on a zero query bit take the zero transition times
the remaining prefix; on a one bit add the zero transition times
the unrestricted tail to the one transition times the remaining
prefix. The empty strict prefix contributes zero.

All arithmetic up to the final rotation can take place in a fixed
algebraic number field on the successful branch. Core denominators
can be cleared per layer. Along a path their bit lengths add, and
the logarithm of the path count costs $O(n(1+log "width"))$.
Polynomial integration and the last rational argument add only
polynomially many bits. The same construction can retain the bits
of $j$ as free indices for an additive angle product.

*Error charge.* Certify a radius bound $B>=1$ for the trial states
and a Lipschitz bound $L$ for $lambda$ there enlarged by one, using
the coefficient sums of #blocks §2. Their logarithms are polynomial
on good branches, in fact $O(n+log(1+l))$ for bounded true states
and the local series there. For $rho<=1$ the angle error is at most
$H L rho$. In Jacobi coordinates the rotated error is at most
$ rho+B H L rho $
by orthogonality and the unit angular generator norm. Check this
margin including the fixed coordinate conversions before acceptance.
The exponentially small radius of §6 beats these factors. Evaluate
sine and cosine once, paying for argument reduction from the bit
height of $hat(phi)$ and final rounding. Restore the free center
exactly. This proves §1.

An arbitrary sine of a digit product has not been represented by
another short digit product. The theorem is for a requested date.
For three spatial distance frequencies it remains open whether real
polynomial growth alone suffices without an invariant line. The
proofs of the analytic and bit bounds are on paper; the Lean file
checks individual identities and estimates.
