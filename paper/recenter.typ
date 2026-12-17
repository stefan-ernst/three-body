#let title = [After the rounded orbit changes frequency]
#let prev = "https://github.com/stefan-ernst/three-body/blob/17a75995609ab7f2dbe820a13d9bf428a476ee4c/"
#let blocks = link(prev + "research/R16.md")[R16]
#let charts = link(prev + "research/R16a.md")[R16a]
#let mesh = link("https://github.com/stefan-ernst/three-body/blob/37b696d3f2a81396cb78afe7417e8a04635cbba1/research/R16c.md")[R16c]
#let cp = link("https://www.mat.uniroma3.it/users/chierchia/REPRINTS/Invent11.pdf")[Chierchia–Pinzari]
#let bf = link("https://arxiv.org/abs/2105.01297")[Bounemoura–Farré]
#let ink = rgb("#14273b")
#let accent = rgb("#12625d")
#let muted = rgb("#596a76")
#set document(title: title, date: datetime(year: 2026, month: 12, day: 17))
#set page(paper: "a4", margin: (x: 23mm, top: 23mm, bottom: 22mm),
  header: context {
    set text(size: 8.5pt, fill: muted)
    [DIRECT THREE-BODY PREDICTION #h(1fr) RECENTERING  ·  VERSION 1]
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

= The date can outlast phase agreement

Rounding a point of an invariant torus can change its frequencies.
After enough revolutions even a small frequency change produces an
order-one phase discrepancy. How far can we predict the *actual rational
launch* without following the original phase? #mesh proves a
bound through $2^(b B)$ for each fixed $0<b<1/4$ by tracking
the old torus. We use a new action at each requested horizon.

Take spatial Newtonian motion with gravitational constant one. Use as
input the two position differences and two velocity differences from
body zero, twelve real coordinates in total. Recover the unique launch
with center and center velocity zero: subtract the mass-weighted mean
from the triple consisting of zero and each pair of differences.

#note[
*Claim for review (R16d).* There exist fixed positive rational masses,
an integer $m>=5$, a constant $c>0$, one algorithm and one polynomial
$Q$ with the following property. For each $0<eta<1$ there is a fixed
bounded dyadic box of positive volume such that, for every sufficiently
large integer $B$, more than fraction $1-eta$ of its mesh $2^(-B)$
launches are ordinary, uniformly separated and confined throughout
$ abs(t) <= exp(c 2^(B/m)). $
For each of these launches, all signed rational dates $T$ in this
interval and all integers $p>=0$, the algorithm certifies the 18
Cartesian coordinates within Euclidean error $2^(-p)$ in bit work at most
$ Q(B+"bits"(T)+p+1). $
]

The box may shrink as $eta$ decreases. The set of good launches at
each mesh works simultaneously for all dates and precisions. The
algorithm gets no torus, chart, frequency, stability bound or membership
test. The result is existential; it does not identify a particular
planetary system numerically or guarantee a particular rational point
for all time.

The horizon is exponential in a power of inverse mesh, hence doubly
exponential in $B$. Near its edge even writing the date may take
exponentially many bits in $B$. At a shorter date only its own
length is charged. The certificate describes an interval in compressed
form. No list of past states is supplied or expanded.

#pagebreak()
= The physical family and its canonical tubes

Use #cp (2.1), §§4–5, Prop. 8.1 and Thm 11.2 with two planets.
Fix positive rational reference masses $m_0,m_1,m_2$, well-separated
semimajor-axis ranges as there, a sufficiently small eccentricity and
inclination budget, then a positive rational $mu$ below the strict
bounds including (11.1). The physical masses are
$(m_0,mu m_1,mu m_2)$. In heliocentric positions and momenta divided
by $mu$ the physical Hamiltonian is also divided by $mu$, so time is
unchanged. In particular the relative velocity of planet $i$ is
$ y_i/m_i + mu (y_1+y_2)/m_0. $
The linear conversion is nonsingular and rational. In regularized
planetary symplectic coordinates one pair $lambda=(p_2,q_2)$ is
passive: the Hamiltonian is independent of it by (5.1) and the
following paragraph. The same positive-measure set on the ten
dimensional leaf is suspended over this open pair. Restricting to
interior charts preserves a positive-measure set in twelve physical
coordinates (see #mesh §1 for the compact exhaustion). We use the
analytic Lagrangian five-tori with Diophantine
translation of Thm 11.2, not the four-tori of Thm 11.3 (Rem. 11.2).
Take nonzero spin; the zero locus is null.

*Canonical coordinates.* For clarity, we give the local step around
each entire torus. In the flat leaf chart let $K(theta)$ be its analytic
embedding in translation angles, $L=D K$. With the standard symplectic
matrix choose the signed quarter turn of $L(L^top L)^(-1)$ as dual
columns $N$, choosing sign for the canonical cross pairing. Both
column spaces are isotropic. The map $K(theta)+N(theta) I$, with
angular components read modulo periods, is an embedding near the
zero section by compactness and matches the two-forms there as full
bilinear forms. Their closed difference $beta$ has primitive
$ alpha = integral_0^1 h_s^*(iota_(cal(E)) beta) dif s/s, quad
  h_s(theta,I)=(theta,s I), quad cal(E)=(0,I). $
Indeed differentiate the pullback in $s$. This analytic primitive
vanishes to second order. Contract the interpolated form
$Omega_0+s beta$ with the vector field giving $-alpha$ and flow from
zero to one on a smaller tube. Differentiation of the pulled-back
form gives zero. Composition gives a symplectic chart fixing the
torus, with unchanged first derivative. Extend by the passive pair.
After subtracting a constant the Hamiltonian is
$omega dot I+O(norm(I)^2)$ by its dynamics there. Compare
#link("https://web.ma.utexas.edu/mp_arc/c/14/14-61.pdf")[Berti–Bolle Thm 1]
for a graph construction.

#pagebreak()
= Choose the action radius from the requested date

Let $abs(k dot omega)>=gamma norm(k)_1^(-tau)$ for nonzero integral
$k$, increasing $tau$ to an integer if necessary. Set $m=tau+1$.
Use #bf Thm 1, (3.1)–(3.3), in the preceding coordinates. Normalize
the frequency by dividing the Hamiltonian by a constant and restore
that constant in all estimates and rates. Use period-one angles.
For every sufficiently small $r>0$ the theorem gives an analytic
symplectic embedding $Psi_r$ on a fixed complex angle strip and
$norm(I)<3r$. There
$ Psi_r=(theta+O(r), I+O(r^2)), quad
  cal(H) compose Psi_r = N_r(I)+P_r(theta,I), $
$ norm(P_r)_infinity<=C exp(-c_0 r^(-1/m)), quad
  norm(N_r-omega dot I)_infinity<=C r^2. $
We use only the last estimate at truncation index one. We need
neither convergence of the full formal series nor their longer-time
open-set theorem. Estimates are for each torus; §7 selects common
budgets.

*Inverse and shear.* On a narrower fixed strip and $norm(I)<2r$,
Cauchy gives $norm(D^2 N_r)<=C$ and a bound on $D P_r$ costing at
most $C/r$ times the exponential. In $(theta,I/r)$ coordinates
$Psi_r$ is identity plus a map of norm and derivative $O(r)$.
For old action of size at most $r/4$ solve by subtracting this
correction on a small fixed scaled ball around the old point,
using local angle lifts. Contraction gives a real preimage for
real data, with new action $I_*$ of size at most $r/2$.
In unscaled coordinates the derivative has diagonal blocks
$"Id"+O(r)$ and off-diagonal blocks $O(1),O(r^2)$ respectively.
It and its inverse are uniformly bounded. The same inversion on
smaller complex domains covers perturbations of size $o(r)$ about
the new graph.

#note[
Take a power of two $H>=max(H_0,abs(T))$, at most twice that
maximum, and $r=kappa/(1+log H)^m$ with natural logarithms.
Choose $kappa>0$ small, then $H_0$ large, so
$ norm(D P_r)_infinity<= H^(-20). $
]
Indeed $c_0 kappa^(-1/m)$ can exceed 24. For a launch within
$D 2^(-B)$ of the torus the old action is $O(2^(-B))$, so it fits
in $r/4$ for all the stated dates after decreasing $c$ in §1.
Explicitly, for an action bound $D_1 2^(-B)$ require
$(1+log H)^m <= kappa 2^B/(4 D_1)$. For large $B$ it suffices
to have $(2c)^m<=kappa/(4 D_1)$.

#pagebreak()
= Exact flow from the recentered graph

Compose the maps back to physical states and lift to the 21
coordinates of #blocks §1: centered positions and velocities, and
three reciprocal lengths $w_(i j)$. Freeze the *new* action $I_*$
and the actual passive pair $lambda_*$. Denote the resulting analytic
graph by $Z(theta)$. It contains the launch exactly. Its reference
translation has frequency $nu=nabla N_r(I_*)$, possibly resonant.
We use either time sign $sigma$ throughout. The reference need not
be a solution; all flow maps below are for the signed polynomial
field, with no damping.

*Off the reciprocal graph.* For each pair put $q=(x_i-x_j) dot
(x_i-x_j)$ using bilinear continuation. The lift equation is
$w'=-w^3 q'/2$, so
$ b=w^(-2)-q quad "is constant". $
On a fixed neighborhood of the compact real torus the branches
$(q+b)^(-1/2)$ continuing the positive roots are analytic; narrow
the phase strip as necessary. The three $b$ therefore act as
constant parameters. In physical relative variables the change
of force is $O(norm(b))$, and the same holds in normalized canonical
variables by §3, including the passive equations. The center variables
decouple by pair cancellation, with free linear motion. These
coordinates cover an ambient perturbation of size $H^(-3)$ about
every $Z(theta)$ on a smaller fixed strip, with initial deviations
bounded by $C H^(-3)$.

*Drift estimate.* Put $X=(I-I_*,lambda-lambda_*)$ and
$Y=theta(t)-theta(0)_"ref"-sigma nu t$ on angle lifts. Until
exit from the chart margins, take $d=C H^(-3)$,
$e=C(H^(-20)+norm(b))$ and obtain
$ norm(X')<=e, quad norm(Y')<=L norm(X)+e, $
$ norm(X)<=d+H e, quad norm(Y)<=d+H(L(d+H e)+e). $
Here $L$ bounds the Hessian. The action displacement is $O(H^(-2))$
and the phase displacement $O(H^(-1))$. These are strictly inside
the order-$r$ action and fixed angle margins, and the center moves
by at most $O(H^(-2))$. Continuation therefore gives uniformly
bounded holomorphic flow for every duration through $H$ on this tube.
Holomorphy in initial data follows locally by analytic ODE dependence
and composition on each finite duration. At the exact launch $d=b=0$,
so the entire real orbit stays within $C H^(-18)$ of the translated
graph. Confinement and separation follow from the uniform clearance.

#pagebreak()
= From a small tube to common polynomials

The real trajectory now lies well inside the ambient tube. At
each of its points every forward duration through the remaining
horizon has first and second flow derivatives $O(H^3)$ and
$O(H^6)$ respectively on a smaller ball by Cauchy. Here and below
forward means in the chosen sign. This uses §4 again from the
corresponding reference phase, not inverse estimates along a long
trajectory.

*Uniform phase charts.* As $r$ tends to zero the physical graph
$Z$ differs from the original embedded torus at the same passive
pair by $O(r)$ on a fixed strip, hence also in two real derivatives
on a narrower one. By compactness choose a fixed finite collection
of invertible coordinate projections on phase patches, with smaller
interiors covering. A uniform derivative lower bound and second
derivative upper bound give local inverses on fixed complex disks
by contraction. Pairs outside those patches stay separated by a
positive minimum on the compact set of separated phase pairs.
These bounds persist for the new graphs. Thus around every graph
point there is a complex ambient box of fixed radius $4u$ and an
analytic retraction $z(y)=Z(theta(y))$, ignoring unused coordinates.
It is identity at all real graph points in the box and the retrieved
phase stays within the strip of §4. Take $u$ smaller if necessary.

*Arbitrary accuracy.* Apply #mesh §4 to this new graph. Let
$H=2^n h$, $h$ a fixed small dyadic
cell, $s>=(n+1)^2$. For any duration $l=k h<=H$ and any such box
take the first $J=C(s+1)$ Taylor terms in $xi$ at zero of
$ xi mapsto phi_l(z(y)+xi(y-z(y))) $
and evaluate the polynomial at one. Here $phi$ is the *actual*
polynomial flow. For $y$ within $2^(-s)$ of a true mesh start in
the smaller box, the displacement is at most
$C(H^(-18)+2^(-s))$ by retraction and §4. The function is bounded
through $abs(xi)<=2$, so the tail is at most $2 M 2^(-J)$ for a
uniform flow bound $M$. This works even for $p$ much larger than
the number of trustworthy digits of the reference translation.

On the whole complex box only the *terms* are needed. Their
analyticity and bounds follow by using $abs(xi)<=c_1 H^(-3)$
there with $c_1$ small. Cauchy bounds the truncated sum by
$2^O(J(n+1))$. No extension of the exact flow to all of the fixed
box is asserted.

#pagebreak()
= Learning and checking without a normal form

Truncate the last analytic sum in ambient coordinates on the
concentric radius-$u$ box. Degree $D=C(J(n+1)+s+1)$ suffices for
error $2^(-4s-4)$ by the geometric tail, absorbing the fixed
dimension factor. The monomial coefficient one-norm after fixed
cube rescaling is at most $2^O(D)$. Use #charts §5: on a tensor
Bernstein grid assign nearby nodes the polynomial centered at a
nearest graph point and distant nodes zero. Evaluate each assigned
polynomial at the argument, not at the grid node. For a required
argument all nodes within $u/8$ select a valid chart using cutoff
$u/4$. Their total complement weight is at most
$42 exp(-2 N (u/8)^2)$ at grid denominator $N$. Taking
$N=C'(D+s+1)$ absorbs even the global cube bound. The sum of weight
coefficient norms is at most $3^(21N)$. This proves #blocks (P):
one polynomial per duration works on all required start balls
to $2^(-4s)$ with polynomial degree and log height.

*Construction.* Apply #blocks §§2–5 and #charts §6 on this finite
horizon. Only the forward subinterval bounds above and local
analytic cell bounds enter. At each block length interpolate in
scaled start monomials. If a weight exceeds two in absolute value,
split, compute both children and replace that row. Each replacement
more than doubles the absolute determinant, starting at a dyadic
diagonal of polynomial bit size. This bounds the total splits by a
polynomial. Interpolated hits never train other hits. Differences
on the start balls recover tangent labels; the true second derivative
bound, not coefficient conditioning, controls their truncation.
All constants in that error induction are uniform here.

*Check.* Encode state $Y$ and trial transport $K(t,v)$ on paired
cell addresses, repair joins and contract squared coefficient sums.
For the signed field $F$, check initial, differential and source
defects bounded by $delta,epsilon,alpha$ respectively, the last
for $partial_v K+K D F(Y(v))$. Require diagonal error at most
$1/2$, kernel bound $M_1$, quadratic bound $L_1$ in the unit tube
and a radius $0<rho<=2^(-p-1)$ satisfying
#note[
$ 2[M_1 delta+H(alpha rho+M_1(epsilon+L_1 rho^2))]<rho. $
]
Integrating $K(t,v)$ times the error at $v$ to a first exit gives
a contradiction. This finite acceptance test knows nothing about
the approximate graph. Ordinary continuation follows from boundedness
and the exact reciprocal identity at launch.

#pagebreak()
= Uniformity and the lattice

*Bit cost.* With $s=C(n+p+1)^3$, #blocks §5 gives all three
defects at most $2^(-s)$, including the $2^n$ loss in contracting
cell pairs. Kernel and quadratic bounds cost $2^O(n+1) "poly"(s)$,
so $rho=2^(-floor(s/2))$ works with padding. Inputs have $O(B+1)$
bits per coordinate. Compute the three positive reciprocal roots
to $4s$ fractional places by rational bisection and squaring,
bounding error also in the launch test. Use a guard digit budget
for rounding. The remaining field is fixed rational; feature solves
use rounded starts, and the polynomial bit estimates for minors,
cell recurrences, matrix products and contractions apply directly.
Use integer division to select the cell and exact rational Horner
evaluation before rounding with the reserved half tolerance.

*One algorithm.* All fixed integer budgets including the horizon
floor, cell scale, polynomial degree and height bounds and precision
multiplier can be dovetailed as in #blocks §5. A single successful
branch has a fixed positive work share. In particular, even if the
date is short the algorithm does not run to the largest horizon
allowed by $B$. No preparation of the canonical maps or normal form
coefficients enters the work.

*Choosing constants before the mesh.* Each torus with a passive
pair in the interior admits positive strip widths, inverse and
separation margins, bounds on chart derivatives, image, clearance
and the constants and threshold of §3. Take integer upper bounds
and reciprocal integer lower bounds for this finite list, including
an integer Diophantine exponent, chart radii and the separation
away from a local inverse patch. One can first shrink the passive
neighborhood for each torus. Every estimate above then holds
uniformly for any one list. By countable subadditivity of outer
measure some list covers a bounded set $S$ of positive outer measure
in physical coordinates. Retain this list and fix the polynomial
and constants. Measurable dependence of embeddings is unnecessary.

*Counting.* The closure of $S$ is compact of positive measure.
By dyadic differentiation choose a half-open dyadic cube where
its relative measure exceeds $1-eta$. At each sufficiently fine
level, at least this fraction of subcubes meet the closure. Their
distinct lower corners are within $2 sqrt(12) 2^(-B)$ of $S$ and
hence within the budget of §3. Use this same selection at every
precision and both signs. Boundary faces for a closed box cost a
vanishing fraction; take strict slack. This proves §1.

#pagebreak()
= What the certificate buys

The real estimate of #bf (1.3) already gives long phase agreement
to a tolerance set by the initial action scale. Three points make
the step to a checked prediction different.

+ The physical lift permits interpolation *off* its defining
  constraints. Its three reciprocal errors can be expressed as
  constant offsets; they do not require three more frequency
  estimates or knowledge of a nearby torus.
+ The new graph is close to the actual solution on a scale much
  smaller than the normal disk, uniformly along the whole interval.
  It need not be close to the old solution at the same time.
  The variable-order expansion in §5 approximates the true flow
  even below the size of the normal-form remainder.
+ Each interval certificate pays for all joins and defects.
  Existence of the analytic graph bounds the number of splits.
  Neither the graph nor the approximate translation is trusted
  for a single output bit.

The rational box argument is local. A high fraction after choosing
the box gives no expected running-time guarantee on its complement.
The proof uses a different sufficient description at different
horizons; it does not put any specified rational initial condition
on an invariant torus. It also does not supply an endpoint-only
formula independent of a compressed history.

#note[
*R16d, next boundary.* Can one go beyond the first exponential
normal-form time in inverse mesh for a positive fraction of the
prescribed lattice? A second normal form on a high-volume open set
would need a quantitative reason why sufficiently many lattice
points benefit from it. A thin exceptional set can contain every
point of a finite mesh. Complex phase bounds, a learnable class of
flow maps and a finite error test are still required.
]

*Proof status.* This is a paper argument using the cited analytic
theorems and the paper construction of #blocks. The accompanying
Lean file checks the reciprocal rate and constancy, derivative
and first-contact estimates, mesh and action margins, the Cauchy
transport bound, and the transfer to the grid and Taylor tail
using #mesh. It does not formalize
planetary KAM theory, finite Birkhoff normalization, the analytic
changes of chart, the full learning algorithm or its complexity.
No numerical experiment is used.
