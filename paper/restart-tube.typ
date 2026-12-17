#let title = [Finding the orbit and certifying its launch]
#let prev = "https://github.com/stefan-ernst/three-body/blob/4fedb6b410a99724dff5056f38f5ffa45adabdd4/"
#let torus = link(prev+"paper/pinned-torus.pdf")[Pinned torus]
#let rows = link(prev+"paper/launch-rows.pdf")[Launch relations]
#let ink = rgb("#14273b")
#let accent = rgb("#12625d")
#let muted = rgb("#596a76")
#set document(title: title, date: datetime(year: 2026, month: 12, day: 17))
#set page(paper: "a4", margin: (x: 23mm, top: 23mm, bottom: 22mm),
  header: context {
    set text(size: 8.5pt, fill: muted)
    [DIRECT THREE-BODY PREDICTION #h(1fr) RESTARTABLE TUBES  ·  VERSION 1]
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

= A pair of directions left over

Consider spatial Newtonian motion of three labeled positive masses,
$G=1$, with rational masses, positions and velocities at launch. Work
in twelve centered canonical coordinates, restoring free drift exactly.
The question is how to prove that a representation evaluates the
*specified* launch when one hyperbolic pair survives all the algebraic
relations of #link(prev+"research/R12.md")[R12].

#note[
*Candidate theorem (§§2–4, conditional).* On an ordinary analytic
torus with subexponential divisor loss and the residual splitting in
§2, a pinned Fourier solve still has a left bound $exp(-o(N))$ at
width $N$. A uniform search with no given frequencies, seed or torus
constants produces answers to $p$ bits in polynomial work in
$m=2+p+"bits"(T)$ for each fixed such launch. They are correct for
all sufficiently large $m$. *The threshold is unknown.* This is
eventual correctness, not a certified algorithm for a given date.
]

#note[
*Certificate obstruction (§§5–8, conditional).* For the same launch
with an expanding residual direction, any restartable tube of the
algebraic and harmonic format of §5 that certifies a sufficiently
small fixed state diameter at time $T$ must have format at least
$c T^alpha$ for positive constants. The exact launch fractions are
available. Even equality constraints and empty interiors are allowed.
This is a bound on certificates, not on state evaluation.
]

No rational Newtonian example with a hyperbolic pair surviving the
*full* ideal is established here. There is an unconditional application
to the rational Euler examples of #rows §6 if the tubes contain a
relative neighborhood in the compact energy and spin level just after
launch. Exact relations avoid that weaker obstruction for those same
examples. Section 9 makes the distinction explicit.

*A positive case (§§10–11).* When the missing directions instead
admit a maximal invariant isotropic frame, the search finds the frame
itself and gives a finite-date certificate. No frame or extra first
integral is supplied. This includes a four-frequency criterion using
physical rotation.

In both arguments the long intervals appear only in proofs. The
candidate computation uses Fourier coefficients on a torus, never
physical state samples. The lower bound concerns a set that admits
restarting; an error proof using the full launch history as a logical
condition need not provide such a set.

#pagebreak()
= Assumptions and exact spaces

Write $f$ for the ordinary field and $Omega$ for the canonical
symplectic matrix. Let $K$ be an analytic immersion of a $d$-torus
of period $2pi$ into ordinary phase space,
$ D K=f(K), quad D=omega dot partial_theta, quad K(0)=x_0. $
Assume $Delta_N=min_(0<norm(k)_infinity<=2N) abs(k dot omega)>0$
over integer vectors and $log^+(1/Delta_N)=o(N)$. Write $A=f'(K)$,
$L=partial_theta K$. Along every frequency line $dot(L)=A L$.
The pullback $L^top Omega L$ vanishes by invariance, density and
exactness. Put $I=im L$.

Adjoin the three reciprocal lengths with $dot(u)=-u^3 r dot dot(r)$
for each edge $r$. The lifted field is polynomial. Use the full
ideal of polynomial identities along the lifted orbit. As in #rows
§2 it has finite real algebraic generators $g$ satisfying a polynomial
cofactor equation. For $j$ the physical graph set $h=g compose j$
and $G=h'(K)$. Form the bundles
$ V=ker G, quad J=V inter ker (L^top Omega), quad
  N=J inter I^perp. $
Here the last orthogonal complement is Euclidean. The derivative
flow preserves $I subset.eq J subset.eq V$: the pairing with $L$
is constant, and the cofactor equation transports $V$. Ranks are
constant, since each dense line meets the open maximum rank locus
of each defining stack. All orthogonal projections are analytic.

*Residual hypothesis for §§3–8.* On $J slash I$, identified with $N$ by orthogonal
projection $P$, suppose the induced propagator has a continuous
invariant splitting into a stable and an unstable line. Require
uniform bounds $C exp(-a t)$ for $t>=0$ forward on the first and
backward on the second, $a>0$. No analytic bases or triviality of
the lines are required. The same proofs allow higher dimensional
uniformly hyperbolic residuals with a nonempty unstable part.

*Why the full ideal matters.* A computation may enumerate any
cofactor lists that vanish at launch. The positive argument needs
one list giving these spaces; it need not recognize completeness.
The lower bound requires expansion *inside* the full algebraic
closure. A direction seen only because some identities were omitted
does not suffice. The assumption concerns the actual orbit, not
a split computed on a finite trial.

#pagebreak()
= Two-sided control in the rectangular solve

For a Fourier variation $H$ of box width $n$ and frequency change
$v$ set $u(t)=H(omega t)+t L(omega t)v$ and
$ b=(D-A)H+L v, quad S=norm(H(0))+norm(b)_infinity+norm(G H)_infinity. $
Then $dot(u)=A u+b$, $G u=G H$. Use
$ ell=max(n,C_0(2n+1)^d/Delta_n)=exp(o(n)). $
Throughout $[-ell,2ell]$ the pairing $y=L^top Omega u$ has
$dot(y)=L^top Omega b$, so $norm(y)=O((1+ell)S)$. Decompose
$ u=L z+w+e, quad z=(L^top L)^(-1)L^top u, quad w=P u, quad e in J^perp. $
By the constant rank of the stack $(G,L^top Omega)$, its inverse
on the orthogonal complement of its kernel is uniformly bounded
on its image. Thus $norm(e)=O((1+ell)S)$.

Differentiating $P L=0$ cancels the phase term:
$ dot(w)=(dot(P)+P A)w+(dot(P)+P A)e+P b. $
The homogeneous part on $N$ is exactly the quotient equation:
project an actual variation in $J$. The forcing lies in $N$ since
$P e=0$ and $P dot(P)e=dot(P)e$ by differentiating $P^2=P$.
Apply variation of constants on the stable component from $-ell$
and on the unstable component from $2ell$. On $[0,ell]$ this gives
$ norm(w)<=C_1 ((1+ell)S+exp(-a ell) norm(H)_infinity). $
Indeed $w=P H$ at both boundaries and the exponential kernels have
bounded integrals. Compare
#link("https://arxiv.org/abs/0903.0311")[Fontich–de la Llave–Sire,
Prop. 8.18]. This step would fail for a free initial-value error:
there is no bound on its far boundary. Here the same box polynomial
gives both boundary bounds.

As in #rows §4 differentiation of the left inverse of $L$ gives
$norm(dot(z))<=C_2(norm(w)+norm(e)+S)$. Thus on $[0,ell]$,
$ norm(u)<=C_3 ((1+ell)^2 S + (1+ell) exp(-a ell) norm(H)_infinity). $
Apply the degree-one Gram bound of #torus §3 to $H+t L_n v$ there.
The truncation of $L$ costs $O(ell exp(-c n)norm(v))$, and its
degree-one coefficients control $v$. Replacing $S$ by a polynomial
times the coefficient residual through $2n$ plus an exponentially
small multiple of the unknown norm is valid by analyticity of
$A,G,L$. Absorb both tails and the boundary term since $ell>=n$.
This proves the asserted left bound. No boundary values are inputs.

#pagebreak()
= How much this lets a search determine

At the true truncation the equations $D K-f(K)=0$, $h(K)=0$ and
$K(0)=x_0$ have exponentially small residual. Section 3 gives the
left estimate for their derivative, stable under truncation. Thus
#torus §4 and #rows §5 apply: pad width $n$ to $floor(3n/2)$ and
use a rounded least-squares Newton correction. The true truncation
is a competitor. An error $exp(-c n)$ propagates to at most
$exp(o(n))(exp(-2c n)+exp(-c' floor(3n/2))+2^(-n^2))$
for small enough $c>0$ with $c'>2c$. This proves exponential
accuracy on one branch from a sufficiently good finite seed. The
trial system need not have an exact root. The fixed analytic rows,
quadrature and rational solves have polynomial bit cost as there.

*A prefix rule.* Enumerate the lists, seeds, dimensions and bounds.
Use a fixed dyadic positive gap bound, integer size bounds and a
linear width schedule for checkpoints: checkpoint $j>=1$ takes the
first geometric cutoff at least $B(j+1)$, with branch integer $B$.
Require at every checkpoint:

- the gap and size bounds for the full trial on the real torus,
  including first derivatives and frequency;
- sup field defect and launch mismatch each at most $2^(-j)$;
- between checkpoints $j$ and $j+1$, changes in frequency and in
  the $C^1$ torus map each at most $2^(-j)$.

Use deterministic sufficient tests: absolute Fourier sums on
differences and residuals after convolution, a grid with derivative
margins for the gap, and inverse-power binomial tails as in #torus
§6. Choose $B$ and bounds with slack. On the good branch all pass
in polynomial work per checkpoint. On *any* branch passing forever,
the $C^1$ limit solves the exact launch equations. The state error
at checkpoint $j$ is at most $C(1+abs(T))2^(1-j)$ with $C$ from
the verified derivative and linear readout bounds.

*Selection.* For input length parameter $m$ try indices $i=1,...,m$
in order. For each check through $j=2m+c_i$ and compute the output,
with a fixed branch guard $c_i$ sufficient for the displayed bound,
rounding and center restoration. Cap work at $m^i$, repeating each
description at unbounded indices. Return the first success or report
no candidate. Some fixed index succeeds for all large $m$; all earlier
branches that ever fail a checkpoint have by then failed. This is
#link("https://doi.org/10.1016/S0019-9958(67)91165-5")[Gold's §7
enumeration principle]. No finite success certifies stabilization.
The time cap can skip a good branch for small $m$. Enumerate finite
binary strings in length order with padding; charge all work including
parsing and tests.

#pagebreak()
= Which certificates the lower bound addresses

Let $x(t)$ be the true centered state. For each positive rational $T$
allow a family $B(t)$ of sets in physical phase space, $0<=t<=T$.
Require $x(t) in B(t)$ and a terminal set of diameter less than a
fixed $epsilon>0$ containing the time-$T$ endpoints of *every*
ordinary solution starting at any $s in (0,T)$ in $B(s)$ and
ordinary through $T$. This is weaker than forward invariance of
every slice, as used for example in
#link("https://arxiv.org/abs/1210.0888")[Majumdar–Ahmadi–Tedrake (6)].
No openness, connectedness or prescribed shape is assumed.

*Format.* Membership is a Boolean combination of polynomial sign
tests in the lifted physical state, $t$, and a fixed number of clock
pairs $(cos(beta_j t),sin(beta_j t))$. Coefficients and clock rates
are rational or in a fixed real number field with fixed basis. Use
format $F>=2$ bounding the number of atoms, Boolean length, total
degrees and binary heights (bit lengths of rational coordinates).
All may depend on the entire exact input. There is no restriction on
how the tube was found. Fixed numbers of auxiliary real variables
and quantifiers can be eliminated with polynomial overhead by
#link("https://arxiv.org/abs/1409.1534")[Basu Thm 2.27]; fixed
algebraic constants may be handled by isolating intervals. We charge
expanded degree, not an arithmetic circuit encoding exponential
degree. This includes finite Fourier boxes with dyadic frequencies,
since each harmonic is a polynomial in the base clock pairs.

#note[
*Claim.* Under §2 there exist $epsilon,c,alpha>0$ depending on the
fixed system and format conventions such that every such tube with
that terminal tolerance has $F>=c T^alpha$ for all sufficiently
large $T$. The divisor rate is unnecessary here; density suffices.
]

The key is to find just one early positive restart time at which
the tube must admit an exponentially close state on a true unstable
leaf. Ordinary sign tests have a quantitative margin there (§6).
Identities require an entirely different argument (§7). In particular
it is invalid simply to assume that a small ball fits inside the
tube. Nor do we ask for a second rational launch: the restart rule
in this theorem concerns all real states admitted by the slice.

#pagebreak()
= One early time for every nonidentity test

Denote by $X(t)=j(x(t))$ the lift and by $c(t)$ the trial circles.
Include a time coordinate with derivative one. This is a polynomial
ODE of fixed degree in a fixed dimension $l$, nonsingular at the
initial point. Its coefficients and initial values belong to a
fixed number field after adjoining the launch square roots. They
have bit height $O(F)$, even when a trial frequency is very large.

For an atom $p$ consider $a(t)=p(X(t),t,c(t))$. If not identically
zero, its first nonzero coefficient has order $k<=N=op("poly")(F)$.
Indeed #link("https://arxiv.org/abs/1406.1858")[Binyamini Cor. 1]
gives the bound $2^(l+1)(D+(l-1)(delta-1))^l$ with
$D=max(F,l-1)$ and field degree $delta>=1$. Compare
#link("https://arxiv.org/abs/math/9702229")[Gabrielov Thm 3].
This local result needs no global zero estimate.

The leading coefficient is the $k$th Lie derivative at launch divided
by $k!$. It has polynomial bit height. Explicitly, degrees grow by
at most $delta-1$ per derivative, so monomial counts stay polynomial.
Clear common denominators in the input field, atom and initial point.
Each differentiation adds one field denominator, with only polynomial
factors in coefficient norm from differentiation and fixed-basis
multiplication. Evaluation costs at most the resulting degree in
powers of the initial denominator. Factorials add $O(N log(2+N))$
bits. Taking the number-field norm after clearing denominators, a
nonzero value has modulus at least $2^(-Q)$ for $Q=op("poly")(F)$.

Uniformly for all atoms the Taylor coefficients of order $j$ are at
most $2^(Q(j+1))$ after enlarging $Q$: use a fixed complex disk for
the physical launch and reduce its radius to $2^(-O(F))$ to bound
all clock pairs, then apply Cauchy. Take $Q>=2$ integral and
$s=2^(-(N+4)Q)$. After division by $s^k$ the higher tail is bounded by
$ 2^(Q(k+2)) s/(1-2^Q s) <= 2^(-Q-1). $
Thus each nonidentity has modulus at least $s^N 2^(-Q-1)$ at this
*same* $s$. Gradients in physical state on a fixed compact ordinary
neighborhood have size at most $2^(op("poly")(F))$ by monomial sums
and the smooth lift. All these signs persist within distance
$2^(-op("poly")(F))$ of $x(s)$. Exact zeros are handled next.

#pagebreak()
= Why clock identities do not remove an unstable leaf

Let $Z$ be the real algebraic closure of the lifted orbit and $W$
the corresponding closure of $(X(t),c(t))$, without the time
coordinate. Use the ideals of all real polynomials vanishing on the
respective lines. They are prime by analyticity on a connected
interval and invariant under their polynomial derivations. Finite
generators satisfy linear cofactor equations, so the two algebraic
sets are preserved wherever the flows exist, in either direction.

*A regular point.* Projection $W -> Z$ is dominant. On a nonempty
Zariski open it is a submersion between smooth loci. For clarity,
in characteristic zero extend a transcendence basis of the smaller
function field to one of the larger. Their differentials are still
independent by separability. Clearing denominators gives the
full-rank minor on the smooth loci (compare
#link("https://stacks.math.columbia.edu/tag/056V")[Stacks 056V]).
The real line defining $W$ meets this open by its defining density,
so a local real section through such a point exists by the implicit
function theorem. Only one regular patch is needed.

Fix $s$ and a second lifted solution $Y(t)$ in $Z$ on $(-infinity,s]$
with $norm(Y(t)-X(t)) -> 0$ as $t -> -infinity$. Then
$ (Y(s),c(s)) in W. $
Indeed the joint line is a continuous image of a translation on a
compact torus, allowing resonances. There are $t_n -> -infinity$
returning to the chosen regular point $(X_*,c_*)$. Use the section
at $Y(t_n) -> X_*$ to obtain $(Y(t_n),v_n) in W$ with $v_n -> c_*$.
Transport forward by $s-t_n$. Clock rotations preserve distances,
so the transported clock differs from $c(s)$ by exactly
$norm(v_n-c(t_n)) -> 0$. Closedness proves the assertion. No uniform
bound for the section as the trial clocks change is needed.

Finally if $sum_j t^j p_j(X(t),c(t))=0$ on an open interval, it
holds on the line by analyticity. Divide by the highest power and
use positive returns to each point of the line, with lower terms
bounded before multiplication by negative powers. The leading
coefficient vanishes on $W$; descend. Hence *every* identity atom
also vanishes at $(Y(s),s,c(s))$. The argument includes trial
frequencies exactly resonant with the unknown orbit.

#pagebreak()
= Constructing the second state inside the closure

The smooth physical locus of $Z$ contains the whole torus image.
Indeed some orbit point is regular by density in $Z$. Locally the
flow preserves the algebraic tangent dimension by the cofactor
equations and its invertible derivative. Every torus line meets
the same open regular locus by minimality. Near positive reciprocal
lengths the graph equations $u^2 norm(r)^2=1$ identify this smooth
locus with a physical manifold of tangent $V$ from §2.

Here are details giving uniform local unstable states even if the
quotient has no global basis. Use the time-one map on that manifold
and uniform smooth charts along $x(T+j)$ for integers $j<=0$. Use
orthogonal lifts of the invariant flag $I subset.eq J subset.eq V$.
The diagonal blocks on $I$ and $V slash J$ have bounded evolution both
ways, by $L$ and the pairings $L^top Omega$ respectively. The middle
block $J slash I$ has the assumed splitting. Off-diagonal blocks are bounded.

For the linear recurrence $a_(j+1)=A_j a_j+b_j$ in these charts use
$norm(a)_rho=sup_(j<=0) exp(-rho j) norm(a_j)$ with $0<rho<a$,
where $a$ is the exponential rate in §2. Prescribe the unstable
component of the middle block at zero to be $v$. First solve the
bottom block $V slash J$ forward from minus infinity, feed it into the
middle block, then feed both into $I$. Stable and bounded blocks
sum from the past, and the unstable one sums backwards from zero.
These are bounded solution operators: after weighting, the past
sums are bounded by a constant times $sum_(k>=0) exp(-rho k)$,
the backwards sum by a constant times
$sum_(k>=0) exp(-(a-rho)k)$. Thus $norm(a)_rho<=C(norm(v)+norm(b)_rho)$
uniformly in the terminal phase. With $b$ the nonlinear chart
remainder its Lipschitz constant on a radius-$r$ ball is $O(r)$
in the same norm by uniform second derivatives. Contraction for
fixed small $r$ and then small fixed $norm(v)>0$ gives the desired
solution. Interpolate by the actual flow for the intervening unit
intervals. Its state differs at $T$ by at least a uniform
$epsilon>0$ by the prescribed component, but at $t<=T$ by at most
$C' exp(-rho(T-t))$. It is ordinary throughout.

At the $s$ of §6 this difference fits the sign margin if
$T>op("poly")(F)$ with a sufficiently large polynomial. Section 7
preserves all remaining atoms. Boolean membership transfers, so
restarting admits the second endpoint, contradicting the diameter.
This proves §5. The argument uses the exact launch throughout.

#pagebreak()
= What this says for actual rational launches

*An unconditional restriction on thick tubes.* Take the rational
Euler ellipse of #rows §6, based on
#link("https://arxiv.org/abs/2308.00338")[Hu et al. Thm 2.9(ii)].
Fix the centered rotating isosceles symmetry, energy and spin vector
of that launch. Their level on the ordinary graph is semialgebraic
over a fixed number field and smooth near the ellipse. The reduced
return has one hyperbolic pair. Before reduction the rotation angle
adds only a neutral direction: the flow and axial rotation give
two independent bounded columns, with reduced section quotient the
hyperbolic return. Equivalently the vertical variational equation
decouples and the remaining fixed-spin, fixed-energy planar Kepler
variations are phase and orientation. Thus §8's construction on this
level gives a comparison orbit at uniform terminal distance.

Suppose $B(t)$ contains a relative neighborhood of the true state
on this level for all $0<t<=1$ (or on a fixed initial interval).
Apply fixed-dimensional quantifier elimination to the assertion
that all level states within radius $r$ of a variable center belong
to $B(t)$. Keep center, clocks, time and $r$ free. For every coefficient
in $r$ of each resulting polynomial apply §6 at one common $s$,
using the true center. Nonzero coefficients then have magnitude
between $2^(-op("poly")(F))$ and $2^(op("poly")(F))$, all others
are zero. Hence every sign is constant for $0<r<=2^(-op("poly")(F))$
by dominance of its lowest nonzero term, including the identically
zero case. The neighborhood hypothesis therefore admits this whole
radius. The same terminal contradiction proves a power lower bound.
This is a single fixed rational launch, not an input ambiguity.

*Why thin tubes matter.* On that very ellipse the extra Kepler
identities of #rows §6 cut the algebraic tangent to one dimension.
The verifier there yields a small restartable tube: impose $h=0$,
$norm(e)<r$, $norm(y)<=a+t D_0$ and
$norm(z)<=a+t(P+Q Y)$ in its §4 notation. The same derivative bounds
from any slice preserve these inequalities and exclude exit.
The Fourier trials have dyadic frequencies; clear the positive Gram
denominators. This has polynomial format. The full-ideal hypothesis
in §5 is essential.

*Remaining problem.* Certify one infinite successful branch of §4
by a finite launch argument, or check its endpoint by another route
that does not grant arbitrary restarts. The Lean companion checks
projection, contraction, stabilization, transport by isometries,
the margin and sign implications and the restart contradiction.
The global theorems are paper proofs for review.

#pagebreak()
= When additional neutral columns suffice

Return to the torus and divisor hypotheses of §2. *Replace* residual
hyperbolicity by the following sufficient condition for some finite
cofactor list, not necessarily the full ideal. Use $V=ker G$ for
this list. Assume an analytic matrix $B(theta)$ of independent columns
with
$ D B=A B, quad G B=0, quad B^top Omega B=0, quad
  ker G inter ker(B^top Omega)=im B. $
In other words the invariant columns attain the maximum isotropic
dimension inside $V$. They need not be given, or even include $L$.

#note[
*Certified state theorem for review.* Under this replacement a
single search on the rational launch, signed rational date and
precision verifies the state in polynomial bit work in $m$ for the
fixed launch. Every successful finite test is sound independently of
the hypotheses. This assertion has no unknown stabilization threshold.
]

First, the entire two-monitor argument of #rows §4 works with $B$
in place of $L$, measuring its defect $D B-A B$. Only the phase
interpretation changes. In particular on the true torus the linear
bound of #rows §5 applies to $H+t L v$ with the *original* $L$ in
that variation. It only needs its initial value, forcing and $G H$,
since $G L=0$. This already suffices to find arbitrarily accurate
torus trials on one branch. To check them we need to find $B$.

*The complete kernel.* Consider all analytic columns $u$ solving
$ (D-A)u=0, quad G u=0. $
Their space $cal(H)$ has dimension at most twelve: evaluation at zero
is injective by uniqueness and density. To compute a basis we need
conditioning of the system with only *some* point rows. Put
$R=B^top Omega$, $C=(B^top B)^(-1)B^top$. The space $Y=R V$ is
constant: variations carry $V$ onto itself while the pairing is
preserved. Its dimension is constant by the kernel condition and
the bundle is continuous, so density suffices. On $V inter ker C$
the map $R$ is bijective onto $Y$; denote its analytic inverse by
$W(theta)$. For a solution we have
$ y=R u in Y " constant", quad u=B z+W y, quad
  D z=S y, quad S=(D C+C A)W. $
Conversely these equations suffice: $G u=0$ implies
$G(D-A)u=0$ by cofactor transport, and $D y=0$ implies
$R(D-A)u=0$. The last equation kills $C(D-A)u$, hence all residual.

#pagebreak()
= Recovering the frame and checking the date

Write a bar for phase average. The kernel in §10 is parameterized by
$y in Y inter ker overline(S)$ and arbitrary $overline(z)$: invert
$D$ on zero-average functions by division by $i k dot omega$.
Subexponential divisor loss preserves analyticity on a smaller strip.

*Distance to the kernel.* For a width-$n$ column $u$ of unit
coefficient norm put $rho=norm((D-A)u)_infinity+norm(G u)_infinity$.
Below, errors of size $exp(o(n))rho+exp(-c n)$ may be added or
multiplied by another subexponential factor, reducing $c>0$.
Since $D(R u)=R(D-A)u$, $R u$ is constant up to this error. Indeed
divide its modes through $2n$ and use the exponential tail of the
analytic multiplier on the remaining modes. The constant is within
the same error of $Y$ by projecting $u$ onto $V$ using the uniform
rank bound for $G$. Choose $y in Y$ accordingly. Thus
$u=B z+W y$ up to this error with $z=C u$. Differentiating $C u$
gives $D z=S y$ up to this error, without differentiating any small
remainder. Averaging places $y$ within the same error of the kernel
of the fixed map $overline(S)|_Y$. Replace it by that projection.
Divide the modes again to compare $z$ with the exact solution of
the same mean. The tail of $C u$ is exponential beyond $2n$, as
is that of the exact solution for bounded $y$. This proves the
distance bound in sup norm.

Choose coordinate rows at phase zero that are an isomorphism on
$cal(H)$, enumerating the choice. The distance bound implies the
augmented system has left loss $exp(o(n))$: the point rows bound
the kernel component, and the small tail absorbs. Truncating residuals
at $2n$ is harmless as in §3. Solve for each coordinate unit datum
by rounded least squares on the torus trial. True basis truncations
as competitors give exponential accuracy, also for first derivatives.
At phase zero form the skew pairing matrix of this basis. Its entries
are constant on the true torus. Pivot on nonzero skew pairs, clearing
their rows and columns by congruence, and keep one column of each pair
plus the radical. Enumerate the pivot pattern and rank; good divisors
stay away from zero. The resulting isotropic dimension equals capacity
in $V$, since $cal(H)$ contains the original frame. Check the resulting
trials as in §10 and interleave all choices as in #torus §5.

For example at nonzero spin take the two transverse spin rows of
#rows §3. If $d=4$ and rotation about the spin is independent of $L$
at launch, it stays independent by transport and density. It pairs
to zero with $L$ by spin conservation and supplies the fifth column.
Compare #link("https://arxiv.org/abs/2304.10205")[Figueras–Haro,
Prop. 2.9]. No such completion in the same $V$ can hide an expanding
quotient: the linear bound of §10 forces polynomial growth on $V$.
