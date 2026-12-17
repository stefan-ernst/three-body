#let title = [Fast prediction can require many shared time curves]
#let repo = "https://github.com/stefan-ernst/three-body/blob/"
#let mesh = link(repo + "37b696d3f2a81396cb78afe7417e8a04635cbba1/research/R16c.md")[R16c]
#let rec = link(repo + "452f3fd0f11a964dab992449c86e9ea60ac63326/paper/recenter.pdf")[R16d]
#let spin = link(repo + "a0d5773c70a54090ef54f174f2c41b8f3cbb8564/research/R16d.md")[R16d v2]
#let cp = link("https://www.mat.uniroma3.it/users/chierchia/REPRINTS/Invent11.pdf")[Chierchia–Pinzari]
#let bf = link("https://arxiv.org/abs/2105.01297")[Bounemoura–Farré]
#let gao = "https://github.com/glq32x/incompressibility-without-chaos/blob/235cbd75ddda33fb58427d93a785b64ef305af3a/sections/"
#let ink = rgb("#14273b")
#let accent = rgb("#12625d")
#let muted = rgb("#596a76")
#set document(title: title, date: datetime(year: 2026, month: 12, day: 18))
#set page(paper: "a4", margin: (x: 23mm, top: 23mm, bottom: 22mm),
  header: context {
    set text(size: 8.5pt, fill: muted)
    [DIRECT THREE-BODY PREDICTION #h(1fr) SHARED CURVES  ·  R17  ·  VERSION 1]
    line(length: 100%, stroke: 0.4pt + muted)
  },
  footer: context {
    set text(size: 8.5pt, fill: muted)
    [Research draft  ·  18 December 2026 #h(1fr) #counter(page).display("1 / 1", both: true)]
  })
#set text(font: "Libertinus Serif", size: 10.8pt, fill: ink, lang: "en")
#set par(justify: true, leading: 0.57em)
#set heading(numbering: "1.")
#show heading: set text(fill: accent)
#show link: set text(fill: accent)
#let note(body) = block(width: 100%, fill: rgb("#eef5f4"),
  stroke: (left: 2pt + accent), inset: 9pt, body)

#text(size: 17pt, weight: "bold")[#title]

= One set of inputs, two different costs

Suppose every launch in a family admits a fast algorithm for any requested
date. Can we explain that speed by a small library of time curves, using
different linear combinations for different launches? Even one scalar
coordinate gives a negative answer on a positive fraction of an exact
spatial planetary grid.

Use Newtonian gravity with gravitational constant one. Take the twelve
position and velocity differences from body zero, fixing center and
center velocity to zero. Write $delta=2^(-B)$, and let $f$ be the first
Cartesian component of the position of body one relative to zero.

#note[
*Separation (paper theorem).* There exist fixed positive rational
masses, a bounded dyadic cube $D$ of positive volume, integers
$m>=5$, $L>=1$, $H_0>=1$, and positive constants $c,C,epsilon,eta$
with the following property. For every sufficiently large integer
$B$ there is a set $G_B$ of at least fraction $eta$ of the grid
$D ∩ (delta ZZ)^12$. Put $R_B=exp(c delta^(-1/m))$.

*Individual queries.* The launches in $G_B$ are uniformly confined
and collision-free with a common positive gap on $[-R_B,R_B]$.
One algorithm certifies the full state for each launch, signed
rational $abs(T)<=R_B$ and integer $p>=0$ to Euclidean error
$2^(-p)$ in bit work polynomial in $B+"bits"(T)+p+1$.

*Shared curves.* For every integer $H_0<=H<=R_B$, put $n=L H$.
On $g in G_B$, $0<=t<n$ integral, let
$ F_(g t)=f(Phi^(t/L) g), quad Y_(g t)=sum_(i=1)^r w_(g i) b_(i t). $
If the root mean square of $F-Y$ over all entries is at most
$epsilon$, then $r>= C min(H,2^B)$. For $H<=c_1 2^B$ with a
fixed $0<c_1<1$, the linear bound also holds with free terms
$u_t(X_g)+v_t(Y_g')$ in the fit, for the Jacobi groups of §5.
]

In particular $H=2^floor(B/5)$ gives sharp order $H$: the $n$ date
indicators always suffice. All weights and columns can be chosen anew
for each table, with arbitrary real entries. There is no regularity
assumption between rational dates. The individual result uses the
compressed interval certificates of #mesh and #rec. Their analytic
and complexity arguments are paper proofs. The rank result concerns
only this linear representation; no time lower bound for individual
queries follows.

#pagebreak()
= Choosing the rows before choosing the window

We give a direct proof without the free terms, independent of the
continuous temporal rank theorem. The idea is to move one Fourier
line across many bins by Newtonian similarity. Rounding a launch
also moves the line. We must let the new frequency follow its new
action, rather than compare phases with the old orbit.

*Real witnesses.* Use #cp §5 and Theorem 11.2 with two planets as
in #mesh §1. Small positive rational planetary masses can meet the
strict parameter bounds. Varying the passive pair over an interior
disk gives positive twelve-dimensional volume on ordinary analytic
Diophantine five-tori with nonzero spin. Discard the null hyperplane
where the first relative velocity component vanishes. Hence on each
remaining witness torus the scalar phase function $P=f compose K$
is nonconstant. Use period-one angles, frequency $omega$, and
$P(theta)=sum_(k in ZZ^5) p_k exp(2 pi i k dot theta)$.
Pick an index $ell$ with $p_ell != 0$ and $ell dot omega>0$;
reality and rational independence allow the sign choice.

*Uniformity.* Use the countable budget selection of #rec §7, adding
the following bounds. Fix $ell$, $A>0$, $0<l<U$, a finite index box
$S$ containing $ell$, and $d_0>0$ so that
$ abs(p_ell)>= A, quad ell dot omega >= l, quad
  max_(k in S) abs(k dot omega)<=U, $
$ sum_(k in.not S) abs(p_k)<= A/64, quad
  abs((k-ell) dot omega)>= d_0 quad (k in S, k!=ell). $
Analyticity gives absolute convergence; rational independence is
needed only for finitely many gaps after truncation. One can impose
all budgets by integers, including inverse margins and a common
Diophantine exponent, so some bounded class has positive outer
measure. No measurable choice of torus is used. Restrict to a
positive-outer-measure set $W$ a fixed distance inside a bounded
half-open dyadic cube $D$ in the ordinary spatial locus, by a
countable cover.

*Enlarge by similarity.* For $1<=s<=1+sigma<=2$ use
$ D_s(q,v)=(s^2 q,v/s), quad Phi^t D_s=D_s Phi^(t/s^3). $
Choose fixed $sigma>0$ small enough that the images stay inside
$D$. Let $G_B$ consist of lower grid corners of half-open cells meeting
$⋃_s D_s W$. This is a selection of the type in #mesh. It has
at least $|W|^* delta^(-12)$ rows by outer measure. The similarity
and its inverse are uniformly bounded. In particular all rows lie
within $delta$ in sup norm of a scaled witness. The selection has
no date or precision parameter.

The local estimates used by the prediction proof are uniform on
these copies: compose physical charts with $D_s$, divide the vector
field in the old chart by $s^3$, and multiply the observable by
$s^2$. Equivalently the full lifted flow conjugates with the added
scaling $w_(i j) mapsto w_(i j)/s^2$ of reciprocal lengths. Complex
radii, derivative bounds and analytic chart margins thus change by
bounded factors. This transports the sufficient estimates for the
original block search; the search receives neither $s$ nor a torus.
Apply #spin with the common budgets, decreasing $c$ as necessary.

#pagebreak()
= A line survives at the new action

Fix a constant $D_0>=1$ large enough also for the boxes of §5.
For $x in W$ and $norm(g-D_s x)_infinity<=D_0 delta$, undo the
similarity. The old actions of the unscaled point are $O(delta)$
and the passive variables differ from those at $x$ by $O(delta)$.
Use the section coordinates of #spin or the partial reduction of
#rec. The following use of a small radius is solely for spectral
comparison, independent of the query radius in the algorithm.

*Mesh radius.* Take $rho=K_0 delta$ with $K_0$ a sufficiently large
fixed constant so the old action fits in $rho/4$. By #bf Theorem 1,
(3.1)–(3.3), as in #rec §3, the canonical substitution changes
angles by $O(rho)$ and actions by $O(rho^2)$. Its inverse puts the
launch at $(theta_*,I_*)$ with $norm(I_*)<=rho/2$. The transformed
Hamiltonian is $N_rho(I)+P_rho(theta,I)$, where on smaller domains
$ norm(nabla N_rho-omega)<=C_0 rho, quad
  norm(D^2 N_rho)<=C_0, quad
  norm(D P_rho)<=E=C_0 exp(-c_0 delta^(-1/m)). $
The first two estimates follow by Cauchy from the quadratic bound
on $N_rho-omega dot I$; a factor $1/rho$ in the third is absorbed
by decreasing $c_0$. Constants are uniform by the budget choice.

Set $nu=s^(-3) nabla N_rho(I_*)$. Up to time $R_B$, action drift
is at most $R_B E$, and the angular error about $theta_*+nu t$
is at most $(R_B+C_0 R_B^2) E$. Choose $2c<c_0$; both errors are
$o(delta)$ and the action stays strictly inside the domain by first
exit. The chart, the passive shift and the substitution therefore give
$ f(Phi^t g)=s^2 P(theta_*+nu t)+O(delta), quad
  nu=s^(-3) omega+O(delta). $
For two starts close to the same scaled point, their initial angles
are within $O(delta)$ of its phase. Comparing each with that phase
at the *old* frequency costs $O((1+abs(t))delta)$ by bounded phase
derivatives. Only the new frequency gives the first display uniformly
on the full window.

*Two injections.* Take a maximal $5delta$-separated subset $X$ of
$W$ in sup norm. Boundedness ensures finiteness and the cover by
balls of radius $5delta$ gives $|X|>=beta |G_B|$ for fixed $beta>0$.
Use a common arithmetic grid of scales $s_j$ in $[1,1+sigma]$ with
spacing $K_1(delta+1/H)$ starting at one. Its cardinal $J$ is at
least a fixed positive multiple of $min(H,1/delta)$. For fixed $j$
the rounded rows $g(x,j)$ are distinct in $x$: scaling loses at most
a factor two in distance. For fixed $x$ the old line
$s^(-3) ell dot omega$ has derivative of magnitude at least $3l/16$.
Choose $K_1$ large enough to absorb both $O(delta)$ shifts and
leave more than $1/H$ between distinct actual lines $ell dot nu$.
The new frequencies may be chosen separately at each incidence.

#pagebreak()
= A finite Fourier test of the whole table

Take a fixed integer $L$ so large that all retained frequencies
$k dot nu$ lie in $(-L/4,L/4)$. We may further increase $L$ in §5.
Put $N=8n$, $n=L H$. For each incidence choose the nearest integer
$b$ to $8H ell dot nu$. For large $H,B$ these are positive and
less than $N/2$; for fixed $x$ they are distinct in $j$. At sample
$t$ demodulate by $exp(-2 pi i b t/N)$. The selected line then has
phase discrepancy at most $2 pi/16<1/2$ radians over all samples.
The modulus of its sum is at least $A n/2$, by
$abs(exp(i theta)-1)<=abs(theta)$.

Each other retained tone has ratio
$ z=exp(2 pi i (k dot nu-b/(8H))/L). $
The finite gaps of §2, $s<=2$, small shifts and large $H$ give
$abs(z-1)>=d>0$ uniformly: the difference before division by $L$
stays away from zero and from every nonzero multiple of $L$.
Each geometric sum costs at most $2/d$. Coefficients are uniformly
bounded, so this finite contribution is $O(1)$. The tail costs at
most $A n/16$ since $s^2<=4$; tracking costs $O(n delta)$.
Thus the demodulated sum has modulus at least $A n/4$ for all
large $B,H$. No gap outside $S$ is required.

*Dimension budget.* Pad every true row and fit with zeros to length
$N$ and divide by $sqrt(n)$, obtaining $z_g,y_g$. Norms now measure
sample RMS, with $norm(z_g)<=M$ uniformly. Let $V$ be the complex
span of the similarly padded dictionary and $P_V$ its orthogonal
projection. Write $v_(x j)$ for the unit discrete exponential of
the selected bin. Then
$ abs(⟨v_(x j),z_(g(x,j))⟩)>=a=A/(4 sqrt(8)). $
For fixed $x$ the vectors are orthonormal, so Bessel applied to
each vector of an orthonormal basis of $V$ gives
$sum_j norm(P_V v_(x j))^2<=r$. For each incidence, writing $g=g(x,j)$
and $v=v_(x j)$, split $v$ into its projection and remainder.
The remainder annihilates $y_g$, so
$ a^2 <= 2 norm(z_g-y_g)^2+2 M^2 norm(P_V v)^2. $
Sum over both indices. Injectivity at fixed scale charges each row
at most $J$ times, even when it occurs at different scales:
$ |X| J a^2 <= 2 J sum_g norm(z_g-y_g)^2 + 2 |X| M^2 r. $
For mean squared error at most $beta a^2/4$ this yields
$J a^2<=4 M^2 r$, as claimed. The count uses the entire error
budget; it would not suffice to exhibit a thin set of difficult rows.

This argument handles complex fits as well. For $H>2^B$ the bound
levels off because the proof separates scales only down to the mesh.
It does not give an upper bound of order $2^B$ there.

#pagebreak()
= What follows from the continuous theorem

Here we derive the short-window result with two uncharged terms as a
corollary of #link(gao + "temporal-rank.tex")[Gao, _Incompressibility
without chaos_, R4.2, Theorem 1, (3)–(7)]. It applies to *any* subset
of the selected rows of cardinal at least a fixed positive multiple of
$delta^(-12)$, allowing the constants, including $L$, to depend on that multiple.

*Jacobi variables.* Let $a_0,a_1,a_2$ be the physical masses,
$alpha=a_1/(a_0+a_1)$, $mu=a_0 a_1/(a_0+a_1)$ and
$lambda=(a_0+a_1)a_2/(a_0+a_1+a_2)$. For relative positions $q_1,q_2$
put $x=q_1$, $y=q_2-alpha q_1$, $p_x=mu dot(x)$,
$p_y=lambda dot(y)$. Use groups $X=(x,p_x)$, $Y'=(y,p_y)$.
The absolute Jacobian is $(mu lambda)^3$, by the two triangular
changes and momentum scalings. Completing squares gives kinetic
blocks with masses $mu,lambda$. The potential has degree $-1$
on the dilation-invariant ordinary domain. Here $L f$ in Gao's
notation is the first component of $p_x/mu$, nonzero almost everywhere.
With $u=y+alpha x$, $w=y-(1-alpha)x$, the mixed Hessian is
$mu a_2 (D g(u)-D g(w))$ for $g(u)=u/norm(u)^3$.
By #link(gao + "appendix-d.tex")[Gao (D1)] it is invertible off
$norm(u)=norm(w)$, a null algebraic set.

*Do not round across groups.* The fixed rational transformation puts
all rows in the Jacobi lattice of step $h=delta/D_1$ for a fixed
integer denominator $D_1$. Root a half-open Jacobi cube of side $h$
at each transformed row. Their disjoint union $E$ has volume
$|G_B| h^12$ bounded below, despite holes. The fixed inverse maps
each cube within $O(delta)$ of the corresponding scaled witness.
Choose $D_0$ in §3 accordingly. Confinement and separation give a
single compact ordinary set for all these flows. The estimate of §3
bounds the observable difference from the corner by $C_2(1+H)delta$.

Floor Jacobi coordinates separately on this lattice and hold each time
value on its slab of length $1/L$. This preserves the form of both
free terms on $E$, even when several labels share just one group.
The resulting simple functions meet #link(gao + "appendix-a.tex")[Gao A.1].
Each entry occupies the same space-time volume. Bounded velocities
cost at most $M_1/L$ in passing from a date to its slab. Consequently
Gao's constants $a_0',b_0'>0$, $c_0'>=0$ give
$ a_0'-(b_0' r+c_0')/H <= 2 epsilon^2 +
  2 (C_2(1+H)delta+M_1/L)^2. $
First enlarge $L$, then shrink $c_1$ and $epsilon$, then take $B,H_0$
large. For $H<=c_1/delta$ the right side is at most $a_0'/2$, so
$r>=a_0' H/(4 b_0')$. For complex fits take real parts at cost at
most twice the rank. The volume argument would fail for one cell.

#pagebreak()
= Dependencies and limits

*A shorter route to the original window.* At $H=2^floor(B/5)$,
even the normal form is unnecessary for §5. With the #mesh uniform
family compare both starts to the same torus by the first-exit
bound in §3 there. Each discrepancy is $O(H delta)$ since
$delta H^4$ tends to zero. The same argument applies for
each fixed exponent below $1/4$. It requires no Fourier selection.

*What is needed from Gao without free terms?* The scale averaging
in #link(gao + "appendix-b.tex")[Appendix B, (B8)–(B13)] suffices
without the two-origin projection argument. Here are details.
On the compact ordinary set choose a small velocity threshold whose
exceptional slab has volume less than half the lower volume bound.
Volume preservation and bounded accelerations imply, for a sufficiently
small fixed $h>0$, that the increment $xi_t=F_(t+h)-F_t$ on $E$ has
squared spatial norm at least a fixed $m_0>0$ for $0<=t<=H-h$.

For a time test $b$, conjugate by similarity with rate $alpha in [1/2,1]$
as in (B10). Cut off the Hamiltonian smoothly outside a compact
neighborhood of the inverse scaled confinement sets. The resulting
common volume-preserving flow is complete. The scaled observable
with cutoff is just $alpha^(-2/3)$ times a fixed compactly supported
function. The Jacobian and this factor are bounded. By the spectral
theorem for the unitary flow and Plancherel, the scale average at
each nonzero spectral frequency $omega$ costs at most
$ integral_(1/2)^1 abs(exp(i h alpha omega)-1)^2
  abs(hat(b)(alpha omega))^2 dif alpha
  <= (2 pi min(4,h^2 omega^2))/abs(omega) norm(b)_2^2
  <= 4 pi h norm(b)_2^2. $
The multiplier at zero vanishes. Here $b$ is zero-extended from the
increment interval, with angular-frequency transform. Thus the map
$b mapsto integral b(t) xi_t dif t$ has bounded operator norm independent
of $H$. Projection onto the span of the $r$ spatial weights captures
integrated squared norm at most $C_3 r$ by summing over an orthonormal
basis. The remaining increment energy is at most four times the
integrated squared fit error by subtraction. This gives
$m_0(H-h)<=C_3 r+4 H |E| "MSE"$ and the same transfer. This is a
simplification of Gao's method, separate from §§2–4.

*Proof status.* In the Lean module `ThreeBody.SharedCurves`, `spectral`
derives the rank bound from separated finite frequency models with
bounded remainder, including rounding, demodulation, padding and the
incidence count. Separate lemmas check transfer arithmetic. The production of their
hypotheses from Newtonian dynamics, the continuous corollary and the
individual prediction bound are paper arguments. A different library
per launch, nonlinear decoding and products indexed by date bits
evade the premise. Efficient endpoint evaluation for unrestricted
spatial launches remains open.
