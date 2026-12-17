#let title = [Count the distance frequencies before the rotation]
#let prev = "https://github.com/stefan-ernst/three-body/blob/07cec402a5aedffcc9f97bb0c4cf9d41e4633b94/"
#let metric = link(prev+"paper/date-metric.pdf")[Date metric]
#let torus = link(prev+"paper/pinned-torus.pdf")[Pinned torus]
#let rows = link(prev+"paper/launch-rows.pdf")[Launch relations]
#let boxes = link(prev+"paper/return-boxes.pdf")[Return boxes]
#let ink = rgb("#14273b")
#let accent = rgb("#12625d")
#let muted = rgb("#596a76")
#set document(title: title, date: datetime(year: 2026, month: 12, day: 17))
#set page(paper: "a4", margin: (x: 23mm, top: 23mm, bottom: 22mm),
  header: context {
    set text(size: 8.5pt, fill: muted)
    [DIRECT THREE-BODY PREDICTION #h(1fr) SHAPE AND DRIFT  ·  VERSION 2]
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

= A conditional prediction theorem

One extra angle can make a return table too large. In Newtonian
motion that angle may be an overall rotation. We will fit its
speed as a scalar, without including the angle in the table.

Fix positive rational masses and rational spatial initial positions
and velocities, positions distinct, gravitational constant one.
Assume ordinary motion for all real time. Suppose the three labeled
squared distances equal $b(omega t)$ for an analytic map on the
$s$-torus of period $2pi$, strictly positive in each component.
Take rationally independent $omega$ and require that the joint
Fourier support of $b$ span $RR^s$. Here *shape* includes size.
Write $Delta_n=min_(0<norm(k)_infinity<=2n) abs(k dot omega)$ for
integer modes. Assume $log^+(1/Delta_n)=o(n)$.

#note[
*Result for review.* One search on the launch, signed rational date
$T$ and precision $p$ certifies all 18 coordinates to absolute error
$2^(-p)$ in bit work polynomial in $2+p+"bits"(T)$ for this fixed
launch in each of the following cases:

– $s=2$, the section ratio of the two shape frequencies has the
polynomial lattice bound of #boxes §2, and the physical variational
bound below holds. This includes a third independent state frequency.

– $s=3$ for planar motion or $s=4$ for spatial motion. No separate
variational bound or lattice condition is needed in these two cases.

Neither $b$ nor any frequencies, identities, stability constants or
choices of frame are inputs. There is no arithmetic condition on
the extra rotation rate relative to $omega$.
]

*Physical bound.* Allow one finite algebraic cofactor list as in
#rows §2, possibly empty. Along the specified centered orbit, assume
linearized Newtonian transport from each time $a$ over each duration
$t$ has norm $<=C(1+abs(t))^l$ on the kernel of its physical
gradients at $a$. No bound off that kernel is assumed.

The proof uses the earlier search and finite checks with the changes
in §§4–6. The rank is the rank of the whole centered phase matrix,
not of an instantaneous triangle. We give no rational witness at
these ranks. Section 7 isolates the spatial three-shape-frequency
case. Section 8 obstructs a general strip argument. Sections 9–11
give a sufficient condition for three spatial shape frequencies
using only the forward normal pair and one directional derivative.

#pagebreak()
= Recovering a phase matrix from distance functions

Remove free center motion. Use mass-normalized Jacobi columns
$Z=(X,Y,P,W)$ in three-space, $P=dot(X)$, $W=dot(Y)$, canonical
momenta in this normalization. Thus
$ dot(P)=a X+b_1 Y, quad dot(W)=b_1 X+c Y, quad dot(Z)=Z C. $
The accelerations are negative gradients of a potential depending
on the three position products; in particular the coefficients are
analytic functions of the positive squared distances. Compare
#link("https://arxiv.org/abs/2504.01272")[Dullin–Montgomery §§2, 5–6]
and our #link(prev+"ThreeBody/Reduced.lean")[relative-coordinate equations].

The upper left block of $G=Z^top Z$ is a fixed linear combination
of the squared distances. Its derivative supplies the symmetric
mixed products; its second derivative supplies the velocity products
after subtracting the acceleration terms. For the remaining entry use
$ frac(d,dif t)(X dot W-Y dot P)
   =b_1 (norm(X)^2-norm(Y)^2)+(c-a) X dot Y. $
The left primitive is bounded: positions are bounded, and kinetic
energy is bounded by conservation and the positive distance floor.
Thus the right side has zero torus mean by irrational translation.
Divide its nonconstant Fourier coefficients by $i k dot omega$;
the divisor hypothesis retains analyticity on a smaller strip.
Choose the constant at launch. This produces an analytic $G$ on
the shape torus. This is an existence argument, not a request to
supply an unknown function to the algorithm.

By density $G$ is positive semidefinite, of rank at most three,
and $D G=C^top G+G C$, with $D=omega dot partial_theta$. Along
every phase line it evolves by invertible congruence. Every such
line meets the open maximum-rank locus, so rank is constant.
In physical space the column span along the orbit is fixed as well.
Rank one is impossible here. On a fixed line the ordering never
changes; the acceleration of an extreme body toward the others
has a positive lower bound by bounded diameter. This contradicts
bounded centered velocity.

Write the three rows of $Z$ as $u,v,z$ in oriented orthonormal
axes, and put
$ J z=(-z_3,-z_4,z_1,z_2), quad [u,v]=(J u) dot v. $
Rows are identified with four-vectors, indexed from one. The spin
components are $([v,z],[z,u],[u,v])$. If all vanish the row span
is isotropic in symplectic four-space, hence has dimension at most
two. For rank two use the fixed plane of motion and its normal,
including at zero spin. For rank three choose the third axis along
the spin. These axes can be taken algebraic at launch.

#pagebreak()
= A marker that survives a collinear triangle

First suppose the rank is three. Put $h=[u,v]>0$, so that
$[z,u]=[z,v]=0$. Denote column $i$ of $G$ by $G_i$. Two contractions
give the oriented area matrix $E$ and axial products:
$ E_(i j)= [G_i,G_j]/h=u_i v_j-v_i u_j,
  quad z_i z_j=G_(i j)+[E_(i dot),G_j]/h. $
Indeed $G_i=u_i u+v_i v+z_i z$. By continuity the identities hold
in local realizations at all angles: take limits of bounded physical
matrices along the dense orbit. The axial outer product is rank one,
never zero by rank three. A local analytic row is obtained by taking
the positive square root of a nonzero diagonal and dividing its
column by it. The choices differ by sign. On the cover doubling
every period there is a global analytic choice matching launch:
continuation on the universal cover has sign monodromy, killed by
doubling. Rescale back to standard periods, dividing all frequencies
by two. The section ratio is unchanged.

Take $B z=(-z_2,z_1,z_4,-z_3)$, with *opposite* quarter turns on
the two pairs. Resolving the symplectic form in the orthogonal
frame $z,J z,B z,J B z$ yields
$ norm(z)^2 [u,v]=(z dot u)[z,v]-[z,u](z dot v)
  +(B z dot u)[B z,v]-[B z,u](B z dot v). $
Thus the vector $Z B z$ is transverse to the spin and nonzero.
Its squared length $r^2=(B z)^top G B z$ has a positive minimum.
In axes aligning this vector with the first axis, the first two
rows have entries
$ (G_i dot B z)/r, quad sum_j (B z)_j E_(j i)/r. $
These formulas are analytic on the cover. Along the orbit the
chosen $z$ agrees with the actual axial row by continuity. Hence
the reconstructed matrix is the actual one up to an axial rotation.
No individual projected edge or triangle area is in a denominator.

*Planar alternative.* Put $z=0$ and use the nonzero column $X$
as marker. With nonzero spin use the same area formula with signed
$h$. Otherwise the exterior product of the two planar rows is
determined up to sign by $G$: its pairwise products are the
two-by-two minors by expansion. It never vanishes by rank two.
Use the same sign cover, matching the oriented launch. The formula
above now uses the first coordinate vector instead of $B z$.
In both cases a constant rotation makes the analytic representative
$S$ agree with launch.

#pagebreak()
= One unknown rate rather than another angle

Let $R_phi$ rotate all columns through $phi$ about the chosen
axis and let $U$ be its infinitesimal generator. The physical
state is $R_(phi(t)) S(omega t)$ with $phi(0)=0$. The angle has a
smooth real lift along time, since the marker does not vanish.
Differentiate, using rotation equivariance:
$ f(S)-D S=c(theta) U S, quad
  c=frac(⟨U S, f(S)-D S⟩,norm(U S)^2). $
The identity extends by density. Here $f$ is the centered field;
the inner product is on the full state. The scalar $c$ is analytic.
Write $nu$ for its mean and solve $D w=c-nu$, $w(0)=0$, by the
same division as in §2. Put $K=R_w S$. Then
#note[
$ x(t)=R_(nu t) K(omega t), quad
  D K=f(K)-nu U K=:f_nu(K), quad K(0)=x_0. $
All four columns rotate, including the physical velocities. They
are not the velocities obtained by differentiating just the
rotating-frame positions.
]

This uses the distance arithmetic only. Compare
#link("https://arxiv.org/abs/1411.7976v3")[Fassò–García-Naranjo–Giacobbe,
Thms 1–3] on relative tori and finite covers, and
#link("https://arxiv.org/abs/dg-ga/9510005")[Montgomery §1.1] on
reconstruction. Here §3 supplies the section instead of assuming a
trivial bundle, and no line integral of an unknown orbit is evaluated.

*Independence.* Set $L=partial_theta K$, $F=(L,U K)$ and
$A=f'(K)-nu U$. Then $D F=A F$ by differentiation and equivariance.
Any constant linear dependence at one phase is transported along
its dense line and hence holds identically. Applying the derivative
of squared distances kills the rotation and gives a direction
annihilating the whole distance map. The Fourier support assumption
kills that direction, also after passage to the finite cover. Since
$U K!=0$, the last coefficient vanishes too. Thus $F$ has a uniform
left bound. No instantaneous rank assumption on the distance
derivatives was used.

If $nu$ is a rational combination of the base rates, another common
integer cover absorbs $R_(nu t)$ into an analytic immersed
parameterization of the inertial motion. Its frequency ratio
in dimension two is unchanged. Its tangents are independent by
the same support argument. This gives a second, inertial search
branch. The algorithm need not decide any resonance exactly.

#pagebreak()
= Transporting the launch constraints

For the two-shape-frequency result, use the inertial branch in the
resonant case. The original list then vanishes on the inertial
torus. Its kernel has constant rank by cofactor transport and
density; the uniform real bound extends to all phases by continuity
at each fixed duration. Apply #boxes directly. In the independent
case use the rotating branch below.

Adjoin the three reciprocal lengths as in #rows §2. On the lift let
$cal(D)$ be the Newtonian derivation and $cal(U)$ infinitesimal rotation
(zero on the reciprocals). For each entry of the exact polynomial
list $g$ take all sine and cosine coefficients in the finite series
$g(R_phi x,u)$, where $u$ now denotes reciprocals. Call the stack
$g_*$. All coefficients are algebraic because the axis is algebraic.
When $nu$ is independent, the entire product torus is visited densely
in phase. Thus the stack vanishes at launch and on $K$ lifted to
the reciprocal graph. It includes the original rows by summation
at angle zero.

*Exact checks.* The stack is stable under rotation by constant
linear combinations, so $cal(U)g_*=V g_*$. Since $cal(D)$ commutes
with rotations, taking Fourier coefficients of the original cofactor
equation gives $cal(D)g_*=W g_*$ by finite convolution with the
rotated polynomial cofactors. Both identities and the launch zeros
can be checked exactly without knowing $nu$. Consequently the stack
is valid for the field $f_mu$ at *every* trial rate $mu$, with
cofactor $W-mu V$. Enumerate lists with these two identities. No
arithmetic assumption on the trial relative to the true rate enters.

Restrict to the physical graph before differentiating. Write $G_*$
for the physical gradient at $K$, $V_*=ker G_*$. Both $L$ and $U K$
are killed. The stack and hence its kernel transform covariantly
under rotations. The moving-frame transport on that kernel is the
inertial transport with the rotations at the two ends undone. On
the physical orbit the rotated kernel is contained in that of the
original list. Thus the polynomial bound holds and extends to all
base phases by constant rank and density. No claim that the
original, unsaturated list was rotation invariant is needed.

For the maximal ranks in §7 we can use the rotating branch even
in resonance, taking only visibly rotation-stable constraints.
For negative dates change the signs of the physical field, base
rates and drift together before damping.

#pagebreak()
= Finding and checking the rotating trial

Solve the equations of §4 with $g_*=0$ on the physical graph and
the launch row, varying the Fourier coefficients, $omega$ and $nu$
simultaneously. Write $H$ for a box variation and $v=(v_0,a)$
for the changes in base frequencies and drift. Along the base line
let $y=H+t F v$. With $B=A-kappa G_*^top G_*$,
$ dot(y)=B y+(D-A)H+F v+kappa G_*^top G_* H. $
Here $D F=A F$ and $G_* F=0$. In particular the new column has
the *plus* sign in the residual. By #metric §2 a sufficiently
large fixed integer $kappa$ gives polynomial forward growth on
the full space from the kernel bound. Variation of constants on
the proof interval $ell=max(1,C (2n+1)^s/Delta_n)$ therefore
bounds $y$ by $op("poly")(ell)$ times the sup residuals and launch
variation.

The degree-one Gram estimate of #torus §3 applies to $H+t F_n v$,
where $F_n$ is truncated to width $n$. Its linear coefficient
controls *all* of $v$ by §4. Truncation there costs
$O(ell exp(-c n)norm(v))$; residuals through $2n$ lose at most a
polynomial factor plus an exponentially small operator tail, as in
#rows §5. Absorb since $log ell=o(n)$. The rectangular derivative
thus has least singular value $>=exp(-o(n))$. No divisor contains
$nu$. The added bilinear term has polynomial second derivative
bound. The rounded Newton and seed search of #torus §§4–5 gives
exponential accuracy on one branch on a fixed narrower strip.

*Finite verification.* For rational trial $mu$ the exact comparator
is $R_(-mu t)x(t)$, with the correct initial state and field
$f_mu$. Thus one never has to assume the guessed drift correct
or charge its error separately. For $s=2$ use #boxes §§2–6 on
the trial of this field, including the checked cofactor rows of §5.
Coefficient errors from the added linear term are exponentially
small on the good branch. The angle advances, including the
lattice tests, involve only the two base rates. One can use rational
turn rates for the trials, enclosing $2pi$ in all residuals. Restore
the rotation by binary range reduction, with logarithmically many
extra bits in the date magnitude. Orthogonality preserves the error.
Interleave the inertial and rotating branches; all acceptances are
checked independently. The center drift and fixed algebraic linear
coordinate conversions cost polynomial work as before.

#pagebreak()
= Counting what remains in the spatial problem

The moving-frame field is Hamiltonian: subtract $nu$ times the
component of angular momentum along the chosen axis from the
Hamiltonian. The columns of $L$ are isotropic by constancy of their
pairings along the dense flow and exactness on the coordinate
two-tori. They pair to zero with $U K$ because the axial momentum
is constant. Thus $F$ gives $s+1$ independent isotropic columns.

*Planar.* Work in the exact invariant plane at launch. Plane
membership and the reduced initial state are algebraic. The
centered dimension is eight, so $s<=3$. At equality $F$ is
Lagrangian, with no extra constraints. Use the two-monitor check
of #rows §§3–5 with this frame in place of the tangents. This
change of frame is justified in
#link(prev+"paper/restart-tube.pdf")[Restartable tubes §10].

*Spatial.* At nonzero spin use the two transverse spin rows. They
vanish on $K$ and are rotation stable. Their bracket is the axial
spin up to sign, nonzero. Their common kernel $V$ is symplectic
of dimension ten and contains $F$, so $s<=4$. At equality $F$
is Lagrangian in $V$. Again the checked frame is just the trial
tangents and rotation; the exact launch stack and its left bound
give the two-monitor check. In either equality case, the kernel
growth used in §6 follows automatically: the pairings with $F$
are constant and control the component complementary to $F$ in
the kernel, while its frame coefficients have bounded derivatives
times that component. Thus growth is at most linear. The trial
frame defect is obtained by differentiating the field residual or
applying $U$ to it. This proves the maximal cases of §1, including
resonance.

#note[
*R14b.* In rank three with three independent shape frequencies,
$I=im F$ has dimension four. For the two transverse rows the
symplectic quotient $(V inter I^(perp Omega)) slash I$ has dimension
$10-2 dot 4=2$. Can one certify its products affordably from the
real polynomial bound and the shape arithmetic? A rotation-stable
list of launch identities vanishing on $K$ with Poisson rank four
and $G_* F=0$ already suffices by #rows §3: the maximum isotropic
dimension is then four.
]

The quotient count is for those specific rows. Additional exact
relations may remove variations on which growth would otherwise
be large. Without such removal, the strip test of #boxes §5
requires width about $N^(-1/2)$ up to logarithms. The following
comparison concerns that test only.

#pagebreak()
= Why a wider strip needs more than Hamiltonian structure

Use the analytic trace-free plane equation of #boxes §§7–9, relying
on #link("https://web.ma.utexas.edu/users/koch/papers/skewunivers/skewunivers4.pdf")[Koch,
Thms 2.2–2.3]. Its section is conjugate by a fixed analytic gauge
to the critical zero-energy almost Mathieu factor with inverse
golden mean $alpha$. It has uniform polynomial real growth. Adjoin
one passive angle so the section translation is $(alpha,gamma)$.

*Arithmetic.* Almost every $gamma$ gives the polynomial lattice
bound of #boxes §2. At scale $j>=1$ a nonzero scaled vector shorter
than $j^(-2)$ requires, up to sign,
$ 1<=n<=2^(2j) j^(-2), quad
 "dist"(n alpha,ZZ), "dist"(n gamma,ZZ) <=2^(-j) j^(-2). $
The first-coordinate circle points have separation at least
$c j^2 2^(-2j)$ by bounded type, so at most $O(1+2^j j^(-4))$
indices qualify. For each, the last condition has measure at most
$2^(1-j) j^(-2)$. The union bounds sum. Thus eventually the shortest
length is at least $j^(-2)$ almost surely. In a reduced basis of
a unimodular lattice in fixed dimension this gives polynomial
column bounds: in the Siegel set the triangular coefficients are
bounded, the last diagonal is bounded below by the shortest length,
and successive diagonals satisfy $a_i>=c a_(i+1)$ with product one
(#link("https://arxiv.org/abs/math-ph/0509007")[Khanin–Lopes Dias–Marklof §2.4],
row convention). Exclude the countable resonances too.

*Finite products.* The top left entry of the $N$-step product has
Fourier coefficient of modulus one at mode $-N$: only the product
of the extreme cosine terms contributes. At height $y>0$ its sup
is at least $exp(2pi N y)$ by coefficient extraction. The analytic
gauge and inverse cost a fixed factor on a narrower strip. Compare
#link("https://arxiv.org/abs/0905.3902")[Avila, Appendix A, Thm 10].
Taking $y=N^(-1/2)/q(log N)$ defeats every proposed polynomial
$q>=1$ in the strip bound.

This occurs even as a normal equation of a three-frequency torus:
in angle-action variables in turns and a canonical normal pair
$w$, use $H=omega dot I+ frac(1,2) w^top (-J_0 B(theta))w$, where
$omega=(1,alpha,gamma)$, $J_0$ generates Hamilton's equations on
the pair and $B$ is the suspended trace-free generator. The matrix
is symmetric, and at $I=w=0$ the normal equation decouples. The
passive angle makes this easy by a different table. This is neither
a Newtonian counterexample nor a lower bound on prediction.

#pagebreak()
= A directional test for three shape frequencies

Return to §7's spatial case $s=3$. Use the two transverse spin rows
in the rotating frame. Choose a section of the shape flow with two
remaining coordinates $(x,y)$ in turns and advance $beta$ per crossing.
Assume #boxes §2's polynomial basis bound for *just* $beta_x$.
Retain the subexponential divisor condition on *all three* base rates.
Fixed integral changes of angle basis can be included in the search.

Let $M$ be the one-turn map of the two-dimensional quotient in §7.
Use the analytic orthogonal representatives inside $V inter I^(perp Omega)$
perpendicular to $I$, extending by zero on their orthogonal complement.
This gives periodic matrices even without a global basis of the
quotient. They compose correctly. Assume $Z=C(1+N)^b>=1$ bounds
all forward products of lengths through $N$ at every real phase,
including the empty identity.

#note[
*Sufficient condition.* For every large $N$, suppose some real matrix
trigonometric polynomial $P=P_N$ of degree and real sup norm at most
$q(log N)$, for fixed polynomial $q>=1$, satisfies
$ norm(partial_y M - (P compose tau) M + M P)_infinity
    <= N^(-b-3), quad tau(x,y)=(x,y)+beta $
on real phases. Then the conclusion of §1 also holds here.
Section 11 shows why the forward hypothesis covers both signs.
The search does not need $P$. For example an exact analytic
solution suffices by truncation, including a map
$M=(S compose tau) M_0(x) S^(-1)$ in a fixed space with analytic
invertible $S$: take $P=(partial_y S) S^(-1)$ before truncating.
]

*Only two endpoint terms.* Write $E$ for the displayed defect.
For a product of length $n$ the derivative is the final endpoint
multiplier $P(tau^n theta)$ times the product, minus the product
times $P(theta)$, plus the sum with one factor replaced by its
translated $E$. This is Leibniz's rule: interior terms cancel.
Compare the exact continuous identity in
#link("https://arxiv.org/abs/2004.05791")[Krishnaswami–Vishnu, (63), Appendix D].

For real $x$ the norm of $P$ on a $y$ strip of width $c/(1+q(log N))$
is polynomial in $log N$ by coefficient bounds. So is that of $E$
by fixed analyticity of $M$. Interpolating from the real estimate
to relative depth $1/log N$ by three-lines gives
$norm(E)<=N^(-b-2)$ there for large $N$. Denote this last bound
by $epsilon$ and a polylogarithmic bound for $P$ by $K_0$.

#pagebreak()
= A thin box in just one coordinate

Narrow the last strip to depth $h<=1/(16(1+K_0))$, still inverse
polynomial in $log N$. If the maximum product norm first reaches
$2Z$ at some absolute depth $t<=h$, integrate the derivative in
§9 along the vertical segment to a maximizing point. Its norm
there is at most
$ Z+h (2 K_0 (2Z)+N epsilon (2Z)^2)<2Z $
since $N epsilon Z<=1$ eventually. This contradicts first doubling.
At fixed such $y$, apply three-lines in $x$, using the crude
$exp(O(N))$ bound on a fixed $x$ strip. At depth $c/N$ all
products still have polynomial norm. This derivation does not
require a periodic integrating factor for $P$.

*From the quotient to the verifier.* On the section, homogeneous
transport in $V$ has invariant flag $I subset.eq V inter I^(perp Omega)
subset.eq V$. The first diagonal block has the frame $F$ and the
last has the conserved pairing coordinates $F^top Omega$.
Both have bounded products on a fixed narrow complex strip by
analytic continuation of the frame, pairing and bounded left or
right inverses. Use transpose rather than conjugate transpose for
the continued projections. The damped complement of $V$ has
exponential decay on such a strip by #metric §2. All off-diagonal
one-step blocks are bounded. In products there are at most three
strict block changes, so summing their possible indices preserves
polynomial bounds on the two widths. This proves the estimate for
the full auxiliary map used at trials.

*Table and cost.* Use #boxes §§2–6 with the scalar active ratio
$beta_x$, $L_j=2^j$, $rho_j=2^(-j)$. For every stored label keep
the same polynomial box in $x$, but append a $y$ interval of radius
$1+J-j$ centered at zero, $J$ the top level. For a child starting
after $k$ turns add the fixed rational trial shift $k beta_y$
reduced modulo one to within a turn. The child has one extra turn
of room. Its translated arguments therefore stay inside, and
periodicity makes the product identity exact for the true trial
maps, even though their stored approximants are not periodic.
For arbitrary starting phases choose lifts of free $y$ coordinates
within one turn. No additional labels or cuts are needed.

At $N=max(2,R L_j)$ the box-to-strip ratios in both coordinates
are polynomial in the input length. The rational trial perturbation
argument of #boxes §5 applies to both shifts, and tensor Chebyshev
compression and independent real checks carry over verbatim in
fixed dimension. In particular there is no resolution supplied as
advice (compare #link("https://arxiv.org/abs/1102.2461")[Huguet–de la Llave–Sire, Algorithm 1]).
This gives the forward table. We still need the reverse estimate
and the real growth used by the search in §6.

#pagebreak()
= Why the forward pair suffices for signed dates

The inverse of a symplectic matrix is its symplectic adjoint.
Here the two endpoint spaces can differ and their representatives
in ambient coordinates have a large kernel. We transfer the bound
itself, rather than a differential equation for a backward correction.

At phase $theta$ let $p$ project orthogonally onto the representatives
of §9. The form $J_0=p^top Omega p$ is nondegenerate on their range:
in the symplectic space $V$ the radical of $V inter I^(perp Omega)$
is exactly $I$. The inverse of the restricted form, extended by zero,
is
$ L_0=(J_0+1-p)^(-1)p, quad L_0 J_0=p. $
The first inverse exists since the matrix is block diagonal with
the restricted form and identity as blocks. Everything here is
real analytic by constant rank. Compactness gives bounded analytic
continuations to a common fixed strip. The same applies to the
endpoint projector $q$ and form $J_1$ at $tau^n theta$, uniformly
in $n$, since the translation is real.

Let $A$ be a forward product of positive length $n$ and $B$ the
backward product starting at its endpoint, both on representatives.
Symplectic transport preserves the induced pairing since changing
a representative adds only a radical vector. Therefore
$ A^top J_1 A=J_0, quad A B=q, quad p B=B, quad J_1 q=J_1. $
It follows that
#note[
$ B=L_0 J_0 B=L_0 A^top J_1 A B=L_0 A^top J_1. $
This identity continues analytically. In Euclidean operator norm
the backward product costs at most a fixed constant times the
forward one on the same strip, after intersecting with the fixed
strip of the endpoint matrices.
]

Thus §10's two widths work also for reverse time. The lattice
condition is invariant under changing the sign of the advance.
Apply the flag argument separately for each sign, adding damping
*after* choosing the sign. In particular the real bound on the
pair gives real polynomial growth on $V$ in both directions:
there are at most two strict block changes within $V$, and the
partial turns at both ends have bounded duration. This supplies
§6's search estimate and completes §9. We used no inverse of a
damped product or of a trial.

The same argument applies for two distance frequencies with the
planar space or the spatial transverse spin kernel. There the
residual has dimension two or four respectively; forward real
polynomial growth on it suffices with §1's lattice hypothesis,
using #boxes §5 directly. For three spatial distance frequencies
it remains open whether forward real polynomial growth alone,
with the stated arithmetic, suffices for a short certificate.
