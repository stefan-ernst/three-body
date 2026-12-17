#let title = [Predicting a frequency cluster without resolving it]
#let prev = "https://github.com/stefan-ernst/three-body/blob/8957e4aa098531cee1e5742a8caf1f8dcce50804/"
#let cells = link(prev+"paper/capped-date.pdf")[Capped date]
#let blocks = link(prev+"paper/coefficient-blocks.pdf")[Blocks]
#let torus = link(prev+"paper/pinned-torus.pdf")[Pinned torus]
#let ink = rgb("#14273b")
#let accent = rgb("#12625d")
#let muted = rgb("#596a76")
#set document(title: title, date: datetime(year: 2026, month: 12, day: 17))
#set page(paper: "a4", margin: (x: 23mm, top: 23mm, bottom: 22mm),
  header: context {
    set text(size: 8.5pt, fill: muted)
    [DIRECT THREE-BODY PREDICTION #h(1fr) CLUSTER WINDOW  ·  VERSION 1]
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

#text(size: 19pt, weight: "bold")[#title]

= The result and the price of the promise

Take one fixed rational spatial launch with positive masses, $G=1$,
and an ordinary future. Subtract free center drift. The question is how
to evaluate the combinations of a single coordinate's derivatives in
#link(prev+"research/R10.md")[R10] when the derivatives themselves
are too large to write. Section 2 cancels them as a formal identity on
*every* ordinary germ. Sections 3–7 price evaluation on a subclass.

#note[
*Conditional theorem for review.* Assume the bounds below. Given only
the launch, the bounds, a rational date $T>=0$ of bit length $H$ and
precision $p$, compute the contracted list and hence all labeled
positions and velocities to absolute error $2^(-p)$ in bit work and
space polynomial in $1+H+p$ for fixed launch and bounds. No spectrum,
sample, chart of a torus or stability of nearby launches is required.
]

*Compactness.* Fix an integer $B>=2$ bounding centered positions,
speeds, reciprocal pair distances and the absolute values of the
centered scalar signals in §2 on the ray. Enlarge it freely.

*Spectral promise.* Fix an integer $b>=1$ and an integer polynomial
$W=W(q)>=1$ with nonnegative coefficients. For each integer $q>=1$ and
each signal $f$, assume the existence of a finite sum
$ S(t)=sum_j c_j exp(i lambda_j t), quad
  sum_j abs(c_j)<=B, quad abs(lambda_j)<=W, quad
  abs(f(t)-S(t))<=2^(-q) quad (t>=W). $
The frequencies are real. Each closed interval of length $1/W$ contains
at most $b$ of them. Lines can be arbitrarily close. The lists may
change with $q$; no common lattice or bound on the number of base
frequencies is stipulated. Reversal gives the other sign under the
corresponding promise.

This is a quantitative input class. The finite checker uses the
promise; it does not certify an infinite tail from a fit. Section 8
derives the bounds for motion repeating up to rotation given just
an upper bound for a promised return time. There is also a version
for analytic Diophantine tori with no transverse hypothesis. The
calculation compresses information from a window of polynomial length
in the *bit budget*, not a sequence of returns out to the date.

#pagebreak()
= Cancelling before expanding

On the ordinary launch germ write $D u={u,H_0}$ for differentiation
by the Newtonian Hamiltonian $H_0$, with braces denoting the canonical
Poisson bracket. Write $E_t=sum_(n>=0) t^n D^n/n!$. Jacobi gives
$ D^n {u,v}=sum_(k=0)^n binom(n,k) {D^k u,D^(n-k) v}. $
Thus $ {E_t u,E_t v}=E_t {u,v} $ *coefficient by coefficient*. The
same holds for products by Leibniz. For a nested expression start
with the innermost pair. Rotation generators and the Hamiltonian are
unchanged by $E_t$. Substitution of any launch-independent formal
clock with zero constant term preserves the result.

Apply this to the #link(prev+"research/R1.md")[R1] scalar
$E_t q_(0,1)$. Rotation brackets give the other components of body
zero; time brackets give its momentum and acceleration. Bracketing
with $E_t (v dot p_0)$ now just means applying the ordinary probe
derivative $v dot partial_(q_0)$ *before* taking the Lie series.
Subtract center motion only after these canonical operations.

For the two sources set $r_j=q_j-q_0$, $u_j=r_j/norm(r_j)^2$,
$a_j=m_j/norm(r_j)$. For each coordinate plane with unit axes $e,h$
and normal $n$, let $x_j=(e+i h) dot u_j$ and $l_j=n dot u_j$.
By differentiating the inverse length as in R1 the six source signals
are $E_t$ applied to
$ sum_j a_j x_j^k quad (1<=k<=4), quad
  sum_j a_j l_j, quad sum_j a_j l_j x_j. $
Include their $D$ derivatives and the centered body-zero quantities
above. At equal source masses, the symmetric tag of #torus §10 is
the mass derivative of $(m_1-m_2) E_t x_1$ at the tie. Contract this
first: only $E_t x_1$ survives. Use that expression on all planes,
even if the two-root representation is singular at launch. It gives
the required tag wherever the plane is usable at readout.

*Coefficient realization.* Adjoin $d_(i j)=1/norm(q_i-q_j)$, with
$ dot(d)_(i j)=-d_(i j)^3 (q_i-q_j) dot (v_i-v_j). $
The centered dynamics and all signals just listed are polynomial in
these variables, with fixed degree. Hence each required formal series
is obtained by polynomial substitution into the ordinary launch
recurrence. Uniqueness gives the actual signal on continuation. There
are no launch tangent columns. The recurrence uses auxiliary phase
coefficients; it is not a scalar-only recurrence. No physical state
at the requested date is needed as input.

#pagebreak()
= Local moments from the launch

Fix one signal and $q$. Write $d=2b-1$, $a=1/(16W)$ and take the grid
$g in (a/q) ZZ$ through $abs(g)<=W+a/q$. There are at most
$G=32q W^2+3$ points. At each grid point form the $d+1$ numbers
$ I_r(g)=integral_0^infinity a exp(-(a+i g)t)
  frac((a t)^(r-1),(r-1)!) f(t) dif t, quad r=q,...,q+d. $
The real envelope has integral one. For a pure line put
$ x=(lambda-g)/a, quad z(x)=(1-i x)^(-1). $
Integration by parts gives response $z(x)^r$. Thus all these numbers
are nearly power moments on one small interval. No differentiation
of measured data is involved.

*Error ledger.* Replace $f$ by its promised sum. Before $W$ the
envelope mass is bounded by $(a W)^r/r!<=16^(-r)$; the two signals
there are at most $B$ each. From $W$ on the error is at most $2^(-q)$.
Discard terms with $abs(x)>4$: since $abs(z)<=1/4$ there, this adds at
most $B 4^(-q)$. The retained real-frequency interval has length
$8a<1/W$. With $I$ computed to complex absolute error $2^(-q)$
by §§6–7, the resulting dyadics $Y_j$ satisfy
$ abs(Y_j-sum_l w_l z(x_l)^j)<=E, quad E=(3B+2)2^(-q),
  quad 0<=j<=d, $
for at most $b$ terms with $abs(x_l)<=4$ and
$w_l=c_l z(x_l)^q$. In particular $abs(w_l)<=B$.

*Find any fit.* Use $b$ slots including zero weights. Require these
same boxes and complex error at most $E$. Feasibility follows above.
The common high power has been absorbed in the weights. Clearing
positive denominators $(1+x_l^2)^d$ and squaring complex norms gives
fixed-size real polynomial tests of degree depending only on $b$.
Bisect variable boxes, keeping a feasible half by real quantifier
elimination (#link("https://arxiv.org/abs/1409.1534")[Basu, Thm 2.27]).
Keep *all* prior restrictions. There is no comparison of close roots.
After polynomially many bits the dyadic midpoints pass the relaxed
moment tests with $2E$ by the explicit Lipschitz bound
$b(2+2B d)$ per maximum real coordinate error on the boxes, since
$abs(z)<=1$, $abs(z')<=1$. Use rectangular weight boxes with each
component at most $B$ for the rounding. The checker needs only these
dyadic tests. This is polynomial for fixed $b$, not uniformly in $b$.

#pagebreak()
= Extrapolate the cluster, not its nodes

Make a nonnegative partition with a compactly supported $C^d$ function
$chi$. On $[0,1]$ let
$ chi(u)=frac(integral_u^1 v^d (1-v)^d dif v,
                    integral_0^1 v^d (1-v)^d dif v). $
Reflect evenly and put zero outside $[-1,1]$. The derivatives through
order $d$ join because the density vanishes to order $d$ at both
ends. Symmetry gives $chi(u)+chi(1-u)=1$ on $[0,1]$. Therefore
$sum_g chi(q(lambda-g)/a)=1$ throughout the promised band.

At grid point $g$ and with the local *fitted* list return
$ sum_l w_l chi(q x_l)(1-i x_l)^q exp(i(g+a x_l)T). $
Sum over $g$. For the true local lists this gives exactly $S(T)$:
the common window power cancels and the partition counts each line
once. A fitted line need not agree with any true line, and neighboring
fits need not even be consistent. The following bound is the reason.

#note[
*Moment test.* Take the signed difference of two lists, supported on
at most $d+1$ nodes in $[-4,4]$, and call its weights $w$. Suppose
$abs(sum w z^j)<=epsilon$ for $0<=j<=d$. For a function $F$ on these
nodes having a Newton interpolant of degree at most $d$ with knots in
that interval and coefficients at most $C$ in modulus,
$ abs(sum w z^d F(x))<=7^d C epsilon. $
]

For degree zero this is the constant moment. Write the interpolant
as $c+(x-y)P(x)$ at its first knot. Use
$ (x-y)z=(-i-y)z+i. $
The shifted weights $w(x-y)z$ thus have moments through degree $d-1$
bounded by $6epsilon$. The constant term costs $C epsilon$ and
induction gives the assertion. Combine repeated knots before
interpolating and pad with zero coefficients if necessary. The
interpolant is never computed.

Apply this to the actual minus fitted list with $epsilon=3E$ and
$ F(x)=chi(q x)(1-i x)^(q+d) exp(i(g+a x)T). $
The extra $d$ powers cancel the $z^d$ in the lemma. Only *smoothness*
of this test is needed. There is no lower bound on within-window
separation, on amplitudes or on the true signal at any time.

#pagebreak()
= Precision, stopping and a sharp local loss

Take $M_d>=1$ bounding the first $d$ derivatives and value of $chi$
by absolute polynomial coefficient sums on its pieces. On the support
$abs(x)<=1/q$ we have $abs(1-i x)^(q+d)<=3 dot 2^d$. Differentiating
the power $j$ times costs at most an extra $(q+d)^j$. The product
rule bounds every Newton coefficient of §4 by
$ C=6 dot 2^d M_d (1+2q+d+a T)^d. $
Indeed a real divided difference of order $j$ is bounded by the
supremum of the $j$th derivative divided by $j!$; apply separately
to real and imaginary parts. Thus for $T>=W$ the total error before
rounding is at most
$ 2^(-q) + 3G 7^d C E. $
Choose the first $q$ making this less than $2^(-p-2)$ for the
requested signal precision. For fixed bounds this occurs by
$q=O(1+p+H)$, since $W$ is polynomial and $T<=2^H$. If $T<W$
instead, use the ordinary one-sided series of §6 directly at
$1-exp(-kappa T)$; §7 prices this case as well.

Each output summand can be evaluated to $2^(-p-2)/(b G)$ by
rational powers, polynomial evaluation and ordinary range reduction
with polynomial precision. In particular $chi$ has rational pieces
and the arguments in the fitted list are rational. Use extra bits
for fixed vector norm conversion. For the full state apply R1's
simple-root inversion with the best certified coordinate plane.
Section 2's mass tag identifies the label at a tie. The determinant
bound of #torus §10 and compactness give a fixed guard charge at
fixed launch, apart from center restoration (exact rational drift).
Increase precision until the intervals certify.

*Local lower bound.* Fix $a,q$ and use a grid center zero. Take
$d+1$ nodes $x_l=l pi/(a T)$ for $0<=l<=d$ and signed line amplitudes
$(-1)^l binom(d,l) 2^(-d)$. Split even and odd terms into two lists
with positive amplitudes, $b$ lines each. For large $T$ all nodes lie
in the support. Their moment differences are order $O(T^(-d))$:
these are $d$th differences of $z^(q+j)$ with step $pi/(a T)$,
by repeated integration of its derivative. Yet the local date tests
differ by a quantity tending to one, since the phase is $(-1)^l$
and $chi(q x_l)$ tends to one. The exponent $d$ in the date loss is
therefore necessary for this moment interface at fixed window order.
These are test signals, not a family of Newtonian launches.

#pagebreak()
= Evaluating a window at the disk boundary

It remains to pay for the integrals, including the infinite tail.
Use centered coordinates and the three reciprocal lengths from §2.
At each $g$ append the real and imaginary parts of the chain
$ U_j(t)=exp(-(a+i g)t) (a t)^j / j!, quad 0<=j<q+d, $
and accumulators $Y_r$ initially zero:
$ dot(U)_j=-(a+i g) U_j+a U_(j-1), quad U_(-1)=0, quad
  dot(Y)_r=a U_(r-1) f. $
Only $U_0$ starts at one. The limit of $Y_r$ is $I_r(g)$. The
polynomial field has fixed degree and polynomially many terms and
variables. On the real ray $sum abs(U_j)<=1$ and $abs(Y_r)<=B$.

Divide the entire state by an integer $K$ making its Euclidean size
at most $1/2$ by the preceding bounds. Put
$ tau=kappa t=-op("Log")(1-x), quad C(x)=sum_(n>=0) c_n x^n. $
Choose an integer $kappa>=1$ such that the scaled field $P$ in
$tau$ time satisfies
$ sum_alpha (1+abs(alpha)) 2^abs(alpha) norm(P_alpha)<=1/16. $
This is effective by monomial sums, with $K,kappa$ polynomial in
$q,W$ for fixed launch and bounds. Complexify the real coordinates.
As in #cells §§3–4 the field and derivative are small on the ball of
radius two; disks of radius three about the real forward ray in
$tau$ glue by uniqueness. Thus throughout the unit disk in $x$ and
disks of radius $abs(1-x)/8$ about its points the scaled solution has
norm below one. Its recurrence uses only launch coefficients:
$ n c_n=[x^n] frac(x,1-x) P(C(x)). $

*Extra decay of the integral coordinates.* Use the unscaled
accumulator $Y$ and write $rho=abs(1-x)$, $alpha=a/(2kappa)<=1/2$.
On the open unit disk $Re t>=-1/kappa$, $abs(Im t)<=2/kappa$.
The explicit chain gives
$ abs(U_j)<=2^j exp((2abs(g)+2a)/kappa) rho^alpha $
by $s^j/j!<=2^j exp(s/2)$ for $s>=0$ and
$abs(t)<=Re t+4/kappa$. The same estimate holds for the conjugate
chain in the complexified real system. Bound $f$ and $dot(f)$ by
monomial sums on the scaled ball. Since
$ Y''(x)=frac(dot.double(Y)/kappa^2+dot(Y)/kappa,(1-x)^2), $
we get $abs(Y''(x))<=L rho^(alpha-2)$ with an explicit upper
bound $L>=1$ of polynomial bit length. Here dots denote physical time.

#pagebreak()
= Summing without a sample at any physical date

Let $y_n$ be the unscaled coefficients of one accumulator. For $n>=2$
take the circle of radius $r=1-1/n$. On $abs(theta)<=pi$,
$ abs(1-r exp(i theta))^2 >= n^(-2)+2 theta^2/pi^2. $
The angular mean of $rho^(alpha-2)$ is at most $4 n^(1-alpha)$:
scale $theta$ by $pi/(sqrt(2)n)$ and bound the resulting integrand by
one up to one and by $u^(-3/2)$ afterwards. Extract coefficient
$n-2$ from $Y''$. Using $r^(-(n-2))<=4$ gives
$ abs(y_n)<=32 L n^(-1-alpha), quad
  sum_(n>=N) abs(y_n)<=64 L N^(-alpha)/alpha quad (N>=2). $
Absolute convergence and the radial limit now give the exact formula
$ I_r(g)=sum_(n>=0) y_n. $
Choose $N=2^s$ with the displayed tail below $2^(-q-3)$ by rounding
logarithms up. Thus $s$ is polynomial in $q,W$ and the fixed bounds.
The sum at one is a coefficient functional; neither a physical time
mesh nor a frequency estimate from trajectory samples is used.

*Finite cost.* Apply #cells §4 and #blocks §§3–5. On each of at most
$64s$ cells, test the undivided recurrence against binomial polynomials
of the index. Two current unknowns start too late to enter the tested
range, so this is one linear system per cell. The analytic bounds of
§6 give the same forward-difference tail, multiplier norm and contraction
as for the one-sided cells. The dimension now grows: the Euclidean field
and derivative bounds were imposed by a sum over *all* monomials, so
Parseval and the error estimates are dimension independent. For sequence
error $2^(-l)$ use degree budget $l+2s+3c+20$ for $c$ cells. Take
$l=q+s+ceil(log_2 K)+10$ to pay for summing at one by Cauchy–Schwarz,
unscaling and complex conversion.

Only polynomially many coordinates, monomials and systems occur.
Round seed and basis coordinates with the additional logarithm of the
coordinate count in the precision budget of #blocks §5. Products of
fixedly many shifted fractions give polynomially many terms. Binomial
sums, matrix minors, operands and stored data have polynomial bit length.
Replaying the rational solves with the stated bounds is a polynomial
check under the promise. For $T<W$ the disk depth is $O(1+kappa W)$;
truncate by the ordinary geometric tail with bounded coefficients
and evaluate as in #blocks §5. Argument rounding costs only polynomial
bits by the differentiated geometric majorant. This completes §1.

#pagebreak()
= Relative returns and unstable tori

*A single return bound.* Assume the centered state returns after
some $0<P<=P_0$ up to one proper rotation of all positions and
velocities, with labels fixed, and has no collision through this
return. Only the integer upper bound $P_0$ and this promise are
needed. By uniqueness the rotation repeats in both directions.
Enclose the compact segment through $P_0$ once from launch to bound
positions, speeds and reciprocal gaps. For example use the finite
interval certificate of #link(prev+"ThreeBody/ClippedDomain.lean")[`ClippedDomain`]
with increasing precision and subdivisions until gaps separate.
This setup is charged and constant for fixed launch and $P_0$.
Alternatively the coefficient tube of #cells §§4–5 bounds the entire
segment, including scaled reciprocal lengths. The same bounds extend
by rotation; take invariant Euclidean norms and bound the signals
by monomial sums.

About the unknown rotation axis each vector has circle weights
$-1,0,1$. The signals have weights at most four: lengths are invariant,
the largest moment uses four vector factors and time differentiation
commutes with rotations. Decompose each signal into its at most nine
weight components by circle averaging. They obey
$ f_m(t+P)=exp(i m phi) f_m(t), quad abs(m)<=4, $
where $phi$ is the rotation angle. Hence each has one frequency comb
$(2pi k+m phi)/P$. No basis of frequencies is needed.

The compact polynomial system gives a fixed physical strip
$abs(Im t)<=sigma$ with effective uniform bound $C$ for each component
by complex disks as in §6, also after real rotations. For a comb line
$lambda$ integrate $f_m(t)exp(-i lambda t)$ over one period and
divide by $P$. Shift by $-i sigma$ for positive frequency and the
opposite for negative. Vertical sides cancel exactly. Thus every
coefficient is bounded by $C exp(-sigma abs(lambda))$, independently
of a lower period bound. The Fourier representation follows by
demodulating to a periodic analytic function. With spacing at least
$h=6/P_0$, the total tail beyond $W$ is at most
$18C exp(-sigma W)/(1-exp(-sigma h))$. Increase $B$ for the total
sum and take affine integer $W(q)$ with tail below $2^(-q)$ and
$1/W<h$. This proves §1 with $b=9$ even at exact resonance. Period,
angle and transverse multipliers need never be estimated.

*Diophantine tori.* Given a bounded analytic ordinary embedding on
a known positive strip with gap and norm bounds, a frequency size bound
and $abs(k dot omega)>=gamma norm(k)_infinity^(-nu)$ for nonzero
integer $k$, truncate the signals at index $O(1+q)$ by strip decay.
Their frequencies have polynomial size and inverse-polynomial
separation by applying the inequality to differences. Thus $b=1$
works. Only bounds on the embedding are used, not its values.

#pagebreak()
= What the result does and does not certify

The relative-return corollary includes the unstable rational unit
rotation of #torus §9 with $P_0=7$. Its existence and period bound
follow directly from the launch forces. The example is a consistency
check on the scope: the raw jet output obstruction applies to this
very launch. Nothing in the window argument uses its explicit solution.
The argument also permits a transient. If a signal differs from one
of the preceding sums of combs by at most $C exp(-c t^beta)$ for
positive known $C,c,beta$, enlarge $W$ by a polynomial to pay for
this term and use one extra bit on the comb tail.

The #link(prev+"research/R9.md")[R9] test and this one have different
assumptions. R9 needs no supplied spectral bounds and checks a finite
date independently of the torus hypothesis, but its cost proof uses
control of variations. Here the variations are absent. The arithmetic
is checkable given bounds on the true signal. A successful local fit
alone cannot verify those bounds on the future. We do not infer that
an arbitrary rational launch returns, lies on a torus, or has a discrete
spectrum. Persistent irregular motion remains open.

*Relation to earlier work.*
#link("https://arxiv.org/abs/math/0305364")[Laskar] and
#link("https://doi.org/10.1016/j.physd.2022.133344")[Luque–Villanueva]
use windowing and frequency refinement. Compare also
#link("https://arxiv.org/abs/2205.09496")[Tong–Li] on fast weighted
averages and #link("https://arxiv.org/abs/0912.2437")[Daubechies–Lu–Wu]
on reassignment. #link("https://arxiv.org/abs/1306.1097")[Batenkov–Yomdin]
consider decimated Prony systems;
#link("https://arxiv.org/abs/1809.00658")[Batenkov et al., Thm 3.2]
price conditioning of clustered Fourier matrices. Here the test
function is interpolated only in a proof; the computed local lists
can be completely wrong as frequency estimates. We make no priority
claim for the individual transformations.

#note[
*Open question.* Can an exact property of the launch replace the
infinite spectral promise in §1? A useful first step would certify a
local moment extrapolation bound through the requested date for a
nonperiodic recurrent launch with unstable transverse variations.
The proof must charge the certificate and its search, not just the
number of fitted moments.
]

The Lean companion proves the abstract iterated derivation identity,
the node and leakage formulas, the moment shift and the Newton test
given its coefficient bound. All remaining arguments are paper proofs
for review.
