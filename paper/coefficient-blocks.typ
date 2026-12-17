#let title = [Summing three-body series by blocks of indices]
#let repo = "https://github.com/stefan-ernst/three-body"
#let pin = "https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/"
#let proof = repo + "/blob/ca6431327395466fde0f2f7de62783c8db162d53/ThreeBody/ParityBlock.lean"
#let ink = rgb("#14273b")
#let accent = rgb("#12625d")
#let muted = rgb("#596a76")
#set document(title: title, date: datetime(year: 2026, month: 12, day: 17))
#set page(paper: "a4", margin: (x: 23mm, top: 23mm, bottom: 22mm),
  header: context {
    set text(size: 8.5pt, fill: muted)
    [DIRECT THREE-BODY PREDICTION #h(1fr) R4 / BLOCK SUMS  ·  VERSION 1]
    line(length: 100%, stroke: 0.4pt + muted)
  },
  footer: context {
    set text(size: 8.5pt, fill: muted)
    [Research draft  ·  17 December 2026 #h(1fr) #counter(page).display("1 / 1", both: true)]
  })
#set text(font: "Libertinus Serif", size: 11pt, fill: ink, lang: "en")
#set par(justify: true, leading: 0.6em)
#set heading(numbering: "1.")
#show heading: set text(fill: accent)
#show link: set text(fill: accent)
#show raw: set text(size: 9pt)
#let boxnote(body) = block(width: 100%, fill: rgb("#eef5f4"),
  stroke: (left: 2pt + accent), inset: 9pt, body)
#let src(name) = link(pin + name + ".lean")[#raw(name)]

#text(size: 20pt, weight: "bold")[#title]

*Abstract.* A coefficient recurrence can be nonlinear and still admit
short descriptions of exponentially long blocks. We show this for the
26 normalized Taylor series of #link("https://github.com/flyryan/three-body-lean/tree/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec")[`flyryan/three-body-lean` at `dcfa48c4`].
The construction solves linear systems for polynomials in the *index*,
separately on even and odd indices. No values of the intervening motion
are inputs. We also give a conditioned physical-date bound, an example
where its depth parameter exceeds the eighth power of elapsed time,
and a reduction to a sharper moment problem.

= What is computed

Use Newtonian gravity in space with gravitational constant one.
The launch consists of three positive masses, three distinct positions
and arbitrary velocities. Use any valid choice of the three edge charts
in #src("SpatialSeeds"). Let $B(z)=sum_(n>=0) a_n z^n$ be the normalized
state in #src("SpatialRead"). We use the Euclidean norm on its 26
coordinates. The exact identities hold for real data. For the bit
statements use explicit binary numerators and denominators (also for
dyadics), with total launch length $L$.

#boxnote[
*Block theorem.* Given the launch, a dyadic $abs(u)<1$ of length $S$
and integers $j,p>=0$, the vector
$ W_j(u)=sum_(2^j <= n < 2^(j+1)) a_n u^n $
can be enclosed to absolute error $2^(-p)$ in bit work and space
polynomial in $L+S+j+p+1$, including verification. There are at most
$64(j+1)$ successive cell solves of dimension $O(p+j+1)$. Earlier
cells are represented too, but their entries need not be enumerated.
]

The distinction between $j$ and its binary length matters. This is
polynomial in the *logarithm of the block length*. It is not yet
polynomial in the length of an arbitrary physical date.

*Source equation.* Write $P$ for #src("SpaceMajorBase")'s field weight,
$delta=1/(20480P)$, $F$ for the polynomial sphere field of degrees
eight and ten, and $G=delta F$. By #src("SpatialTaylor") and
#src("SpaceSeriesTerm"), the launch determines $a_0$ and
$ (1-z^2)B'(z)=G(B(z)), quad n a_n=[z^n] J(z) G(B(z)), quad J(z)=z/(1-z^2). $
Here $[z^n]$ takes the coefficient of the entire following product.
The second identity, with the weight $n$ kept on the left, is the
one to compress. Dividing first would introduce sums of reciprocals
in the test equations.

#pagebreak()
= Why polynomials in the index suffice

By #src("SpaceExplicit"), $B(z)=V(delta op("artanh") z)$, where $V$
is holomorphic for $abs(Im w)<delta$ and bounded in coordinate maximum
norm by $33/32$. Thus $norm(B)_2 < 6$. For $abs(z)<1$ write
$D=abs(1-z^2)$. On the closed disk $abs(w-z)<=D/16$, each factor
$1 plus.minus z$ changes relatively by at most $1/8$. Their quotient
starts in the right half-plane and its argument stays within
$pi/2+2/7<2$ in absolute value. Thus the principal half-logarithm of
the quotient still maps into the required strip after multiplication by
$delta$. Throughout this disk $abs(1-w^2)<=2D$.

*Two Cauchy estimates.* Put $f_r(w)=(1-w^2)^r B(w)$. Cauchy's derivative
bound on this disk gives $norm(f_r^((r))(z))/r! <= 6 dot 32^r$. Extract
coefficient $m+r$ on circles tending to the unit circle. With
$Delta_2 a_m=a_(m+2)-a_m$, we obtain
$ binom(m+2r,r) norm(Delta_2^r a_m) <= 6 dot 32^r. $
Indeed the coefficient of $f_r$ at $m+2r$ is this forward difference,
and differentiation divided by $r!$ gives the binomial factor.

#boxnote[
*Parity estimate.* If $m>=1$ and $128t<=m$, Newton's exact finite sum
for $a_(m+2t)$ gives
$ norm(a_(m+2t) - sum_(r<d) binom(t,r) Delta_2^r a_m) <= 8 dot 4^(-d). $
The quotient of the two binomials is at most $(t/m)^r$, by the
falling products. Sum the resulting geometric tail. The model proves
existence; we will never ask for the differences as data.
]

*Uniform field control.* Use the pin's split norm (sum of the norms
of the real and imaginary states), at most four times coordinate max.
On its $9/8$ ball, #src("SpaceComplexField") bounds the field by $160P$
and its Lipschitz constant by $5379P$ in coordinate max. Integrate
vertically from the real axis up to a putative first exit: the max
displacement is at most $160P delta=1/128$, so the split norm stays
at most $1+4/128=33/32$. This precludes exit. Thus in the Euclidean
$1/64$ tube around $B$ the split norm is at most $35/32$ and
$ norm(op("D") G)_(2 arrow.r 2) <= sqrt(26) dot 5379/20480 < 2. $
The strict slack allows a rounded field with the same upper bound two.

#pagebreak()
= One linear solve per cell

Put $s=j+1$, $N=2^s$. Split each dyadic band in $[1,N)$ into 64 equal
cells, or singletons if shorter. Write $I=[m,m+l)$ for a cell; $l<=m/64$
unless it is a singleton. Let $U$ consist of vector polynomials of degree
below $d$ separately on each parity, restricted to $I$. Use discrete
Euclidean sequence norm, projection $Pi$ onto $U$, and $D_I=op("diag")(n)$.
By §2 the distance $rho$ of the exact cell $a_I$ to $U$ is at most
$8 sqrt(l) 4^(-d)$: start each parity at its first index.

Write $H_I f$ for the restriction of $J f$ to $I$ and
$A=(Pi D_I |_U)^(-1) Pi$. Positivity gives $norm(A)<=1/m$. Given
the computed polynomial prefix $C$ below $m$, solve
$ y=A H_I tilde(G)(C+y), quad y in U. $
Here $tilde(G)$ is the rounded field. Sequences on a
cell are extended by zero and identified with generating polynomials.
Since $y$ starts at $m$, all terms containing two copies of $y$ start
at $2m$. They cannot enter $I$. Thus this equation is affine in $y$.

*Why the linear system is safe.* Let $E=C-B_(<m)$, $e=norm(E)_2$ in
coefficient norm and assume $sqrt(N)e<=1/64$. Then $E$ is uniformly
that small on the disk. In the linear part one may replace the derivative
of $tilde(G)$ at $C$ by that at $B+E$: the change starts at $m$ and is multiplied by
$y$. This avoids assuming that a Taylor truncation has the same uniform
bound as the analytic function. Multiplication by this derivative has
sequence norm at most two by Parseval on interior circles followed by
the limit to radius one. On inputs starting at $m$, $H_I$ has norm
at most $l$ by its zero-one matrix, and is zero on a singleton's own
input. Thus the linear part has norm at most $1/32$.

*Error.* On unrestricted input the same matrix bound is
$sqrt(l(m+l-1))<=m$. Inserting $a_I$ instead of $y$ uses precisely
the required low coefficients of the rounded field at $B+E$.
If the field error on the tube is at most $epsilon$, the forcing error
after $A H_I$ is at most $2e+epsilon$ by the same circle argument.
Also $A D_I$ fixes $U$ and has norm at most two. Hence the defect at
$a_I$ is at most $3rho+2e+epsilon$. The affine bound holds on the full
cell, even off $U$. Divide by $1-1/32$, round the solution to sequence
error $epsilon$ and include the old prefix:
$ e_"next" <= 5e+6rho+3epsilon. $

#pagebreak()
= A polynomial bit budget

Let $c$ count cells and set $d=p+2s+3c+12$, $epsilon=2^(-d)$.
Then $rho<=epsilon$. With seed error at most $epsilon$, induction gives
$e_i<=4 dot 8^i epsilon$ after $i$ cells. In particular $sqrt(N)e_i<1/64$
at every step, closing the tube assumption. The final weighted sum
has error at most $sqrt(N)e_c<2^(-p-3)$ before evaluation rounding.
With exact data, the same systems as $d$ increases give an exact limit
identity: for fixed $j$ they even agree with the full recurrence once
the spaces span every cell. The error bound is what permits stopping
before that point.

*Initialization.* #src("SpatialPrepare") and the field use a fixed
number of rational operations, square roots and comparisons, with
fixed dimension and degree. The algebraic degrees are bounded and
the logarithmic heights are $O(L+1)$ by clearing denominators and
successive elimination of the fixed number of radicals. Hence nonzero
values have magnitude at least $2^(-O(L+1))$ by the reciprocal root
bound. Fixed-degree real root isolation or sign tests and bisection
therefore cost polynomially many bits, including chart validity.
Round the coefficients of $G$ to $d+O(1)$ fractional bits: on the
fixed bounded tube the field and derivative errors are bounded by
fixed multiples of the maximum coefficient error. Choose that constant
using the sum of the monomial bounds on the radius-seven ball and the
strict derivative margin of §2.

*Assembly.* On one parity write $n=n_0+2t$, $0<=t<h$. Use basis
$binom(t,r)$ for $0<=r<min(d,h)$. With $x=z^2$, shift by $z^(n_0)$
and use the exact identity
$ sum_(t<h) binom(t,r)x^t =
  x^r/(1-x)^(r+1) - x^h sum_(v=0)^r binom(h,r-v) x^v/(1-x)^(v+1). $
This subtracts the translated infinite tail by Vandermonde's formula.
Compute the affine columns by subtraction at basis inputs. Products
of at most ten factors and $J$ give polynomially many shifted fractions
with denominator $(1-z^2)^q$, $q<=10d+1$. At offset $2t>=0$ their
coefficients are $binom(t+q-1,q-1)$ for $q>0$; handle monomials directly.
Testing against a basis element therefore needs only sums of polynomials
on integer intervals. Expand in binomials by finite differences and use
$sum_(t<h) binom(t,r)=binom(h,r+1)$. This also constructs the weighted
Gram matrix. No long coefficient array occurs.

#pagebreak()
*Sizes and readout.* All binomials used in assembly have
$O(d(s+log(d+1)))$ bits. Round basis coordinates after each solve to
$d+ d s + s + ceil(log_2(52d))+2$ fractional bits: the basis is bounded
by $N^d$, so the induced sequence error is below $epsilon$. Integer
parts are polynomial in bit length too: basis coordinates are differences
of order below $d$ of bounded entries by §3 and the defect estimate.
With these dyadic inputs the fixed-degree expansions have polynomial
bit length. Clear denominators and use fraction-free elimination on at
most $52d$ unknowns; determinant bounds keep all operands polynomial.

To evaluate the last band use the shifted fractions of §4. Keep the
denominators exact: $1-u^2>=2^(-S)$. If $H$ bounds the sum of absolute
numerator coefficients and $M$ the largest exponent, round powers toward
zero by binary powering at
$ p+5+ceil(log_2(1+H M))+S d $
fractional bits. The error for exponent $k$ is at most $k$ units in
the last place by induction since both factors have modulus at most
one. This leaves ample room for final dyadic rounding. The checker can
replay the rational solves and bounds with the same polynomial bit
and space costs. This proves the block theorem.

= Physical time: a conditioned consequence

For a rational date $T$ on the ordinary interval through launch let
$u_*$ be the unique disk argument of #src("SpatialFormula"). Write
$B=(Y,X,h)$, physical stamp $tau=X/h$, and $r_i$ for the three squared
edge-root norms in $Y$. Define nonnegative integers $b,g$ minimally by
$ 1-abs(u_*) >= 2^(-b), quad min_i {h(u_*),r_i(u_*)} >= 2^(-g). $
*Claim.* All positions and velocities admit dyadic enclosures of width
$2^(-p)$ in bit cost polynomial in $L$, date length, $p,b,g$ and one.
Neither parameter is needed as input.

First, $B$ at a dyadic point of depth at most $k$ takes polynomial
work in argument length, $L,k$ and precision $q$. Truncate at the
next power of two above $2^k(q+k+6)$; the pinned geometric tail
$3 abs(u)^N/(1-abs(u))$ is below $2^(-q-2)$ in the pin's norm.
Sum $a_0$ and the logarithmically many bands with guard bits for their
count and the fixed norm conversion. By #src("SpaceMeterFlow"),
for real $-1<u<1$,
$ tau'(u)= (delta (r_1+r_2+r_3) r_1 r_2 r_3)/(h(1-u^2)). $

#pagebreak()
*Finding the argument.* For trial budget $k$ use endpoints
$plus.minus(1-2^(-k))$. On this interval the height is bounded below
by $2^(-O(L+k+1))$: in $y=op("artanh") u$ the log-height derivative
is $-delta chi$, of modulus below one by #src("SpaceMajorField")
and #src("SpaceSphereData"), and the initial height has the algebraic
bound of §4. Thus stamp evaluations to $q$ bits cost polynomial work.
The derivative of $B$ in $u$ is bounded by $6 dot 2^k$ there by
the source equation, so $abs(r_i')<=12 dot 2^k$. For $k>=b+2$, each
$r_i$ stays above $2^(-g-1)$ within $2^(-k-g-5)$ of $u_*$.
The displayed rate there is at least $3delta dot 2^(-4g-4)$.

Certify opposite strict signs of $tau-T$ at the endpoints, then probe both quarter
points of the current bracket. Either certified sign permits shrinking
by a factor at most $3/4$. One point is at least a quarter of the width
from the root. Until width $2^(-k)$, its stamp gap is at least
$2^(-O(L+g+k+1))$ by integrating just the local lower bound and using
global monotonicity. The initial endpoints have the same guarantee.
Exact equality at one probe never requires a decision.

Use interval evaluation at the final midpoint with the width times
the derivative bound on the *final bracket* added to its state error.
Once $k>=b+2$ this derivative bound can use depth $b+1$ (compute it
from the bracket). The rational readouts in #src("SpaceData") and
#src("SpatialRead") have fixed size. Their only small divisors are
controlled by masses, height and ordinary edge norms; restore the
center at the given date. Thus $k=O(1+p+L+b+g+"date length")$
suffices. To avoid knowing constants, try successive $k>=2$ with
$(k+L+p+"date length"+1)^2$ bits of state precision. Restart if the
bracket fails, neither probe sign is certified, a divisor interval
contains zero or the output is too wide. All tests eventually pass
with polynomial total cost, in either time direction.

#boxnote[
*A real cost of this coordinate.* Take all masses $4/5$, positions
$(-1,0,0),(0,0,0),(1,0,0)$, and velocities from unit rotation about
the third axis. The outer accelerations have magnitude one, so this is
an exact rigid rotation. Here $r_i$ are $h^2$ times $1,1,2$, whence
$ (dif tau)/(dif y)=8delta h^7 <= 8delta (1+tau^2)^(-7/2). $
Thus $abs(y)>=abs(T)^8/(64delta)$ and $b=Omega(abs(T)^8)$ at large
dates. Even writing an explicit dyadic point this close to the boundary
requires that depth. This is not a lower bound for other formulas.
]

#pagebreak()
= What would allow a jump in depth?

*R5.* Let $sigma in {1,-1}$. Given $j$ in binary, can we enclose
$ M_(j,r)^sigma = sum_(0<=n<2^j) sigma^n (n/2^j)^r a_n $
to error $2^(-p)$ in bit work polynomial in $L+p+r+log(2+j)$,
with the zeroth power one? Testing the computed cells against these
bounded polynomial weights costs polynomial work in $L+p+r+j+1$ by
§4, but still visits every scale.
Here is why these particular moments suffice for a compressed argument.

First, $norm(a_n)<=C/n$ for $n>=1$, with $C=32768$. The disks of §2
give $norm(B''(z))<=3072/abs(1-z^2)^2$. For $n>=2$ take the circle
of radius $R=1-1/n$. The mean of $abs(1-z^2)^(-2)$ is $1/(1-R^4)<=n$
by the geometric series. Coefficient extraction for $B''$ now gives
the claim since $R^(-(n-2))<=4$. The first coefficient is bounded by six.

Consider $u=sigma exp(-x/2^j)$ with $1<=x<=2$ dyadic. Take $K=2^k$
the least power of two at least $p+24$, $N=K 2^j$ and $a=K x$.
The tail from $N$ is at most $(2C exp(-K))/K$ by the geometric sum.
Expanding the remaining exponential gives
$ B(u) approx sum_(r=0)^(d-1) ((-a)^r)/(r!) M_(j+k,r)^sigma,
  quad d=16K. $
Taylor's remainder in norm is at most $(C a^d)/(d!)$: crucially,
$sum_(1<=n<N) frac((n/N)^d,n) <= 1$ for $d>=1$. Since $d!>=(d/exp(1))^d$,
both errors are below $2^(-p-3)$. The weights sum in modulus to at
most $exp(2K)$, so $p+4K+5$ bits per moment suffice. Higher moments
are bounded by $C$; the zeroth is bounded too, by comparison with
$B(sigma exp(-1/N))$ using the same tail and $1-exp(-t)<=t$ for $t>=0$.
The remaining arithmetic is polynomial in $p$, the encoding length
of $x$ and the *binary length* of $j$. This gives neither the moments nor an
unconditional physical-date bound.

#text(fill: accent, weight: "bold")[Proof status and comparisons.]
#set text(size: 9.6pt)
The #link(proof)[Lean file] checks the Newton tail from the two-Cauchy
estimate and the exact affine coefficient law. The analytic, stability
and cost arguments are paper proofs for review. Compare
#link("https://arxiv.org/abs/cs/0604101")[Bostan et al., Thm 3] on
full prefixes, #link("https://algo.inria.fr/flajolet/Publications/FlOd90b.pdf")[Flajolet–Odlyzko, Thm 1]
on singularity transfer and #link("https://sines.de/data/publications/paper/KuMe14.pdf")[Kunis–Melzer, Thm 3.5]
on supplied Laplace weights. See the #link(repo + "/blob/main/PRIOR_WORK.md")[comparison]
and #link(repo + "/blob/main/RESEARCH.md")[research register]. No priority claim.
