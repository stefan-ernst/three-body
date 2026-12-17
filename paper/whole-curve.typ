#let ink = rgb("#14273b")
#let accent = rgb("#12625d")
#let muted = rgb("#596a76")
#let title = [Finite power-log prediction for the spatial Newtonian three-body problem]
#let repo = "https://github.com/stefan-ernst/three-body"
#let rev = "c46f74a6f6ddbd2b40a361de8fcb27a6bad10048"
#set document(title: title, date: datetime(year: 2026, month: 12, day: 17))
#set page(paper: "a4", margin: (x: 24mm, top: 24mm, bottom: 23mm),
  header: context if counter(page).get().first() > 1 {
    set text(size: 8.5pt, fill: muted)
    [WHOLE-CURVE PREDICTION #h(1fr) NEWTONIAN DYNAMICS]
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
#show raw: set text(size: 9pt)
#show link: set text(fill: accent)
#let result(body) = block(width: 100%, fill: rgb("#eef5f4"), stroke: (left: 2pt + accent),
  inset: 9pt, radius: 1pt, body)
#let citekey(key) = text(fill: accent, weight: "bold")[#key.]
#let src(name) = link(repo + "/blob/" + rev + "/ThreeBody/" + name + ".lean")[#raw(name)]

#text(size: 23pt, weight: "bold")[#title]
#v(6pt)
#text(size: 10pt, fill: accent)[RESEARCH DRAFT #h(1em) / #h(1em) LEAN 4 FORMALIZATION]
#v(8pt)
*Abstract.* We approximate all positions and velocities at a specified
physical time from a spatial Newtonian launch. A polynomial force
allows Picard iterations on entire curves, including trials that pass through
collisions. A finite set of independent evaluations of one trial expression
certifies existence and separation. The admissible times form exactly
the maximal ordinary interval about launch. On each compact arc from
launch the approximations converge uniformly as precision increases.
A single finite test covers the entire future precisely for complete
hyperbolic escape. Even the smallest admissible integer scale forces a
prohibitive Bernstein order under these tests. We contrast this result
with a rounded computation on a restricted launch. The main theorems
are formalized in Lean.

= The physical-time question

Let $m_i > 0$, $i in {0,1,2}$, and set $G=1$. Our input consists of the
masses, positions $P_i in RR^3$ and velocities $V_i in RR^3$ at time zero.
An ordinary solution satisfies
$ dot.double(x)_i = A_i (x) := sum_(j != i) m_j frac(x_j - x_i, norm(x_j-x_i)^3),
  quad x(0)=P, quad x'(0)=V $
with no coincident bodies. Assume distinct initial positions. Write
$r_(i j) (t)=norm(x_j (t)-x_i (t))$ and let $J_T$ join zero and $T$,
including both endpoints. We seek absolute enclosures at precision $p in NN$.

#result[
*Theorem 1 (signed state prediction).* For every real $T$ and precision
$p$, some tuple $(H,N,d,n,M)$ of natural numbers passes the tests of §§2–5 if and only
if there is an ordinary solution on $J_T$. Every passing table gives,
simultaneously for all $t in J_T$,
$ 2 max(norm(x(t)-X_n(t))_infinity, norm(x'(t)-Z_n(t))_infinity) <= 2^(-p). $
Each pair distance also has an enclosure of width at most $2^(-p)$.
]

By *whole-curve* we mean that each round takes a finite expression for a
function to another such expression. No evaluated position or velocity
becomes the initial state of a later time step. The test does inspect
the expression at other arguments. These evaluations are independent;
their cost must be counted. The claim is about the form of the computation,
not a bound on its parallel depth or bit complexity.

We first treat $T>=0$. Section 5 proves existence and gives the sign
convention for earlier times. No continuation through collision is used.

#pagebreak()
= A finite expression from the launch

Set $U=1+5t$ and $Y=x/U$. Homogeneity gives $A(x)=frac(A(Y),U^2)$.
The maximum norm below is over all nine scalar coordinates; pair lengths
are Euclidean. Choose positive integers $H,N,d,n$, subject to
$ K=H(12H^5+2(H^3+1)), quad N>=2(K+1), $
$ B=H+4H^3 2^N, quad d >= (3H^5 B^2 2^n)^2. $
The normalized separation band will be $[1/H,H]$. In the trial force
replace each inverse cube at squared length $S$ by
$ w(S)=sum_(k=0)^d binom(d,k) s^k (1-s)^(d-k)
    max(1/H,B sqrt(k/d))^(-3), quad s=S/B^2. $
Denote the resulting acceleration by $A_w$. Unlike the original force,
it is defined even at a trial collision. Let $X_j,Z_j$ denote the position
and velocity arrays at round $j$. With $Z_0=V$ constant and
$X_0=P+t V$, define, for $0<=j<n$,
$ Z_(j+1) (t)=V+integral_0^t frac(A_w (frac(X_j (u),U(u))),U(u)^2) dif u,
quad X_(j+1) (t)=P+integral_0^t Z_(j+1) (u) dif u. $
The output $R_(i j) (t)$ is the Euclidean length of edge $i j$ of the
final array $X_n (t)$.

*Eliminating the integrals.* Represent a normalized position coordinate by
terms $U^(-a) (log U)^b$ with integer indices $0<=b<=a$. Degree here
means the largest allowed $a$. Products add both indices.
The normalized free position has degree at most one, since
$t/U=(1-1/U)/5$. For the velocity update, the primitive of a term divided
by $U^2$ is $I_(a b)$, where
$ I_(a 0)=(1-U^(-a-1))/(5(a+1)), quad
  I_(a b)=(b I_(a,b-1))/(a+1) - (U^(-a-1)(log U)^b)/(5(a+1)) quad (b>0). $
These identities follow by differentiation and the zero value at launch.
Nonconstant velocity terms now have $b<a$. For the normalized position
update a constant has primitive divided by $U$ equal to $t/U$ times the
constant. The term $1/U$ gives $(log U)/(5U)$; terms with $a>=2$
give $I_(a-2,b)/U$. The launch position contributes $P/U$.

The force multiplies an edge of degree at most $D_j$ by a polynomial
of degree at most $d$ in a squared edge of degree at most $2D_j$.
The two primitive operations together raise the degree bound by one.
Thus if $D_0=1$ and $D_(j+1)=(2d+1)D_j+1$, every coordinate of
$X_n$ is of the form
$ U sum_(a=0)^(D_n) sum_(b=0)^a c_(a b) (log U)^b / U^a. $
The coefficients use arithmetic on the inputs and square roots at the
Bernstein nodes. The choice in each maximum is determined by comparing
the squared arguments. Evaluation shares a single real logarithm across
coordinates and uses a square root for the requested distance. There
is no quadrature. For $Z_n$ use the last velocity row, without the
outside factor $U$, with the same degree bound.

#pagebreak()
= Error on an interval with separation

Suppose initially that $sum_i m_i <= H$ and that every true normalized
length lies in $[1/H,H]$ on $[0,T]$. The trials are subject to no
lower separation condition.

*Lemma 1 (force error).* If a trial normalized position differs from
$Y$ by at most $E$ per coordinate and $H+4E<=B$, then
$ norm(A(Y)-A_w (Y_"trial"))_infinity <= K E + H^2 / 2^n. $
Indeed an edge length changes by at most $2 sqrt(3) E <= 4E$. Put
$g(l)=max(1/H,l)^(-3)$. This function is bounded by $H^3$ and is
$3H^4$-Lipschitz for $l>=0$. For nonnegative lengths $l,r$,
$ abs(max(1/H,l)-max(1/H,r)) <= H abs(l^2-r^2). $
If $l+r>=1/H$, use the difference of squares and nonexpansiveness of
clipping. Otherwise both clip to the same number.
Consequently $s mapsto g(B sqrt(s))$ is $3H^5 B^2$-Lipschitz on $[0,1]$.
The Bernstein weights sum to one and have variance $s(1-s)/d$ on the
nodes $k/d$. Cauchy–Schwarz gives
$ abs(w(l^2)-g(l)) <= 3H^5 B^2 / sqrt(d) <= 2^(-n) quad (0<=l<=B). $
Multiply the weight error by the true edge component, of magnitude at
most $H$, and the edge component error by the trial weight, of magnitude
at most $H^3+1$. Sum over the masses to obtain the stated bound.

*Lemma 2 (weighted estimates).* Write $W(t)=exp(N t/U)$.
Then $1<=W<=2^N$ and $W'=N W/U^2$. For $0<=j<=n$,
$ norm(x'(t)-Z_j (t))_infinity <= E_j (t) := frac(H^3 W(t),2^j),
quad norm(x(t)-X_j (t))_infinity <= t E_j (t). $
For $j=0$, the true acceleration has magnitude at most $H^3/U^2$
per coordinate. Integrating this estimate proves the velocity claim.
The position claim follows by integration since $W$ is increasing.
Assume the claims at round $j<n$. Since $t/U<=1$, the normalized
position error is at most $E_j$, and $H+4E_j<=B$. Lemma 1 bounds
the derivative of the velocity error at the next round by
$ (K E_j + H^2/2^n)/U^2 <= ((K+1)E_j)/U^2 <= E'_(j+1). $
Integration from the common launch proves the induction step. In
particular, writing $rho=4H^3 2^N/2^n$, we have
$ abs(r_(i j) (t)-R_(i j) (t)) <= t rho. $
The exponential weight is an instance of Bielecki renorming [1].
It depends on a bounded function of time, not on elapsed time itself.

#pagebreak()
= Certifying the separation band

Assume the numerical conditions of §2. Check that the total mass and
every component of $V-5P$ in absolute value are below $H$, and each
initial length is strictly between $1/H$ and $H$. Require
$rho<=1/H$ and choose an integer $M>=4H^4$. Define
$ tau(t)=1-1/sqrt(U(t)), quad t_j=((1-j/M)^(-2)-1)/5,
  quad 0<=j<M. $
Thus $tau(t_j)=j/M$. For a single table serving the interval $[0,T]$
at precision $p$, also require $(2T+1) rho<=2^(-p)$. For each node at or
before $T$, check all three
trial distances:
#result[
$ 3/H < frac(R_(a b) (t_j),U(t_j)) < H-2/H. $
For the all-forward test use every node and omit the horizon-specific
precision condition. The last cell has no finite right endpoint. No
observations of the trajectory enter these evaluations.
]

*Lemma 3 (variation).* As long as the true solution stays in band,
each $r_(a b)/U$ is $4H^3$-Lipschitz in $tau$.
Indeed, for any scalar coordinate let $J=U x'-5x$. Then
$J'=U x''$, whence $abs(J')<=H^3/U$. Since
$(sqrt(U))'=5/(2sqrt(U))>=1/U$ and $abs(J(0))<=H$, we have
$abs(J)<=2H^3 sqrt(U)$. The normalized coordinate has derivative
$J/U^2$, of magnitude at most $H^3 tau'$. Taking an edge length
costs at most a factor four.

*No first exit.* Suppose the band holds through time $t$. Take the node
with index $floor(M tau(t))$. At this node Lemma 2 bounds normalized
distance error by $rho<=1/H$. From the node to $t$ the true normalized
distance changes by at most $4H^3/M<=1/H$ by Lemma 3. The strict
node tests therefore put every true normalized length strictly inside
the band at $t$. Continuity precludes a first exit, starting from the
checked launch. We used the equations only on prefixes in the band.

*Completeness given an ordinary arc.* All normalized lengths are
continuous and positive there. Choose a sufficiently large integer $H$
that the launch tests hold and all true normalized lengths lie in
$[5/H,H-4/H]$. Choose $N$ as in §2, then $n$ large enough that
$rho<=1/H$ and $(2T+1) rho<=2^(-p)$, then $d$ and $M$ as specified.
Lemma 2 puts all the trial values strictly within the node thresholds.
The true extrema justify the existence of
successful parameters; no extremum enters the tests.

*Readout.* For any $t in [0,T]$, report
$ [R_(a b) (t)-t rho, R_(a b) (t)+t rho]. $
The corresponding coordinate radii for $X_n,Z_n$ are $t rho/4$ and
$rho/4$ by Lemma 2. All full widths therefore meet the budget,
including the velocity widths at $T=0$.

#pagebreak()
= Existence and the maximal interval

*From tests to solutions.* The preceding argument does not yet supply
an orbit. Use an auxiliary differential equation on the entire phase
space, independent of the polynomial trials. Write $v$ for its velocity
variable. Replace each distance in the acceleration denominators by
$ D_(i j) = max(norm(x_j-x_i), max(1,U)/H). $
In $x'=v$, clip each component on the right to $[-L,L]$ with
$L=norm(V)_infinity+H^3$. This field is locally Lipschitz in time and
state: norms and clipping are Lipschitz, and all denominators stay
away from zero. Each acceleration component is bounded by
$sum_j m_j H^2/max(1,U)^2 <= H^3$. The bounded field has a solution
on the whole real line by Picard–Lindelöf and continuation. Equivalently,
solve on arbitrarily large boxes with radius controlled by the field
bound and glue by uniqueness.

For $t>=0$ we have
$ norm(v(t)-V)_infinity <= integral_0^t H^3/U(s)^2 dif s = H^3 t/U(t). $
Hence the speed cap is inactive. On any prefix in the band we have
$r_(i j)>=U/H$, so the distance cutoff is also inactive there. Apply
the no-first-exit argument of §4 to this auxiliary path. It stays in
the band and thus solves the original problem on the certified interval,
with ordinary derivatives even at its endpoints. The path is used
only in the proof. For uniqueness, approximate any two solutions with
the same launch by a common table at each precision. Their difference
vanishes by the bounds of §4.

*Time reversal.* For $T<0$ replace $V$ by $-V$ and test $-T$.
Read position at $-t$ and negate the velocity read there. Acceleration
depends only on position, so the chain rule gives the equivalence of
the two ordinary problems. This completes Theorem 1. #h(1fr) $square$

*Maximality.* A launch with distinct positions admits a zero-length arc: use the
values and first derivatives prescribed at zero. An accepted separation
test extends a little beyond its endpoint because there are only finitely
many nodes. Choose the extension before the first omitted node, if any.
The precision budget may need refinement. Thus the admissible times form
an open interval about zero, since restriction gives all earlier points
along each arc. Glue the unique states on overlaps. At zero both sides
have derivatives $V,A(P)$, giving ordinary derivatives there. Any other
ordinary motion from launch on an interval containing zero restricts to
these same states and cannot extend farther.

At each signed horizon in this interval, any sequence of passing tables
for $p=0,1,dots$ converges uniformly on $J_T$ to the full state. A global
ordinary motion exists exactly when tests pass at every $plus.minus n$,
$n in NN$, even at one fixed precision. This is an infinite condition.

#pagebreak()
= A reusable test for complete hyperbolic escape

#result[
*Theorem 2.* The all-forward test of §4 admits a passing tuple if and
only if there is an ordinary solution on $[0,infinity)$ such that every
distinct pair $i,j$ satisfies
$ lim_(t -> infinity) frac(r_(i j) (t),t) in (0,infinity). $
Once a test passes, retain $H$. For each nonnegative integer $k$ and
precision $p$, a new table with $2 dot 2^k rho <= 2^(-p)$ suffices for
distance queries on $[0,2^k]$, without repeating the node checks.
]

*Proof.* If the three limits exist and are positive and finite, the
normalized lengths tend to one fifth of those limits. A common
positive lower bound and finite upper bound now follow by compactness
on the remaining initial interval. Use the completeness argument of
§4, checking every node. Conversely, the same auxiliary path of §5
solves the equations in band on every compact forward interval.
By Lemma 3 each normalized length is
Cauchy as $tau$ tends to one. Its limit is in $[1/H,H]$; multiplying
by $U/t$ gives the required limit. Soundness fixes the true band
independently of the trial polynomial used to verify it. Thus Lemma 2
applies to any refined table with this same $H$. #h(1fr) $square$

An arbitrarily long initial encounter is compatible with the proof;
no time of entry into a free region is an input. Divergence of all
distances alone is weaker. A pair with sublinear unbounded separation
precludes this all-forward test. Theorem 1 still applies separately at
each finite horizon.

== Effective content and cost

For rational launch and horizon, the non-strict parameter inequalities
are rational comparisons. The remaining tests on trial values are
strict comparisons of computable reals. Enumerate integer tuples and
dovetail interval evaluation at increasing precision; accept a tuple
only when every strict test has been confirmed. A candidate at equality
must not block progress on the others. The existence proofs guarantee
success at ordinary times. Reserve an extra bit for outward
rounding at readout. This is a paper algorithm: Lean verifies the finite
predicates and their completeness, not an executable interval search.

The guard has up to $3M$ distinct edge checks per candidate. For fixed
$H,N$, $n$ can grow as $p+log_2(1+T)$ plus a constant, but the sufficient
$d$ grows as $4^n$ times a scale-dependent constant. The degree recurrence
in §2 then permits extremely large tables. Neither a short search nor a
bit-complexity advantage follows from the round count.

#result[
*Proposition (cost of this test).* Every passing integer-scale guard
at any $T>=0$ requires $N>=17834$ and $d>2^107004$.
]
The node at zero forces $3/H<H-2/H$, so $H^2>5$ and $H>=3$.
Substitution into $2(K+1)$ gives the bound on $N$. Since $rho<=1/H$,
we have $2^n >= 2^N$. Now $B>2^N$ and the condition on $d$ in §2
give $d>2^(6N)$. This bounds the prescribed Bernstein order, not the
degree after simplification or the cost of other prediction methods.

#pagebreak()
= Relation to existing constructions

Global series for Newtonian initial data are classical. Antoñana et al.
[2] use a state-dependent time transformation and a conformal map.
Here the time argument at readout is physical. The hyperbolic expansions
of Duignan et al. [3] describe a neighborhood of infinity. The explicit
power-log construction in [4, HC4–5] uses limiting velocities and offsets.
The present expression instead starts at finite launch and is valid
through the initial transient. The same repository's
#link("https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/ThreeBody/SpatialForecast.lean")[`SpatialForecast`]
already characterizes position certificates by time membership and
includes binary collisions for nonzero angular momentum. We bound the
full ordinary state without bracketing a transformed event.

Féjoz, Knauf and Montgomery [5, Thm. 2.2] already give a forward-invariant
free region eventually entered by free trajectories. The distinction is
not the existence of a finite escape witness. Our checks are evaluations
of one expression built without propagating to a candidate entry state.
The spatial escape test in [6] concerns one departing body and a bounded
pair, a different final motion.

Lessard and Reinhardt [8] certify a nearby solution in a space of
Chebyshev coefficients. Here the iteration count is set before generating
rows at a candidate scale, and the band is tested afterwards. The
constructive procedure of Benhadj-Djilali [9, §7] uses interval Taylor
steps, restarts and time inversion. These comparisons delimit the claims;
they do not establish priority.

== Two sufficient conditions for escape

Two restricted constructions in the same repository prove global
existence from launch. In the first, fix $R>0$ and require total mass below $R^3/64$,
each pair separated by more than $R$ on some axis, and every component
of $V-5P$ smaller than $R/100$ in magnitude. Deform gravity by $z$
and launch velocity to $5P+z(V-5P)$. A uniform contraction for
$abs(z)<2$ yields a width bound $R t/2^n$ from $n$ deformation terms,
with normalized degree at most $n-1$ for $n>=1$. These are not
the Picard rounds of Theorem 1. The key simplification is that at $z=0$
the normalized position is exactly $P$. The constant term of each
squared edge is independent of time. Differentiating $q w'=-3q'w/2$
in $z$ for an edge square $q$ and $w=q^(-3/2)$ therefore determines
successive weight coefficients by division by a constant.

The second retains the mass bound and uses the moving reference
$(P+t V)/U$. For each oriented edge require a vector $e$ satisfying
$ norm(e)_1<=1, quad e dot Delta P>R, quad e dot Delta V>5R. $
Choose $B>=R$ so that each component of $Delta P$ and $Delta V/5$ has
magnitude at most $B/4$. These conditions give clearance $R U/2$ for
the physical solution. For trial lengths $l in [R/2,B]$, iterate
$y arrow.l frac(y(3-l^2 y^2),2)$ from $1/B$ and use $y^3$ for the weight.
The residual $1-l^2 y^2$ is at most its previous value squared.
After $m$ updates the sufficient test for $n$ Picard rounds is
$ 3(1-(R/(2B))^2)^(2^m) <= 1/(8 dot 2^n). $
This gives the same full width bound $R t/2^n$. For any positive masses
choose $R$ as above, take $B=16R$, and set
$ P/R=((0,0,0),(4,0,0),(0,4,0)), $
$ V/R=((0,0,0),(-20,20,0),(0,20,20)). $
The first edge starts at $4R$ with derivative $-20R$, is below $3R$
at $t=1/10$, and exceeds $4R$ for every $t>=2$. The earlier dilation
test fails at every positive change of clock rate.

#pagebreak()
= A checked comparison on one expanding launch

The first restricted condition of §7 holds for the following data with
$R=8$. The masses are $(1,2,3)$ and the query concerns edge $0,1$:
$ P=((0,0,0),(10,0,0),(0,12,0)), $
$ V=((0,0,0),(50,0,0),(0,1201/20,1/20)). $
Edges $01$ and $02$ have initial fractional rates of length change $5$
and $5+1/240$. The triangle changes shape, and the third body's initial
velocity leaves the plane of the positions.

*Methods.* A Go producer proposes rounded power-log coefficients. An
independent checker bounds defects of the equations and inverse-cube
weights using exact arithmetic. Successful checks give enclosures
without requiring that any proposed coefficient equal a true Taylor
coefficient. The sequential comparison uses validated local Taylor
polynomials in normalized positions and physical velocities. Its mesh
has $19+6j$ steps to $T=2^j$. For the batch the direct method inspects
one table and the chain reuses each verified prefix.

*Protocol.* The table gives median elapsed seconds over five runs on
an Apple M4 Pro, with one worker per program, alternating execution
order. Each run starts fresh processes. Totals include generation,
certificate I/O, checking, readout and outward rounding. The 22-time
batch contains zero and every $2^j$ for $0<=j<=20$.

#set table(inset: 5pt, stroke: (x, y) => (bottom: 0.4pt + rgb("#cdd8d8")))
#table(columns: (1.3fr, 0.55fr, 1fr, 1fr, 1fr), align: (left, right, right, right, right),
  [*Time*], [*Bits*], [*Direct*], [*Chain*], [*Chain steps*],
  [$1$], [64], [0.787], [0.830], [19],
  [$2^20$], [64], [1.434], [10.479], [139],
  [22 times], [64], [1.556], [10.503], [139],
  [$1$], [128], [4.767], [2.544], [19],
  [$1$], [256], [5 timeouts], [8.989], [19],
)

At $T=2^20$ both methods returned the same interval after rounding:
$ frac([15471909572348963189877079957,15471909572348963189877079962], 2^68). $
Most of the difference in elapsed time came from verification. Reading
an already verified chain endpoint was cheaper than evaluating a
verified formula. At 256 bits the direct checker exceeded the 20-second
limit in all five runs. A separate extended replay succeeded for both
methods with overlapping intervals; it is excluded from the timings.

The measurements [7] concern these implementations on this launch.
For example, at the far horizon the analytic width estimate of §7
allows $n=87$ terms, but a rounded proposal of degree 13 passed the
independent check. These are different guarantees. The rounded producer
has no general stopping rule. Neither the flyby construction nor the
Bernstein construction was benchmarked.

#pagebreak()
= Verification and references

The formal development [7] uses Lean and Mathlib 4.36.0. The spatial
initial value problem is `ThreeBody.Solves`; derivatives at the endpoints
are ordinary derivatives. The table relates to the physical solution
through exact-real identities and inequalities. In namespace
`ThreeBody.Spatial.Clip` the correspondence is:

#set table(inset: (x: 5pt, y: 3pt), stroke: (x, y) => (bottom: 0.4pt + rgb("#cdd8d8")))
#table(columns: (1fr, 1.35fr), align: left,
  [*Source*], [*Principal declarations*],
  [#src("ClippedWeight"), #src("ClippedForce")], [`approx`, `Band.error`],
  [#src("ClippedFlow"), #src("ClippedError")], [`Flight.velocity_error`, `Flight.position_error`],
  [#src("ClippedRows"), #src("ClippedPrediction")], [`generated`, `Plan.exact`, `Flight.truncation`],
  [#src("ClippedClock"), #src("ClippedGuard")], [`Flight.variation`, `Guard.sound`, `Guard.query`, `Guard.order_floor`],
  [#src("ClippedComplete")], [`Flight.complete`, `hyperbolic_iff`, `AllGuard.forecast`],
  [#src("ClippedExistence")], [`Guard.exists_flight`, `Flight.unique`, `escape_iff`],
  [#src("ClippedState")], [`Ticket.accepts_iff`, `Ticket.Accept.bound`],
  [#src("ClippedDomain")], [`general_prediction`, `global_iff`],
)

Run `lake build` and `lake env lean Play.lean` from the root at the
revision below. The audit for these main results reports only
`propext`, `Classical.choice` and `Quot.sound`. The source also checks
the two restricted constructions (`SpatialReadout` and `FlybyExample`).
The empirical measurements, implementation timing, interval-search
argument and comparisons to the literature are not Lean theorems.

== References

#set text(size: 10pt)
#citekey("1") M. Bessenyei and Zs. Páles.
#link("https://doi.org/10.1007/s11784-020-00845-x")[Applications of the Bielecki renorming technique].
Journal of Fixed Point Theory and Applications 23 (2021).

#citekey("2") M. Antoñana, P. Chartier, J. Makazaga and A. Murua.
#link("https://doi.org/10.1137/20M1314719")[Global time-renormalization of the gravitational N-body problem].
See also arXiv:2001.01221, Theorem 3 and Remark 9.

#citekey("3") N. Duignan, R. Moeckel, R. Montgomery and G. Yu.
#link("https://doi.org/10.1007/s00205-020-01542-2")[Chazy-type asymptotics and hyperbolic scattering for the n-body problem].
Archive for Rational Mechanics and Analysis (2020), Theorem 4.1.

#citekey("4") `flyryan/three-body-lean`.
#link("https://github.com/flyryan/three-body-lean/blob/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec/docs/drafts/escape_computation.md")[Reconstructing escape data].
Research draft, revision `dcfa48c`, equations HC4–5.

#citekey("5") J. Féjoz, A. Knauf and R. Montgomery.
#link("https://doi.org/10.1088/1361-6544/ac288d")[Classical n-body scattering with long-range potentials].
Nonlinearity (2021), Definition 1.9 and Theorem 2.2.

#citekey("6") R. Duff (research direction).
#link("https://github.com/flyryan/three-body-lean/blob/421224c29672263f69e7c91c346b84d564590b78/papers/reading/Escape.pdf")[Escape without a later binary collision].
Research draft, December 2026, Theorem 1.

#citekey("7") #link(repo + "/tree/" + rev)[Three-body experiments in Lean].
Proofs, #link(repo + "/blob/" + rev + "/COST.md")[cost contract and protocol],
#link(repo + "/blob/" + rev + "/cmd/horizon/horizon.csv")[raw measurements].
Revision #raw(rev).

#citekey("8") J.-P. Lessard and C. Reinhardt.
#link("https://doi.org/10.1137/13090883X")[Rigorous numerics for nonlinear differential equations using Chebyshev series].
SIAM Journal on Numerical Analysis (2014), §2.

#citekey("9") Y. Benhadj-Djilali.
#link("https://doi.org/10.33774/coe-2026-f68fq")[Three-body problem solution: Global regularization and certified computational evaluation].
Preprint, 15 December 2026, §7.
