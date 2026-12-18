# R20a-jet · Finding the equations before the date

[Research register](../RESEARCH.md) · [R20a §16](R20a.md#16-one-equation-space-for-all-nonzero-dates) ·
[Source comparison](../PRIOR_WORK.md#tb-124--selecting-orbit-equations-from-one-launch)

**Version 1 · 18 December 2026 · TB-124 · Paper proof.**
Given a rational spatial launch and a degree `D`, can we find all
degree-`≤D` rational equations true along the motion, and use them
in the relative endpoint test, in polynomial bit cost for the
equation step? **Yes.** The important distinction is between the
equations used to test a table and the equations used to prove it
sound. They need not be the same.

## 1. Statement

Set `G=1`. The input of length `L` specifies three positive rational
masses, distinct rational positions and arbitrary rational velocities.
Use the [undamped 21-variable lift](R16.md#1-field-and-precise-sufficient-condition)
with the three **positive** reciprocal gaps at launch `s`. Write `A`
for Lie differentiation along its unit-time field, of degree at most
five. Let

```
I_D = {g ∈ ℚ[z] : deg g ≤ D and g vanishes on the lifted launch germ}.
E_D = the common real zero set of I_D.
```

The analytic germ exists in both signs; each identity extends on the
connected maximal ordinary interval. In `poly(L+D+1)` bit operations
one can output a rational basis of `I_D` and a rational polynomial
system `H` containing that basis with

```
H(s) = 0,        A H = U H.
```

This includes writing `U`. The bound is in the **value** of `D`.
The output depends on neither the date nor the record. Degrees of
the extra rows and multipliers can exceed `D`. No polynomial here
is proposed as a practical size estimate.

For **every** signed rational date, precision and candidate record
`c`, the [relative test](../ThreeBody/EndpointEquations.lean#L203-L227)
on `E_D` passes iff it passes on the zeros of **some** finite list
of degree-`≤D` rational launch-germ identities. Acceptance gives
ordinary continuation and the checked physical answer. In particular
every successful §16 record at nonzero step passes unchanged for
this degree, regardless of its cofactor cap. At zero the result still
uses **unit-field** identities; vanishing at launch alone is a
different comparator for the zero field.

## 2. A stopping test using two linear solves

For `k = 1,2,4,…` do the following.

1. Form the rational kernel `W_k` of the rows
   `(A^j z^α)(s)`, `0≤j≤k`, `|α|≤D`, splitting each algebraic row
   into rational coordinates as in §3. Compute a basis by elimination.
2. For **each** basis polynomial `g`, put `g_i=A^i g`. Try
   `1≤l≤k` until the following coefficient equations have a solution:

   ```
   g_l = u_0 g_0 + … + u_(l−1) g_(l−1),       deg u_i ≤ k.
   ```

   The `g_i` are known. Only the coefficients of the `u_i` are
   unknown. If any basis member fails all lengths, double `k` and
   start over. An empty basis succeeds.
3. Return the basis and concatenate the successful lists
   `g_0,…,g_(l−1)`. The blocks of `U` shift each list by one row,
   using the solved combination for its last derivative.

Every true identity is in `W_k`, by differentiation. Conversely all
returned rows start at zero because `l−1≤k`. On the lifted solution
they solve a homogeneous linear equation with continuous coefficients,
so stay zero. This proves `W_k=I_D` **whenever the test succeeds**.
No rank plateau is a stopping rule. For instance with `x'=1` at
`x=0`, the first `m` derivatives of `x^(m+1)` vanish there.

Why is there a uniform polynomial stop even though the basis changes
at every trial? [Novikov–Yakovenko, Theorem 4](https://doi.org/10.5802/aif.1683)
applies to *any* seed of degree at most `D`, field and seed degrees
bounded by `max(5,D)`, in **21** variables. The chain of ideals
`(g_0,…,g_i)` stabilizes by a polynomial in `D+1` for this fixed
dimension. At the first redundant row all degrees are at most
`D+4l`. The Hermann bound used in their §2.4 gives a representation
with multiplier degrees polynomial in `D+4l+1` in the same dimension.
Solvability over the complex numbers implies rational solvability by
row reduction of this rational linear system. Thus one polynomial
budget suffices simultaneously for every possible basis row. The
algorithm need not evaluate the bound or know its constants.

This uses established ideal stabilization, as in
[Boreale §5.1](https://arxiv.org/abs/1708.05377). The independent
prefix solves avoid carrying a new basis of products from one
refinement round to the next.

**If only the basis is wanted**, one kernel suffices. By
[Binyamini Cor. 1](https://arxiv.org/abs/1406.1858) take
`k=2^22 (max(D,20)+80)^21` in step 1. A nonidentity has finite
contact order at most `k`; at a stationary point even the value
alone suffices. See also [Lemma 5](https://arxiv.org/abs/1510.00120).
The same cutoff applied at every real start to each returned seed
describes the invariant core in §4 by simultaneous vanishing of
derivatives through `k`. This alternative uses analyticity and the
contact theorem for propagation. The doubling version supplies
explicit polynomial identities for the existing Lean transfer rule
and can stop well before this cutoff.

## 3. Uniform arithmetic including failed trials

Write `a_e=1/|x_i−x_j|² ∈ ℚ_{>0}` at launch. Build an independent
list of square classes by testing, for each `a_e`, whether its ratio
to any subset product of the list is a rational square. This takes
only integer square-root tests on reduced numerators and denominators.
Use the positive square root of any successful ratio; otherwise append
`a_e`. No factorization oracle is needed.

The square-free products of the selected radicals give a basis of a
field `K` of degree at most eight. Indeed, inductively the independent
sign flips act with distinct characters on these products. A nonzero
element whose square is rational is an eigenvector of every flip,
hence a rational multiple of one product. A new independent class
therefore gives a quadratic extension with its own flip. Coordinates
of `s` and the multiplication table have `O(L+1)` bit heights.
Splitting into this basis is essential: treating dependent radicals
as independent loses true equations.

At trial `k` all derivatives through order `k` have degree at most
`D+4k`, hence polynomially many monomials. Clear the field coefficients
with one integer `b` of bit length `O(L+1)`, so `bA` has integer
coefficients. On degree `m` its coefficient one-norm grows by a
factor at most `max(1,m) 2^O(L+1)` per application. Thus for monomial
seeds the numerator and denominator `b^j` through order `k` have
`O(1+k(L+log(D+k+2)))` bits per coefficient. Evaluating at `s` adds
only polynomial height: use a common denominator for launch and
multiplication constants, raised to at most twice the evaluated
degree plus one. Each multiplication has bounded dimension and
costs `O(L+1)` additional bits on this grid.

After clearing denominators the first matrix has polynomial dimensions
and entry bits in `L+D+k+1`. Rational elimination with reduced fractions
or fraction-free elimination has polynomial bit cost: pivoted Schur
complement entries are ratios of minors and an `r`-row minor of
`h`-bit entries has `O(r(h+log(r+1)))` bits. Take free variables one
unit vector at a time. Clear each resulting seed's denominators once;
the derivative estimate now adds its initial height. The second solves
involve products of degree at most `D+5k` and the same minor bound
applies. There are only polynomially many solves at this trial, none
feeding their output back into the next trial. Summing through the
first doubling above the uniform bound proves the claimed bit cost.

## 4. What the checker needs

Let `F=Z(H)`. We have `s∈F⊆E_D`. By
[`Relative.restrict`](../ThreeBody/EndpointEquations.lean#L215-L227),
acceptance on `E_D` implies acceptance on `F`. Multiply `U` by the
signed rational step. The polynomial identity is now exactly the
one needed by [`transfer`](../ThreeBody/EndpointEquations.lean#L239-L247)
with sufficiently large degree caps. Hence ordinary existence and
accuracy follow without assuming that the requested date is reachable.
This argument also works at step zero.

In fact `F` is the largest invariant subset of `E_D` for the unit
field: any trajectory staying in `E_D` locally has every listed
derivative zero at its start, and the block system propagates them.
Compare [Simmons–Platzer, Theorem 96](https://arxiv.org/abs/2301.10935).
It is safe to check directly on `F` too, potentially accepting more
tables at the increased degree. **Do not infer invariance of `E_D`.**
For example take `x'=1, y'=2x, z'=y−x²` at the origin. The orbit
`(t,t²,0)` has only `z=0` up to linear span at degree one. Most
points of that plane immediately leave it.

Any competing degree-`≤D` identity list has zero set containing
`E_D`, so the same restriction lemma proves transfer to `E_D`.
Conversely the returned basis is itself such a list. This proves the
table-by-table equivalence. The basis has at most `binom(D+21,21)`
members. Insert it in all three slots of
[`check_iff`](../ThreeBody/EndpointRelative.lean#L28-L71), with
polynomial **additional** message length and still 63 real state
variables. Unrestricted records also transfer, so ordinary-domain
completeness follows from [R20a](R20a.md). The sign solver need
not see the auxiliary derivative equations.

For a fixed launch there even exists a finite `D₀` after which
`E_D` is the zero set of **all** rational orbit identities, by
Noetherianity applied to their union. The prefix test does not
recognize `D₀`. For a varying launch it gives no uniform bound on
`D₀` in `L`.

## 5. Verification target

The two Lean lemmas above cover the final restriction and transfer.
The selector, arithmetic and external chain bound are paper results.
A first independent Lean contract could take a rational basis,
prefix lengths and multipliers, verify launch zeros and the shift
identities, and deduce physical correctness for the test on **only
the seeds**. This needs neither the external bound nor completeness
of the supplied basis. Add exact kernel verification to get maximality.

For [R16](R16.md) the missing implication is geometric: do the
selected equations leave enough separation for short inequalities
at each doubling? An algebraic zero set may contain many states never
approached by the launch. Polynomial selection does not price the
original fixed-cap §16 basis or solve this separation question.

## 6. Checked derivative lists and seed-only prediction

**Version 2 · TB-108, review 6970 · Lean.** The finite implication
in §5 now holds for arbitrary list lengths, including an empty family.
There are two separate conclusions.

* **Soundness without completeness.** For each rational seed `gᵢ`
  choose `rᵢ ≥ 0` and rational polynomials `uᵢⱼ`. Verify

  ```
  (A^j gᵢ)(s) = 0                   (0 ≤ j ≤ rᵢ),
  A^(rᵢ+1) gᵢ = ∑ⱼ uᵢⱼ A^j gᵢ        (0 ≤ j ≤ rᵢ in the sum).
  ```

  If the three-state integer violation test guarded by **only the
  seeds** is unsatisfiable, the proposed answer is correct. This
  includes ordinary existence, uniqueness and joint physical accuracy
  for either time sign and zero. No degree bound, span assumption or
  prior existence of a trajectory is required.
* **Finite kernel criterion.** Suppose in addition that the seeds
  have degree at most `D` and span at least the degree-`D` kernel of
  evaluations of orders `0,…,k` at launch. That kernel equals the
  kernel of **all** derivative evaluations in the degree window.
  For each candidate table the seed test passes iff there exists a
  finite list of degree-`≤D` rational polynomials whose derivatives
  of every order vanish at launch and whose relative test passes
  on that same table. This comparison uses formal derivatives.

**Proof.** For each list take the shift matrix with superdiagonal
ones and the supplied multipliers in the final row. Use §16's
capture theorem separately for each list with common degree cap the
largest degree among all rows and matrix entries. The unit-field
space is contained in every scaled space: multiplying the derivative
by any rational step preserves product-space membership, including
at zero. Its scaled zero set therefore implies the seed equations.
Restrict the accepted table to that smaller set for the propagation
proof. The shift matrices never need to enter the violation question.

The ideal of polynomial multiples of a list is closed under `A`:
use the matrix on generators and the Leibniz rule on multiples.
Evaluation at launch kills this ideal. Hence all derivatives of each
seed vanish there. For each fixed order the evaluated derivative
is rational-linear, so it vanishes on their span. The stated finite
kernel inclusion now proves equality, with no appeal to a plateau
of dimensions. Every competing list lies in that span. Restricting
its table to the seed zeros proves one implication; the seeds
themselves witness the converse.

**Discovery.** [R20a §17](R20a.md#17-learning-inequalities-on-a-hidden-invariant-set)
also applies if its hidden set is just the seed zeros. In its cap
`d`, count the degrees of the shift lists and multipliers and the
heights of the seeds. No bound on the heights of later derivatives
or multipliers enters the decision count or message lengths. The
search uses its own short equations; it does not read these lists.

[Prefix proofs](../ThreeBody/EndpointJetSeeds.lean) ·
[Discovery](../ThreeBody/EndpointRestrictedScan.lean) `from_prefixes` ·
[Contracts](../scripts/contracts/Discovery.lean) `seed_prediction`,
`seed_kernel`. The finite span inclusion is a hypothesis. Computing
and checking the launch kernel, the arithmetic and uniform stopping
bound, and identifying the formal kernel with analytic germ identities
remain paper dependencies for the full selector in §1.
