module

public import ThreeBody.EndpointSquare
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-115. Representation-specific blow-up of the expanded symbolic
squaring map used by `EndpointSquare`. The scalar quadratic map
`x ↦ x + x²` already forces doubly exponentially many syntactic terms
in the expanded list representation. Thus no polynomial list-size
bound can hold for `EndpointSquare.build` even on a one-dimensional
quadratic subsystem; compression of the signed endpoint search needs
a different representation or additional analytic structure. -/

@[expose] public section
namespace ThreeBody.EndpointCompression
open BlockArc BlockLearn BlockCheck EndpointPolynomial EndpointSquare

/-- Coordinate 0 of body 0. -/
def c0 : Coord := .inl (.inl (0, 0))

/-- The scalar map `x ↦ x + x²` on coordinate `c0`, and zero elsewhere. -/
def quadratic : Map := fun i =>
  if i = c0 then [(1, [c0]), (1, [c0, c0])] else num 0

@[simp] theorem quadratic_c0 :
    quadratic c0 = [(1, [c0]), (1, [c0, c0])] := by
  simp [quadratic]

theorem length_mul (p q : Poly) : (mul p q).length = p.length * q.length := by
  induction p with
  | nil => simp [mul]
  | cons t p ih =>
    simp [mul, Nat.add_comm, Nat.mul_comm, Nat.left_distrib]

theorem length_num (a : ℚ) : (num a).length = 1 := by simp [num]

theorem length_product_replicate (f : Map) (k : ℕ) :
    (product f (List.replicate k c0)).length = (f c0).length ^ k := by
  induction k with
  | zero => simp [product, num]
  | succ k ih =>
    rw [List.replicate_succ, product, length_mul, ih]
    simp [pow_succ, Nat.mul_comm]

theorem replicate_append (n m : ℕ) (x : Coord) :
    List.replicate n x ++ List.replicate m x = List.replicate (n + m) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, ih]
    have h : n + 1 + m = (n + m) + 1 := by omega
    rw [h, List.replicate_succ]

theorem mem_mul {p q : Poly} {t u : ℚ × List Coord}
    (hp : t ∈ p) (hq : u ∈ q) :
    (t.1 * u.1, t.2 ++ u.2) ∈ mul p q := by
  unfold mul
  induction p with
  | nil => simp at hp
  | cons v p ih =>
    rcases v with ⟨a, l⟩
    rw [List.mem_cons] at hp
    rcases hp with h | hp
    · cases h
      rw [List.flatMap_cons, List.mem_append]
      left
      exact List.mem_map.mpr ⟨u, hq, rfl⟩
    · rw [List.flatMap_cons, List.mem_append]
      right
      exact ih hp

theorem mem_replace_of_mem {f : Map} {p : Poly} {a : ℚ} {l : List Coord}
    (hm : (a, l) ∈ p) {u : ℚ × List Coord}
    (hu : u ∈ product f l) :
    (a * u.1, u.2) ∈ replace f p := by
  induction p with
  | nil => simp at hm
  | cons v p ih =>
    rcases v with ⟨b, l'⟩
    rw [List.mem_cons] at hm
    unfold replace
    rw [List.mem_append]
    rcases hm with h | hm
    · cases h
      left
      have hmem := mem_mul (p := num a) (q := product f l)
        (t := (a, ([] : List Coord))) (u := u) (by simp [num]) hu
      simpa using hmem
    · right
      exact ih hm

theorem top_mem_product {f : Map} {k m : ℕ}
    (h : (1, List.replicate m c0) ∈ f c0) :
    (1, List.replicate (k * m) c0) ∈ product f (List.replicate k c0) := by
  induction k with
  | zero => simp [product, num]
  | succ k ih =>
    rw [List.replicate_succ, product]
    have hmul := mem_mul h ih
    simp only [one_mul] at hmul
    have hword : List.replicate m c0 ++ List.replicate (k * m) c0 =
        List.replicate ((k + 1) * m) c0 := by
      rw [replicate_append]
      congr 1
      ring
    rw [← hword]
    exact hmul

theorem top_mem_build (j : ℕ) :
    (1, List.replicate (2 ^ (2 ^ j)) c0) ∈ (build quadratic 0 j).out c0 := by
  induction j with
  | zero => simp [build, quadratic_c0]
  | succ j ih =>
    let p := build quadratic 0 j
    have hprod := top_mem_product (f := p.out)
      (k := 2 ^ (2 ^ j)) (m := 2 ^ (2 ^ j)) ih
    have hmem := mem_replace_of_mem (f := p.out) (p := p.out c0) ih hprod
    have hpow : 2 ^ (2 ^ (j + 1)) =
        2 ^ (2 ^ j) * 2 ^ (2 ^ j) := by
      rw [show (2 : ℕ) ^ (j + 1) = 2 ^ j + 2 ^ j by rw [pow_succ]; ring]
      rw [pow_add]
    change (1, List.replicate (2 ^ (2 ^ (j + 1))) c0) ∈
      replace p.out (p.out c0)
    simpa [p, hpow] using hmem

/-- Any term of `p` contributes at least its substituted product's length. -/
theorem length_replace_ge_product {f : Map} {p : Poly} {a : ℚ} {l : List Coord}
    (hm : (a, l) ∈ p) : (product f l).length ≤ (replace f p).length := by
  induction p with
  | nil => simp at hm
  | cons v p ih =>
    rcases v with ⟨b, l'⟩
    rw [List.mem_cons] at hm
    unfold replace
    rw [List.length_append, length_mul, length_num, one_mul]
    rcases hm with h | hm
    · cases h
      omega
    · have := ih hm
      omega

theorem build_length_ge_two (j : ℕ) :
    2 ≤ ((build quadratic 0 j).out c0).length := by
  induction j with
  | zero => simp [build, quadratic_c0]
  | succ j ih =>
    let p := build quadratic 0 j
    let L := 2 ^ (2 ^ j)
    have top := top_mem_build j
    have hL : 1 ≤ L := Nat.one_le_pow _ _ (by norm_num)
    have hprod := length_product_replicate p.out L
    have hge : 2 ^ L ≤ (product p.out (List.replicate L c0)).length := by
      rw [hprod]
      exact Nat.pow_le_pow_left ih L
    have hle : (product p.out (List.replicate L c0)).length ≤
        (replace p.out (p.out c0)).length :=
      length_replace_ge_product (f := p.out) (p := p.out c0) top
    have htwo : 2 ≤ 2 ^ L := by
      simpa using Nat.pow_le_pow_right (by norm_num : (1:ℕ) ≤ 2) hL
    exact htwo.trans (hge.trans hle)

/-- Doubly exponential syntactic term explosion for the symbolic squaring map. -/
theorem build_length_ge_succ (j : ℕ) :
    2 ^ (2 ^ (2 ^ j)) ≤ ((build quadratic 0 (j + 1)).out c0).length := by
  let p := build quadratic 0 j
  let L := 2 ^ (2 ^ j)
  have top := top_mem_build j
  have hprod := length_product_replicate p.out L
  have hge : 2 ^ L ≤ (product p.out (List.replicate L c0)).length := by
    rw [hprod]
    exact Nat.pow_le_pow_left (build_length_ge_two j) L
  have hle : (product p.out (List.replicate L c0)).length ≤
      (replace p.out (p.out c0)).length :=
    length_replace_ge_product (f := p.out) (p := p.out c0) top
  change 2 ^ L ≤ (replace p.out (p.out c0)).length
  exact hge.trans hle


/-- The single monomial `x^k` on coordinate `c0`. -/
def mono (k : ℕ) : Poly := [(1, List.replicate k c0)]

theorem power_var (k : ℕ) : power (var c0) k = mono k := by
  induction k with
  | zero => simp [power, num, mono]
  | succ k ih =>
    rw [power, ih]
    have hrep : List.replicate k c0 ++ [c0] = List.replicate (k + 1) c0 := by
      simpa using replicate_append k 1 c0
    simp [mono, var, mul, hrep]

theorem build_out_e (f : Map) (e j : ℕ) :
    (build f e j).out = (build f 0 j).out := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp [build, square, ih]

theorem top_mem_cost (e j : ℕ) :
    (1, List.replicate (e * 2 ^ (2 ^ j - 1)) c0) ∈
      (build quadratic e j).cost c0 := by
  induction j with
  | zero =>
    simp [build, power_var, mono]
  | succ j ih =>
    let p := build quadratic e j
    let L := 2 ^ (2 ^ j)
    let M := e * 2 ^ (2 ^ j - 1)
    have hsrc : (1, List.replicate L c0) ∈ p.out c0 := by
      rw [show p.out c0 = (build quadratic 0 j).out c0 by
        simp [p, build_out_e]]
      simpa [L] using top_mem_build j
    have hprod : (1, List.replicate (M * L) c0) ∈
        product p.out (List.replicate M c0) := by
      simpa [M, L] using (top_mem_product (f := p.out) (k := M) (m := L) hsrc)
    have hmem := mem_replace_of_mem (f := p.out) (p := p.cost c0) ih hprod
    have hpow : e * 2 ^ (2 ^ (j + 1) - 1) = M * L := by
      have hpos : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
      have htwo : 2 ^ (j + 1) = 2 ^ j * 2 := by rw [pow_succ]
      have hexp : 2 ^ (j + 1) - 1 = (2 ^ j - 1) + 2 ^ j := by
        rw [htwo]
        omega
      rw [hexp, pow_add]
      simp only [M, L]
      ring
    change (1, List.replicate (e * 2 ^ (2 ^ (j + 1) - 1)) c0) ∈
      p.cost c0 ++ replace p.out (p.cost c0)
    rw [List.mem_append]
    right
    simpa [p, hpow] using hmem

theorem cost_length_ge_succ (e j : ℕ) :
    2 ^ (e * 2 ^ (2 ^ j - 1)) ≤
      ((build quadratic e (j + 1)).cost c0).length := by
  let p := build quadratic e j
  let M := e * 2 ^ (2 ^ j - 1)
  have top := top_mem_cost e j
  have hprod := length_product_replicate p.out M
  have hge : 2 ^ M ≤ (product p.out (List.replicate M c0)).length := by
    rw [hprod]
    have htwo : 2 ≤ (p.out c0).length := by
      rw [show p.out c0 = (build quadratic 0 j).out c0 by
        simp [p, build_out_e]]
      exact build_length_ge_two j
    exact Nat.pow_le_pow_left htwo M
  have hle : (product p.out (List.replicate M c0)).length ≤
      (replace p.out (p.cost c0)).length := by
    apply length_replace_ge_product (f := p.out) (p := p.cost c0)
    simpa [p, M] using top
  have hcost : ((build quadratic e (j + 1)).cost c0).length =
      (p.cost c0).length + (replace p.out (p.cost c0)).length := by
    simp [build, square, p, List.length_append]
  change 2 ^ M ≤ ((build quadratic e (j + 1)).cost c0).length
  rw [hcost]
  omega


section CircuitDegree

noncomputable section
open Polynomial

/-- The scalar quadratic polynomial `x + x²`. -/
def quadP : Polynomial ℚ := X + X ^ 2

theorem quadP_natDegree : quadP.natDegree = 2 := by
  unfold quadP
  rw [add_comm, natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · simp

/-- `N`-fold composition of `x ↦ x + x²`. -/
def iterPoly : ℕ → Polynomial ℚ
  | 0 => X
  | n + 1 => quadP.comp (iterPoly n)

theorem iterPoly_natDegree (n : ℕ) : (iterPoly n).natDegree = 2 ^ n := by
  induction n with
  | zero => simp [iterPoly]
  | succ n ih =>
    rw [iterPoly, natDegree_comp, quadP_natDegree, ih, pow_succ]
    ring

/-- A binary arithmetic expression over `ℚ` in one variable. -/
inductive Expr where
  | const (a : ℚ)
  | var
  | add (p q : Expr)
  | mul (p q : Expr)

namespace Expr

def poly : Expr → Polynomial ℚ
  | .const a => C a
  | .var => X
  | .add p q => poly p + poly q
  | .mul p q => poly p * poly q

def size : Expr → ℕ
  | .const _ => 1
  | .var => 1
  | .add p q => size p + size q + 1
  | .mul p q => size p + size q + 1

/-- A circuit of `s` nodes has degree at most `2^s`. -/
theorem natDegree_le_pow (e : Expr) :
    e.poly.natDegree ≤ 2 ^ e.size := by
  induction e with
  | const a => simp [poly, size, natDegree_C]
  | var => simp [poly, size, natDegree_X]
  | add p q hp hq =>
    have hmax := natDegree_add_le p.poly q.poly
    have hsum : p.poly.natDegree + q.poly.natDegree ≤
        2 ^ p.size + 2 ^ q.size := add_le_add hp hq
    have hle1 : 2 ^ p.size ≤ 2 ^ (p.size + q.size) :=
      Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.le_add_right _ _)
    have hle2 : 2 ^ q.size ≤ 2 ^ (p.size + q.size) :=
      Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.le_add_left _ _)
    calc
      (p.poly + q.poly).natDegree
          ≤ max p.poly.natDegree q.poly.natDegree := hmax
      _ ≤ p.poly.natDegree + q.poly.natDegree := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      _ ≤ 2 ^ p.size + 2 ^ q.size := hsum
      _ ≤ 2 ^ (p.size + q.size) + 2 ^ (p.size + q.size) := add_le_add hle1 hle2
      _ = 2 ^ ((p.size + q.size) + 1) := by
        rw [pow_succ]
        ring
      _ = 2 ^ (size (.add p q)) := by simp [size]
  | mul p q hp hq =>
    have hprod := natDegree_mul_le (p := p.poly) (q := q.poly)
    have hsum : p.poly.natDegree + q.poly.natDegree ≤
        2 ^ p.size + 2 ^ q.size := add_le_add hp hq
    have hle1 : 2 ^ p.size ≤ 2 ^ (p.size + q.size) :=
      Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.le_add_right _ _)
    have hle2 : 2 ^ q.size ≤ 2 ^ (p.size + q.size) :=
      Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.le_add_left _ _)
    calc
      (p.poly * q.poly).natDegree
          ≤ p.poly.natDegree + q.poly.natDegree := hprod
      _ ≤ 2 ^ p.size + 2 ^ q.size := hsum
      _ ≤ 2 ^ (p.size + q.size) + 2 ^ (p.size + q.size) := add_le_add hle1 hle2
      _ = 2 ^ ((p.size + q.size) + 1) := by
        rw [pow_succ]
        ring
      _ = 2 ^ (size (.mul p q)) := by simp [size]

end Expr

/-- Any arithmetic expression computing the `N`-fold quadratic iterate
as a polynomial has at least `N` nodes. -/
theorem circuit_size_ge (N : ℕ) (e : Expr) (h : e.poly = iterPoly N) :
    N ≤ e.size := by
  by_contra hlt
  have hN : e.size < N := Nat.lt_of_not_ge hlt
  have hdeg := e.natDegree_le_pow
  rw [h, iterPoly_natDegree] at hdeg
  have hstrict : 2 ^ e.size < 2 ^ N :=
    Nat.pow_lt_pow_right (by norm_num : 1 < 2) hN
  omega


/-- `N`-fold composition of an arbitrary univariate polynomial. -/
def iteratePol (p : Polynomial ℚ) : ℕ → Polynomial ℚ
  | 0 => X
  | n + 1 => p.comp (iteratePol p n)

theorem iteratePol_natDegree (p : Polynomial ℚ) (n : ℕ) :
    (iteratePol p n).natDegree = p.natDegree ^ n := by
  induction n with
  | zero => simp [iteratePol]
  | succ n ih =>
    rw [iteratePol, natDegree_comp, ih, pow_succ]
    ring

/-- The additive even-power guard polynomial for `N` iterates. -/
def guardPol (p : Polynomial ℚ) (e N : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range N, (iteratePol p k) ^ e

theorem guardPol_natDegree_succ (p : Polynomial ℚ) (e j : ℕ)
    (hd : 2 ≤ p.natDegree) (he : 0 < e) :
    (guardPol p e (j + 1)).natDegree = e * p.natDegree ^ j := by
  let term : ℕ → Polynomial ℚ := fun k => (iteratePol p k) ^ e
  have hterm (k) : (term k).natDegree = e * p.natDegree ^ k := by
    simp [term, natDegree_pow, iteratePol_natDegree]
  have hdgt : 1 < p.natDegree := by omega
  have hlow {k} (hk : k < j) :
      (term k).natDegree < e * p.natDegree ^ j := by
    rw [hterm]
    apply Nat.mul_lt_mul_of_pos_left _ he
    exact Nat.pow_lt_pow_right hdgt hk
  have hzero {k} (hk : k < j) :
      (term k).coeff (e * p.natDegree ^ j) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    exact hlow hk
  have hpos : 0 < e * p.natDegree ^ j :=
    Nat.mul_pos he (pow_pos (by omega : 0 < p.natDegree) j)
  have hlast_ne : (term j).coeff (e * p.natDegree ^ j) ≠ 0 := by
    rw [← hterm j, coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr
    intro h0
    have hdeg := hterm j
    rw [h0] at hdeg
    simp only [natDegree_zero] at hdeg
    exact hpos.ne' hdeg.symm
  have hcoeff_sum :
      (guardPol p e (j + 1)).coeff (e * p.natDegree ^ j) =
        ∑ k ∈ Finset.range (j + 1), (term k).coeff (e * p.natDegree ^ j) := by
    unfold guardPol
    rw [AddMonoidAlgebra.coeff_sum]
    simp [Finset.sum_apply, term]
  have hsum_eq :
      (∑ k ∈ Finset.range (j + 1), (term k).coeff (e * p.natDegree ^ j)) =
        (term j).coeff (e * p.natDegree ^ j) := by
    apply Finset.sum_eq_single j
    · intro k hk hne
      have hk' : k < j := by
        rw [Finset.mem_range] at hk
        omega
      exact hzero hk'
    · intro hj
      simp at hj
  have hcoeff_ne : (guardPol p e (j + 1)).coeff (e * p.natDegree ^ j) ≠ 0 := by
    rw [hcoeff_sum, hsum_eq]
    exact hlast_ne
  have hlower : e * p.natDegree ^ j ≤ (guardPol p e (j + 1)).natDegree :=
    le_natDegree_of_ne_zero hcoeff_ne
  have hupper : (guardPol p e (j + 1)).natDegree ≤ e * p.natDegree ^ j := by
    unfold guardPol
    apply natDegree_sum_le_of_forall_le
    intro k hk
    change (term k).natDegree ≤ e * p.natDegree ^ j
    rw [hterm]
    have hk' : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact Nat.mul_le_mul_left e (Nat.pow_le_pow_right (by omega : 1 ≤ p.natDegree) hk')
  exact le_antisymm hupper hlower

/-- General univariate degree obstruction: any expression computing the
`N`-fold composition of a degree at least two polynomial needs at least
`N` nodes. -/
theorem circuit_size_ge_iterate {p : Polynomial ℚ} (hd : 2 ≤ p.natDegree)
    (N : ℕ) (e : Expr) (h : e.poly = iteratePol p N) :
    N ≤ e.size := by
  by_contra hlt
  have hN : e.size < N := Nat.lt_of_not_ge hlt
  have hdeg := e.natDegree_le_pow
  rw [h, iteratePol_natDegree] at hdeg
  have hpow : 2 ^ N ≤ p.natDegree ^ N :=
    Nat.pow_le_pow_left hd N
  have hstrict : 2 ^ e.size < 2 ^ N :=
    Nat.pow_lt_pow_right (by norm_num : 1 < 2) hN
  omega

/-- Any expression computing the scalar quadratic guard polynomial
`Σ_{k<j+1} (iter^k x)^e` needs at least `j` nodes. -/
theorem circuit_size_ge_guard {p : Polynomial ℚ} (hd : 2 ≤ p.natDegree)
    (he : 0 < e) (j : ℕ) (ex : Expr)
    (h : ex.poly = guardPol p e (j + 1)) :
    j ≤ ex.size := by
  by_contra hlt
  have hj : ex.size < j := Nat.lt_of_not_ge hlt
  have hdeg := ex.natDegree_le_pow
  rw [h, guardPol_natDegree_succ p e j hd he] at hdeg
  have hpow : 2 ^ j ≤ p.natDegree ^ j := Nat.pow_le_pow_left hd j
  have he1 : 1 ≤ e := he
  have hmul : p.natDegree ^ j ≤ e * p.natDegree ^ j := by
    simpa using Nat.mul_le_mul_right (p.natDegree ^ j) he1
  have hstrict : 2 ^ ex.size < 2 ^ j :=
    Nat.pow_lt_pow_right (by norm_num : 1 < 2) hj
  omega


/-- An affine polynomial `a X + b`. -/
def affinePoly (a b : ℚ) : Polynomial ℚ := C a * X + C b

/-- Coefficients of the `n`-fold affine iterate. -/
def affinePair (a b : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | n + 1 =>
      let p := affinePair a b n
      (a * p.1, a * p.2 + b)

theorem iteratePol_affine (a b : ℚ) (n : ℕ) :
    iteratePol (affinePoly a b) n =
      C (affinePair a b n).1 * X + C (affinePair a b n).2 := by
  induction n with
  | zero => simp [iteratePol, affinePair]
  | succ n ih =>
    rw [iteratePol, ih, affinePoly]
    simp [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, affinePair]
    ring

/-- A constant-node expression for an affine iterate. -/
def affineExpr (a b : ℚ) (n : ℕ) : Expr :=
  let p := affinePair a b n
  .add (.mul (.const p.1) .var) (.const p.2)

theorem affineExpr_poly (a b : ℚ) (n : ℕ) :
    (affineExpr a b n).poly = iteratePol (affinePoly a b) n := by
  simp [affineExpr, Expr.poly, iteratePol_affine]

theorem affineExpr_size (a b : ℚ) (n : ℕ) :
    (affineExpr a b n).size = 5 := by
  simp [affineExpr, Expr.size]

/-- Degree zero/one maps have a constant-node symbolic expression,
in contrast with the `N`-node lower bound for degree at least two.
The node count does not charge coefficient bit lengths. -/
theorem affine_circuit_size_five (a b : ℚ) (n : ℕ) :
    ∃ e : Expr, e.poly = iteratePol (affinePoly a b) n ∧ e.size = 5 :=
  ⟨affineExpr a b n, affineExpr_poly a b n, affineExpr_size a b n⟩


section SharedCircuit

/-- A binary gate reading two current registers and writing one register. -/
inductive GateKind where
  | add
  | mul

structure Gate (w : ℕ) where
  target : Fin w
  left : Fin w
  right : Fin w
  kind : GateKind

noncomputable def applyGate {w : ℕ} (g : Gate w) (s : Fin w → Polynomial ℚ) :
    Fin w → Polynomial ℚ :=
  fun i =>
    if i = g.target then
      match g.kind with
      | .add => s g.left + s g.right
      | .mul => s g.left * s g.right
    else s i

noncomputable def runGates {w : ℕ} (gs : List (Gate w))
    (s : Fin w → Polynomial ℚ) : Fin w → Polynomial ℚ :=
  gs.foldl (fun s g => applyGate g s) s

/-- Shared-register circuits preserve the degree bound `2^(gates + start)`. -/
theorem runGates_degree {w : ℕ} (gs : List (Gate w))
    (s : Fin w → Polynomial ℚ) (k : ℕ)
    (h : ∀ i, (s i).natDegree ≤ 2 ^ k) :
    ∀ i, (runGates gs s i).natDegree ≤ 2 ^ (k + gs.length) := by
  induction gs generalizing s k with
  | nil =>
    intro i
    simpa [runGates] using h i
  | cons g gs ih =>
    have hstep : ∀ i, (applyGate g s i).natDegree ≤ 2 ^ (k + 1) := by
      intro i
      unfold applyGate
      by_cases hit : i = g.target
      · rw [if_pos hit]
        cases g.kind <;> simp only
        · exact (natDegree_add_le _ _).trans (by
            have h1 := h g.left
            have h2 := h g.right
            calc max (s g.left).natDegree (s g.right).natDegree
                ≤ 2 ^ k + 2 ^ k := max_le (h1.trans (Nat.le_add_right _ _))
                  (h2.trans (Nat.le_add_right _ _))
              _ = 2 ^ (k + 1) := by rw [pow_succ]; ring)
        · exact (natDegree_mul_le).trans (by
            have h1 := h g.left
            have h2 := h g.right
            calc (s g.left).natDegree + (s g.right).natDegree
                ≤ 2 ^ k + 2 ^ k := add_le_add h1 h2
              _ = 2 ^ (k + 1) := by rw [pow_succ]; ring)
      · rw [if_neg hit]
        exact (h i).trans (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega))
    have hk := ih (applyGate g s) (k + 1) hstep
    intro i
    have hlen : k + (g :: gs).length = (k + 1) + gs.length := by simp; omega
    rw [hlen]
    exact hk i

/-- Any shared-register circuit computing the `N`-fold iterate of a
degree at least two univariate polynomial has at least `N` gates. -/
theorem dag_circuit_size_ge_iterate {p : Polynomial ℚ}
    (hd : 2 ≤ p.natDegree) (N : ℕ) {w : ℕ}
    (gs : List (Gate w)) (init : Fin w → Polynomial ℚ)
    (hinit : ∀ i, (init i).natDegree ≤ 1) (out : Fin w)
    (hout : runGates gs init out = iteratePol p N) :
    N ≤ gs.length := by
  have hdeg := runGates_degree gs init 0 (by simpa using hinit) out
  rw [hout, iteratePol_natDegree] at hdeg
  simp only [Nat.zero_add] at hdeg
  by_contra hlt
  have hN : gs.length < N := Nat.lt_of_not_ge hlt
  have hpow : 2 ^ N ≤ p.natDegree ^ N := Nat.pow_le_pow_left hd N
  have hstrict : 2 ^ gs.length < 2 ^ N :=
    Nat.pow_lt_pow_right (by norm_num : 1 < 2) hN
  omega

/-- Shared-register circuit bound for the scalar quadratic guard. -/
theorem dag_circuit_size_ge_guard {p : Polynomial ℚ}
    (hd : 2 ≤ p.natDegree) {e : ℕ} (he : 0 < e) (j : ℕ) {w : ℕ}
    (gs : List (Gate w)) (init : Fin w → Polynomial ℚ)
    (hinit : ∀ i, (init i).natDegree ≤ 1) (out : Fin w)
    (hout : runGates gs init out = guardPol p e (j + 1)) :
    j ≤ gs.length := by
  have hdeg := runGates_degree gs init 0 (by simpa using hinit) out
  rw [hout, guardPol_natDegree_succ p e j hd he] at hdeg
  simp only [Nat.zero_add] at hdeg
  by_contra hlt
  have hj : gs.length < j := Nat.lt_of_not_ge hlt
  have hpow : 2 ^ j ≤ p.natDegree ^ j := Nat.pow_le_pow_left hd j
  have he1 : 1 ≤ e := he
  have hmul : p.natDegree ^ j ≤ e * p.natDegree ^ j := by
    simpa using Nat.mul_le_mul_right (p.natDegree ^ j) he1
  have hstrict : 2 ^ gs.length < 2 ^ j :=
    Nat.pow_lt_pow_right (by norm_num : 1 < 2) hj
  omega

end SharedCircuit

end
end CircuitDegree


section ExactReadout

/-- Exact rational iteration of `x ↦ x + x²`. -/
def iterRat (x : ℚ) : ℕ → ℚ
  | 0 => x
  | n + 1 => let y := iterRat x n; y + y ^ 2

theorem one_le_two_pow_q (k : ℕ) : (1 : ℚ) ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    nlinarith [pow_pos (by norm_num : (0:ℚ) < 2) k]

/-- The scalar quadratic iterate at `1/2` grows at least like `2^k`. -/
theorem iterRat_ge (k : ℕ) :
    (2 : ℚ) ^ k ≤ iterRat (1/2) (k + 2) := by
  induction k with
  | zero => norm_num [iterRat]
  | succ k ih =>
    have hx1 : (1 : ℚ) ≤ iterRat (1/2) (k + 2) :=
      (one_le_two_pow_q k).trans ih
    have hx0 : (0 : ℚ) ≤ iterRat (1/2) (k + 2) := by linarith
    have hsquare : iterRat (1/2) (k + 2) ≤ iterRat (1/2) (k + 2) ^ 2 := by
      simpa [pow_two] using mul_le_mul_of_nonneg_right hx1 hx0
    rw [show k + 1 + 2 = (k + 2) + 1 by omega]
    change (2 : ℚ) ^ (k + 1) ≤
      iterRat (1/2) (k + 2) + iterRat (1/2) (k + 2) ^ 2
    rw [pow_succ]
    nlinarith

/-- The reduced numerator of the exact rational iterate has at least
`N - 2` bits of magnitude. -/
theorem iterRat_num_ge (N : ℕ) (hN : 2 ≤ N) :
    (2 : ℤ) ^ (N - 2) ≤ (iterRat (1/2) N).num := by
  let q := iterRat (1/2) N
  have hq : (2 : ℚ) ^ (N - 2) ≤ q := by
    have h := iterRat_ge (N - 2)
    simpa [q, Nat.sub_add_cancel hN] using h
  have hden1 : (1 : ℚ) ≤ (q.den : ℚ) := by
    have := q.den_pos
    exact_mod_cast (Nat.succ_le_of_lt this)
  have hmul : (2 : ℚ) ^ (N - 2) ≤ (q.num : ℚ) := by
    have h1 : (2 : ℚ) ^ (N - 2) * (q.den : ℚ) ≤ q * (q.den : ℚ) :=
      mul_le_mul_of_nonneg_right hq (by positivity)
    have h2 : (2 : ℚ) ^ (N - 2) ≤ (2 : ℚ) ^ (N - 2) * (q.den : ℚ) := by
      simpa using mul_le_mul_of_nonneg_left hden1
        (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ (N - 2))
    have hnum := Rat.mul_den_eq_num q
    rw [hnum] at h1
    linarith
  exact_mod_cast hmul

end ExactReadout

end ThreeBody.EndpointCompression
