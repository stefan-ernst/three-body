module

public import ThreeBody.EndpointSquare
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

end ThreeBody.EndpointCompression
