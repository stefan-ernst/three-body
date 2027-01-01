module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-252. Sign before normalization. A guessed high-to-low scan
can agree past the first irreversible exit. Only prefixes ending
inside the threshold need to be saved for another round. -/
@[expose] public section
namespace ThreeBody.ColumnSign
open Finset

/-- `x 0` is the most significant raw column. -/
def value (x : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ range n, 2^(n-1-j) * x j

theorem next (x : ℕ → ℤ) (n : ℕ) :
    value x (n+1) = 2 * value x n + x n := by
  unfold value
  rw [sum_range_succ,mul_sum]
  simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,one_mul]
  congr 1
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [show n-j = n-1-j+1 by omega,pow_succ',mul_assoc]

private theorem escape {x : ℕ → ℤ} {n k : ℕ} {B : ℤ}
    (bound : ∀ i < n, -B ≤ x i ∧ x i ≤ B) (le : k ≤ n) :
    (B < value x k → B < value x n) ∧ (value x k < -B → value x n < -B) := by
  induction n, le using Nat.le_induction with
  | base => exact ⟨id,id⟩
  | succ i _ ih =>
    obtain ⟨pos,neg⟩ := ih (fun j hj => bound j (by omega))
    have := bound i (by omega)
    rw [next]
    constructor
    · intro h; specialize pos h; omega
    · intro h; specialize neg h; omega

/-- At the first defective step `k`, the corrected value is exact.
If small, the entire corrected prefix is small. Otherwise its sign
already gives the final answer, regardless of where exit occurred. -/
theorem correct (x : ℕ → ℤ) (guess : ℕ → ℚ) {n k : ℕ} {B : ℤ}
    (hb : 0 ≤ B) (bound : ∀ i < n, -B ≤ x i ∧ x i ≤ B) (lt : k < n)
    (start : guess 0 = 0)
    (ok : ∀ i < k, guess (i+1) = 2 * guess i + x i) :
    (∀ i ≤ k, guess i = (value x i : ℚ)) ∧
    2 * guess k + x k = (value x (k+1) : ℚ) ∧
    ((∀ i ≤ k+1, -B ≤ value x i ∧ value x i ≤ B) ∨
      (B < value x (k+1) ∧ 0 < value x n) ∨
      (value x (k+1) < -B ∧ value x n < 0)) := by
  have agree (i) (hi : i ≤ k) : guess i = (value x i : ℚ) := by
    induction i with
    | zero => simp [start,value]
    | succ i ih => rw [ok i hi,ih (by omega),next]; simp
  refine ⟨agree,by rw [agree k le_rfl,next]; simp,?_⟩
  have out := escape bound (show k+1 ≤ n from lt)
  by_cases h : B < value x (k+1)
  · exact .inr (.inl ⟨h,hb.trans_lt (out.1 h)⟩)
  by_cases g : value x (k+1) < -B
  · exact .inr (.inr ⟨g,by have := out.2 g; omega⟩)
  left
  intro i hi
  have step := escape (x := x) (B := B) (fun j hj => bound j (by omega)) hi
  constructor
  · exact le_of_not_gt (fun t => g (step.2 t))
  · exact le_of_not_gt (fun t => h (step.1 t))

/-- Contract the batch index *and* both raw columns before testing
one weighted sum. Here raw columns are indexed from the low end. -/
theorem batch {I : Type*} [Fintype I] {w : ℕ} (a : I → Fin w → ℤ) :
    (∑ j ∈ range (2*w), (2:ℤ)^j *
      ∑ i, ∑ u : Fin w, ∑ v : Fin w,
        if u.val + v.val = j then a i u * a i v else 0) =
      ∑ i, (∑ u : Fin w, (2:ℤ)^u.val * a i u)^2 := by
  simp only [sq,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm (s := range (2*w))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := range (2*w))]
  apply sum_congr rfl
  intro u _
  rw [sum_comm (s := range (2*w))]
  apply sum_congr rfl
  intro v _
  rw [sum_eq_single_of_mem (u.val+v.val) (mem_range.mpr (by omega))]
  · rw [ite_eq_left rfl,pow_add]; ring
  · intro j _ ne
    rw [ite_eq_right ne.symm,mul_zero]

/-- Coercivity tested on the error, and a bound on its basis
coordinates, turn one squared residual budget into a norm bound. -/
theorem residual {K I : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype I] (c r : I → K) {E A ε : K}
    (he : 0 ≤ E) (hp : 0 ≤ ε)
    (stable : E^2 ≤ ∑ i, c i * r i)
    (basis : (∑ i, c i ^ 2) ≤ A * E^2)
    (check : A * (∑ i, r i ^ 2) ≤ ε^2) : E ≤ ε := by
  have h := sum_mul_sq_le_sq_mul_sq univ c r
  have hh : E^2 * E^2 ≤ E^2 * ε^2 := calc
    _ ≤ (∑ i, c i * r i)^2 := by
      rw [sq (∑ i, c i * r i)]
      exact mul_self_le_mul_self (sq_nonneg _) stable
    _ ≤ _ := h
    _ ≤ A * E^2 * ∑ i, r i ^ 2 :=
      mul_le_mul_of_nonneg_right basis (sum_nonneg fun _ _ => sq_nonneg _)
    _ = E^2 * (A * ∑ i, r i ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left check (sq_nonneg _)
  rcases he.eq_or_lt with h0|pos
  · exact h0.symm.trans_le hp
  have := le_of_mul_le_mul_left hh (pow_pos pos 2)
  nlinarith

end ThreeBody.ColumnSign
