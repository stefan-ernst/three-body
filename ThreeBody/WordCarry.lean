module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

/-! TB-251. Integral normalization of convolution columns and the
cost in rational cut rank of keeping the resulting carries. -/
@[expose] public noncomputable section
namespace ThreeBody.WordCarry
open Finset Module Submodule

/-- The predicted bit is Boolean, but the carry is a single rational
output. Integrality, not a magnitude bound, forces both values. -/
theorem force (s : ℤ) (z c : ℚ) (bit : z * (z - 1) = 0)
    (integer : ∃ a : ℤ, c = a) (balance : z + 2*c = s) :
    z = ((s % 2 : ℤ) : ℚ) ∧ c = ((s / 2 : ℤ) : ℚ) := by
  obtain ⟨a,rfl⟩ := integer
  rcases mul_eq_zero.mp bit with h|h
  · subst z
    have eq : 2*a = s := by exact_mod_cast (zero_add _).symm.trans balance
    rw [show s % 2 = 0 by omega,show s / 2 = a by omega]
    simp
  · rw [sub_eq_zero.mp h] at balance ⊢
    have eq : 1+2*a = s := by exact_mod_cast balance
    rw [show s % 2 = 1 by omega,show s / 2 = a by omega]
    simp

/-- A prefix can be checked for integral values on a generating
set of the *integer* module of reachable suffix vectors. -/
theorem integral {V : Type*} [AddCommGroup V] [Module ℚ V]
    (read : V →ₗ[ℚ] ℚ) (words basis : Set V)
    (same : span ℤ words = span ℤ basis) :
    (∀ v ∈ words, ∃ z : ℤ, read v = z) ↔ (∀ v ∈ basis, ∃ z : ℤ, read v = z) := by
  let W : Submodule ℤ V := {
    carrier := {v | ∃ z : ℤ, read v = z}
    zero_mem' := ⟨0,by simp⟩
    add_mem' := by
      rintro x y ⟨a,ha⟩ ⟨b,hb⟩
      exact ⟨a+b,by simp [ha,hb]⟩
    smul_mem' := by
      rintro a x ⟨b,hb⟩
      exact ⟨a*b,by simp [hb]⟩ }
  change words ⊆ W ↔ basis ⊆ W
  rw [← span_le (p := W),← span_le (p := W),same]

/-- Incoming carry at zero is zero; `c (j+1)` is outgoing. The
identity includes the final overflow, even for signed columns. -/
theorem telescope (x z c : ℕ → ℚ) (m : ℕ) (start : c 0 = 0)
    (step : ∀ j < m, z j + 2*c (j+1) = x j + c j) :
    (∑ j ∈ range m, (2:ℚ)^j * (x j - z j)) = 2^m * c m := by
  induction m with
  | zero => simp [start]
  | succ m ih =>
    rw [sum_range_succ,ih (fun j hj => step j (by omega)),pow_succ]
    linear_combination -(2:ℚ)^m * step m (by omega)

/-- Exact convolution followed by column normalization. An extra
terminal power accounts for any unconsumed carry. -/
theorem product {w : ℕ} (a b : Fin w → ℚ) (z c : ℕ → ℚ) (start : c 0 = 0)
    (step : ∀ j < 2*w, z j + 2*c (j+1) =
      (∑ u, ∑ v, if (u : Fin w).val + (v : Fin w).val = j then a u * b v else 0) + c j) :
    (∑ u, (2:ℚ)^u.val * a u) * (∑ v, (2:ℚ)^v.val * b v) =
      (∑ j ∈ range (2*w), (2:ℚ)^j * z j) + 2^(2*w)*c (2*w) := by
  let x (j : ℕ) := ∑ u : Fin w, ∑ v : Fin w,
    if u.val + v.val = j then a u * b v else 0
  have h := telescope x z c (2*w) start step
  simp only [mul_sub,sum_sub_distrib] at h
  rw [← h,add_sub_cancel,Finset.sum_mul_sum]
  simp only [x,mul_sum]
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

variable {I J : Type*} {H B : ℕ}

private def low (w : Fin B → Fin B → ℚ) :
    (J × Fin B → ℚ) →ₗ[ℚ] (J × Fin B → ℚ) where
  toFun f j := ∑ b, w j.2 b * f (j.1,b)
  map_add' x y := by ext; simp [mul_add,sum_add_distrib]
  map_smul' a x := by ext; simp [mul_sum,mul_left_comm]

/-- At any digit cut the prefix kernel splits into earlier whole
blocks and one partial block. `I,J` allow arbitrary other interleaved
indices on the two sides. Weights may be huge: this is a rank proof,
not a prescription for computing the carries. -/
theorem scan [Fintype J] (A C : I × Fin H → J × Fin B → ℚ)
    (high : Fin H → Fin H → ℚ) (weight : Fin B → Fin B → ℚ)
    (eq : ∀ i h j l, C (i,h) (j,l) =
      (∑ a ∈ univ.filter (· < h), high h a * ∑ b, weight l b * A (i,a) (j,b)) +
      ∑ b ∈ univ.filter (· ≤ l), weight l b * A (i,h) (j,b)) :
    finrank ℚ (span ℚ (Set.range C)) ≤ 2 * finrank ℚ (span ℚ (Set.range A)) := by
  let W := span ℚ (Set.range A)
  let L := low (J := J) weight
  let M := low (J := J) (fun l b => if b ≤ l then weight l b else 0)
  have sub : span ℚ (Set.range C) ≤ W.map L ⊔ W.map M := by
    apply span_le.mpr
    rintro _ ⟨⟨i,h⟩,rfl⟩
    have inside (a) : A (i,a) ∈ W := subset_span (Set.mem_range_self _)
    let t := ∑ a ∈ univ.filter (· < h), high h a • L (A (i,a))
    have ht : t ∈ W.map L := (W.map L).sum_mem fun a _ =>
      (W.map L).smul_mem _ ⟨_,inside a,rfl⟩
    have hm : M (A (i,h)) ∈ W.map M := ⟨_,inside h,rfl⟩
    have split : C (i,h) = t + M (A (i,h)) := by
      funext ⟨j,l⟩
      simp [eq,t,L,M,low,Finset.sum_apply,ite_mul,Finset.sum_filter,ite_apply]
    rw [split]
    exact Submodule.add_mem_sup ht hm
  rw [two_mul]
  exact (finrank_mono sub).trans
    ((finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add (finrank_map_le L W) (finrank_map_le M W)))

end ThreeBody.WordCarry
