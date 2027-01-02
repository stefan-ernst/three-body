module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! TB-254. The cleared odd-clock difference minor at parameter
zero, and transfer of nonvanishing to separated physical nodes. -/
@[expose] public noncomputable section
namespace ThreeBody.ClockMinor
open Finset Polynomial

/-- With `n+1` columns and `c` the starting odd half-index,
these are the column polynomials after clearing the beta ratios. -/
def col (n : ℕ) (c : ℝ) (l : Fin (n+1)) : ℝ[X] :=
  ∏ a ∈ range n, (X + C ((a:ℝ)+1 + if a < l.val then 0 else c))

theorem independent {n : ℕ} {c : ℝ} (pos : 0 < c)
    (x : Fin (n+1) → ℝ) (inj : Function.Injective x)
    (u : Fin (n+1) → ℝ)
    (zero : ∀ i, ∑ l, u l * eval (x i) (col n c l) = 0) :
    ∀ l, u l = 0 := by
  let p := ∑ l, C (u l) * col n c l
  have deg : p.natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro l _
    apply (natDegree_C_mul_le _ _).trans
    unfold col
    apply (natDegree_prod_le _ _).trans
    simp only [natDegree_X_add_C]
    simp
  have vanish : p = 0 := by
    apply eq_zero_of_degree_lt_of_eval_index_eq_zero univ inj.injOn
    · apply degree_le_natDegree.trans_lt
      apply WithBot.coe_lt_coe.mpr
      simpa using Nat.lt_succ_of_le deg
    · intro i _
      simpa [p,eval_finsetSum] using zero i
  intro t
  have wf : WellFounded ((· < ·) : Fin (n+1) → Fin (n+1) → Prop) := wellFounded_lt
  induction t using wf.induction with
  | h t ih =>
    let z : ℝ := -((t.val:ℝ)+1)
    have sum : ∑ l, u l * eval z (col n c l) = 0 := by
      simpa [p,eval_finsetSum] using congrArg (eval z) vanish
    rw [sum_eq_single t] at sum
    · refine (mul_eq_zero.mp sum).resolve_right ?_
      rw [col,eval_prod]
      apply prod_ne_zero_iff.mpr
      intro a _
      rw [eval_add,eval_X,eval_C]
      dsimp [z]
      split
      next h =>
        have : (a:ℝ) < t.val := by exact_mod_cast h
        linarith
      next h =>
        have : (t.val:ℝ) ≤ a := by exact_mod_cast le_of_not_gt h
        linarith
    · intro l _ ne
      rcases lt_or_gt_of_ne ne with lt|gt
      · rw [ih l lt,zero_mul]
      rw [col,eval_prod]
      apply mul_eq_zero_of_right
      apply prod_eq_zero (mem_range.mpr (show t.val < n by omega))
      simp [z,show t.val < l.val from gt]
    · simp

/-- A polynomial cannot be small on all nodes if its value at
zero exceeds the extrapolated error budget. -/
theorem escape {n : ℕ} (p : ℝ[X]) (x : Fin n → ℝ) (inj : Function.Injective x)
    (deg : p.degree < n) (ε : ℝ)
    (gap : (∑ i, ε * |eval 0 (Lagrange.basis univ x i)|) < |eval 0 p|) :
    ∃ i, ε < |eval (x i) p| := by
  by_contra! small
  have eq : p = Lagrange.interpolate univ x (fun i => eval (x i) p) :=
    Lagrange.eq_interpolate inj.injOn (by simpa using deg)
  apply gap.not_ge
  conv_lhs => rw [eq,Lagrange.interpolate_apply,eval_finsetSum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [eval_mul,eval_C,abs_mul]
  exact mul_le_mul_of_nonneg_right (small i) (abs_nonneg _)

end ThreeBody.ClockMinor
