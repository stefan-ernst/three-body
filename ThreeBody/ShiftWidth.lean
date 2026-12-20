module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-169. A near-linear passage forces high width for a single
observable at sums of starts and lags. No conditioning assumption on
the factors, and no requirement to agree at duplicate dates. -/
@[expose] public noncomputable section
namespace ThreeBody.ShiftWidth

variable {N r : ℕ}

private theorem corner (i j : Fin N) :
    |(i.val:ℝ) - j.val + 1| - 2 * |(i.val:ℝ) - j.val| +
      |(i.val:ℝ) - j.val - 1| = if i = j then 2 else 0 := by
  rcases lt_trichotomy i j with h|h|h
  · have le : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt h
    rw [ite_eq_right h.ne, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    ring
  · subst j; norm_num
  · have le : (j.val:ℝ) + 1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt h
    rw [ite_eq_right h.ne', abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    ring

private theorem wide (U : Matrix (Fin N) (Fin r) ℝ) (V : Matrix (Fin r) (Fin N) ℝ)
    {A ε : ℝ} (he : 0 ≤ ε) (gap : (N:ℝ)*ε + ε < 2*A)
    (close : ∀ i j, |(U*V) i j - (if i = j then 2*A else 0)| ≤ ε) : N ≤ r := by
  have det : (U*V).det ≠ 0 := by
    apply det_ne_zero_of_sum_row_lt_diag
    intro i
    have lo := (abs_le.mp (close i i)).1
    rw [ite_eq_left rfl] at lo
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase i, ε := by
        apply Finset.sum_le_sum
        intro j hj
        simpa [Real.norm_eq_abs,Ne.symm (Finset.mem_erase.mp hj).1] using close i j
      _ ≤ (N:ℝ)*ε := by
        rw [Finset.sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ he
        exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i)).trans (Fintype.card_fin N).le
      _ < (U*V) i i := by linarith
      _ ≤ _ := by rw [Real.norm_eq_abs]; exact le_abs_self _
  have eq := Matrix.rank_of_isUnit (U*V) ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr det))
  rw [Fintype.card_fin] at eq
  exact eq.ge.trans ((Matrix.rank_mul_le_left U V).trans U.rank_le_width)

/-- The two errors are the physical deviation from the V and the fitting error. -/
theorem passage (D : ℝ → ℝ) (s d : Fin N → ℝ) (step A δ ε : ℝ)
    (U : Fin N → Fin r → ℝ) (V : ℝ → Fin r → ℝ)
    (hd : 0 ≤ δ) (he : 0 ≤ ε) (gap : ((N:ℝ)+1)*(4*(δ+ε)) < 2*A)
    (near : ∀ i j, ∀ k ∈ ({-1,0,1} : Finset ℝ),
      |D (s i + (d j + k*step)) - A * abs ((i.val:ℝ) - j.val + k)| ≤ δ)
    (fit : ∀ i j, ∀ k ∈ ({-1,0,1} : Finset ℝ),
      |(∑ l, U i l * V (d j + k*step) l) - D (s i + (d j + k*step))| ≤ ε) :
    N ≤ r := by
  let C : Matrix (Fin r) (Fin N) ℝ := Matrix.of fun l j =>
    V (d j + 1*step) l - 2 * V (d j + 0*step) l + V (d j + -1*step) l
  apply wide (Matrix.of U) C (show 0 ≤ 4*(δ+ε) by linarith) (by linarith)
  intro i j
  have err (k : ℝ) (hk : k ∈ ({-1,0,1} : Finset ℝ)) :=
    abs_le.mp ((abs_sub_le _ _ _).trans (add_le_add (fit i j k hk) (near i j k hk)))
  have p := err 1 (by simp)
  have z := err 0 (by simp)
  have m := err (-1) (by simp)
  have eq : (if i = j then 2*A else 0) =
      A * (|(i.val:ℝ) - j.val + 1| - 2*|(i.val:ℝ) - j.val| + |(i.val:ℝ) - j.val - 1|) := by
    rw [corner]; split <;> ring
  rw [eq,Matrix.mul_apply]
  simp only [C,Matrix.of_apply,mul_add,mul_sub,mul_left_comm _ (2:ℝ),
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp only [add_zero] at z
  rw [← sub_eq_add_neg ((i.val:ℝ) - j.val) 1] at m
  apply abs_le.mpr
  constructor <;> linarith

end ThreeBody.ShiftWidth
