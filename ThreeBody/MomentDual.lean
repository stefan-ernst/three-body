module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-! TB-253. Test a scalar contraction by transferring binomial
recurrences to the data. The primal table occurs in the proof;
the checked inequalities only use the dual, its defect and a bound. -/
@[expose] public section
namespace ThreeBody.MomentDual
open Finset Matrix

variable {K : Type*} [Field K]

/-- No division by a binomial value, even beyond the end of a row. -/
theorem horizontal (H j : ℕ) :
    ((j:K)+1) * H.choose (j+1) = ((H:K)-j) * H.choose j := by
  by_cases le : j ≤ H
  · have eq := congrArg (Nat.cast (R := K)) (Nat.choose_succ_right_eq H j)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub le] at eq
    rw [mul_comm,eq,mul_comm]
  · rw [Nat.choose_eq_zero_of_lt (show H < j+1 by omega),
        Nat.choose_eq_zero_of_lt (show H < j by omega)]
    simp

/-- A single backward row certifies an arbitrary weighted sum. `y`
multiplies the root equation; `u (j+1)` multiplies row `j+1`. -/
theorem contract (H m : ℕ) (a u : ℕ → K) (y : K) (stop : u m = 0)
    (eq : ∀ j < m, a j = (if j = 0 then y else 0) +
      j * u j - ((H:K)-j) * u (j+1)) (pos : 0 < m) :
    ∑ j ∈ range m, a j * H.choose j = y := by
  let f (j : ℕ) := (j:K) * u j * H.choose j
  have term (j : ℕ) (hj : j ∈ range m) :
      a j * H.choose j = (if j = 0 then y else 0) + (f j - f (j+1)) := by
    rw [eq j (mem_range.mp hj)]
    have h : f (j+1) = ((H:K)-j) * u (j+1) * H.choose j := by
      dsimp [f]
      rw [Nat.cast_add,Nat.cast_one,mul_right_comm,horizontal,mul_right_comm]
    rw [h]
    by_cases z : j = 0
    · subst j; simp [f,sub_eq_add_neg]
    · simp only [z,↓reduceIte,f]; ring
  rw [sum_congr rfl term,sum_add_distrib,sum_range_sub']
  simp [f,stop,pos]

/-- Transfer one vertical Pascal step, including the truncated
right edge. Extending `a` by zero there drops the boundary term. -/
theorem vertical (H m : ℕ) (a : ℕ → K) :
    (∑ j ∈ range (m+1), a j * (H+1).choose j) =
    (∑ j ∈ range m, (a j + a (j+1)) * H.choose j) + a m * H.choose m := by
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ,Nat.cast_add,mul_add,add_mul,sum_add_distrib]
  have boundary := sum_range_succ' (fun j => a j * (H.choose j : K)) m
  rw [sum_range_succ] at boundary
  simp only [Nat.choose_zero_right,Nat.cast_one,mul_one] at boundary ⊢
  linear_combination -boundary

/-- The dual estimate also works for redundant recurrence rows.
`R` is a certified upper bound for the primal squared norm. -/
theorem budget {I J : Type*} [Fintype I] [Fintype J]
    [LinearOrder K] [IsStrictOrderedRing K]
    (A : Matrix I J K) (w b : J → K) (e y : I → K) (R T : K)
    (primal : A *ᵥ w = e) (bound : ∑ j, w j ^ 2 ≤ R)
    (room : y ⬝ᵥ e ≤ T)
    (test : (∑ j, (b j - (y ᵥ* A) j)^2) * R ≤ (T - y ⬝ᵥ e)^2) :
    b ⬝ᵥ w ≤ T := by
  have h : ((b - y ᵥ* A) ⬝ᵥ w)^2 ≤ (T - y ⬝ᵥ e)^2 :=
    (sum_mul_sq_le_sq_mul_sq univ (b - y ᵥ* A) w).trans
      ((mul_le_mul_of_nonneg_left bound (sum_nonneg fun _ _ => sq_nonneg _)).trans test)
  rw [sub_dotProduct,← dotProduct_mulVec,primal] at h
  by_contra! bad
  have hlt : T - y ⬝ᵥ e < b ⬝ᵥ w - y ⬝ᵥ e := sub_lt_sub_right bad _
  exact (not_lt_of_ge h) (by rw [sq,sq]; exact mul_self_lt_mul_self (sub_nonneg.mpr room) hlt)

end ThreeBody.MomentDual
