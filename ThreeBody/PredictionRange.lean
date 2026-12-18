module

public import ThreeBody.PredictionFamily
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-73. The exponents do not depend on the chart polynomial, the
tracking constants, the step size, or the point in the physical family. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockLearn BlockCheck Polynomial

theorem quadratic_budget {Q : ℕ[X]} (deg : Q.natDegree ≤ 2) {n t : ℕ}
    (ht : 1 ≤ t) (hn : n ≤ t) (big : 25*Q.eval 1 ≤ t) :
    Q.eval (n+4*t^4) ≤ t^9 := by
  have le : n ≤ t^4 := hn.trans (Nat.le_pow (by decide))
  have one : 1 ≤ 5*t^4 := by
    have : 1 ≤ t^4 := ht.trans (Nat.le_pow (by decide))
    omega
  calc
    _ ≤ Q.eval (5*t^4) := Binary.Engine.monotone _ (by omega)
    _ ≤ Q.eval 1 * (5*t^4)^2 := by
      rw [eval_eq_sum_range,eval_eq_sum_range,Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [one_pow,mul_one]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right one
        ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans deg))
    _ = 25*Q.eval 1*t^8 := by ring
    _ ≤ t*t^8 := Nat.mul_le_mul_right _ big
    _ = t^9 := (pow_succ' _ _).symm

theorem date_cover {B d : ℕ} {T : ℚ} (h : |T| ≤ horizon B) :
    |T| ≤ (2:ℚ)^(d+B/5)/2^d := by
  rw [pow_add,mul_comm,mul_div_cancel_right₀ _ (by positivity)]
  exact h

theorem grid_scale {B d t : ℕ} {q : Query} (hd : 5*d ≤ B)
    (ht : (Uniform.inputSize B q + 4)^2 ≤ t) : (d+B/5+1)^2 ≤ t := by
  exact (Nat.pow_le_pow_left (by unfold Uniform.inputSize; omega) 2).trans ht

theorem local_budget {t : ℕ} (ht : 81 ≤ t) : 5*(16*t^4)+1 ≤ t^9 := by
  have large : 1 ≤ t^4 := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ 81*t^4 := by omega
    _ ≤ t*t^4 := Nat.mul_le_mul_right _ ht
    _ = t^5 := (pow_succ' _ _).symm
    _ ≤ t^9 := Nat.pow_le_pow_right (by omega) (by decide)

end ThreeBody.PredictionTarget
