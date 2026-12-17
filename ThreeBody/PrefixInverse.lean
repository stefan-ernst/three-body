module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-56 / R5. Scalar bounds for the moving Hankel contour and
stability of its projected inverse. The contour representation and
the flow estimate giving the majorant are paper hypotheses. -/
@[expose] public section
noncomputable section
namespace ThreeBody.PrefixInverse

open Real Set MeasureTheory

lemma vertical : exp (1/12) ≤ 12/11 := by
  exact (exp_bound_div_one_sub_of_interval (x := 1/12) (by norm_num)
    (by norm_num)).trans (by norm_num)

/-- Displacement majorant on either bank, including the factor `1/x`. -/
theorem ray {x : ℝ} (hx : 1 ≤ x) :
    (exp ((log x / 2 + 2) / 24) - 1) / x ≤ 1/11 := by
  have hp : 0 < x := by linarith
  have h := rpow_one_add_le_one_add_mul_self (s := x-1) (p := 1/48)
    (by linarith) (by norm_num) (by norm_num)
  rw [add_sub_cancel, Real.rpow_def_of_pos hp] at h
  rw [div_le_iff₀ hp, show (log x / 2 + 2) / 24 = 1/12 + log x * (1/48) by ring,
    exp_add]
  linarith only [hx, mul_le_mul vertical h (exp_pos _).le (by norm_num : (0:ℝ) ≤ 12/11)]

/-- Integrate the two bank majorants and include the unit circle. -/
theorem budget :
    √8 * (exp 1 * (exp (1/12) - 1) +
      (∫ x : ℝ in Ioi 1, exp (-x) * (1/11)) / π) < 4/5 := by
  rw [integral_mul_const, integral_exp_neg_Ioi, exp_neg]
  have hi : (exp 1)⁻¹ < 1/2 := by
    rw [inv_eq_one_div]; exact one_div_lt_one_div_of_lt two_pos exp_one_gt_two
  have he : exp 1 * (exp (1/12) - 1) ≤ 2.72 * (1/11) :=
    (mul_le_mul_of_nonneg_left (by linarith [vertical] : exp (1/12)-1 ≤ 1/11)
      (exp_pos _).le).trans (by linarith [exp_one_lt_d9])
  have hp : (exp 1)⁻¹ * (1/11) / π < 1/66 := by
    rw [div_lt_iff₀ pi_pos]; linarith [pi_gt_three]
  have hs : √8 ≤ 2.83 := by
    apply Real.sqrt_le_iff.mpr; norm_num
  exact (mul_le_mul_of_nonneg_left (add_le_add he hp.le) (sqrt_nonneg _)).trans_lt
    (by linarith only [hs])

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def project (x : E) := if ‖x‖ ≤ 1 then x else ‖x‖⁻¹ • x

theorem project_mem (x : E) : ‖project x‖ ≤ 1 := by
  unfold project
  split <;> rename_i h
  · exact h
  · have hp : 0 < ‖x‖ := by linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hp.ne']

theorem project_dist (x : E) {v : E} (hv : ‖v‖ ≤ 1) :
    ‖project x - v‖ ≤ ‖x - v‖ := by
  unfold project
  split <;> rename_i h
  · exact le_rfl
  have hp : 0 < ‖x‖ := by linarith
  have hi := (real_inner_le_norm x v).trans (mul_le_mul_of_nonneg_left hv hp.le)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity), inv_mul_cancel₀ hp.ne', real_inner_smul_left]
  field_simp
  nlinarith [mul_nonneg (by linarith : 0 ≤ ‖x‖-1) (sub_nonneg.mpr hi),
    mul_nonneg hp.le (sq_nonneg (‖x‖-1))]

/-- The data may lie outside the image. `η` includes evaluation,
projection and inward rounding; `ε` includes the finite-cutoff error. -/
theorem recover (D : E → E)
    (lip : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖D x - D y‖ ≤ 4/5 * ‖x-y‖)
    {v b : E} {ε η : ℝ} (hv : ‖v‖ ≤ 1) (hb : ‖b - (v + D v)‖ ≤ ε)
    (hη : 0 ≤ η) (z : ℕ → E) (hz : z 0 = 0) (ball : ∀ n, ‖z n‖ ≤ 1)
    (step : ∀ n, ‖z (n+1) - project (b - D (z n))‖ ≤ η) (n : ℕ) :
    ‖z n - v‖ ≤ (4/5:ℝ)^n + 5*(ε+η) := by
  induction n with
  | zero =>
    rw [hz, zero_sub, norm_neg, pow_zero]
    linarith [(norm_nonneg _).trans hb]
  | succ n ih =>
    have hd := norm_sub_le (b - (v + D v)) (D (z n) - D v)
    rw [show b - (v + D v) - (D (z n) - D v) = b - D (z n) - v by abel] at hd
    refine (norm_sub_le_norm_sub_add_norm_sub _ (project (b - D (z n))) _).trans ?_
    rw [pow_succ]
    linarith only [ih, step n, project_dist (b - D (z n)) hv, hd, hb,
      lip (z n) v (ball n) hv]

end ThreeBody.PrefixInverse
