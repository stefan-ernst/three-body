module

public import ThreeBody.ReturnSampling
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith

/-! TB-98. Transfer real volume bounds along a complex itinerary.
The logarithms are of individual steps, with signs removed in the
real frames. No logarithm of a long matrix or choice of its eigenvectors. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnVolume
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {N : ℕ} {M B r C : ℝ}

/-- `Q` is the paired quotient, `E` the carrier tangent, in local
frames at the two ends. The pairing need only separate `Q`. -/
theorem paired {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A R : Q →L[ℂ] Q) (T : E →L[ℂ] E)
    (p q : Q → E →L[ℂ] ℂ) (hc : 0 ≤ C)
    (left : ∀ u, ‖u‖ ≤ C * ‖p u‖) (right : ∀ u, ‖q u‖ ≤ C * ‖u‖)
    (pres : ∀ u v, q (A u) (T v) = p u v) (inv : ∀ u, A (R u) = u) :
    ‖R‖ ≤ C * (C * ‖T‖) := by
  apply R.opNorm_le_bound (by positivity)
  intro u
  apply (left _).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  apply (p (R u)).opNorm_le_bound (by positivity)
  intro v
  rw [← pres, inv]
  apply ((q u).le_opNorm _).trans
  apply (mul_le_mul (right u) (T.le_opNorm v) (norm_nonneg _) (by positivity)).trans_eq
  ring

/-- Real part of the sum gives the log absolute determinant even
when adjacent frames are oppositely oriented. -/
theorem product (P D : ℕ → Matrix ι ι ℂ) (a : ℕ → ℂ)
    (start : P 0 = 1) (step : ∀ j < N, P (j+1) = D j * P j)
    (vol : ∀ j < N, ‖(D j).det‖ = Real.exp (a j).re) :
    ‖(P N).det‖ = Real.exp (∑ j ∈ Finset.range N, a j).re := by
  induction N with
  | zero => simp [start]
  | succ n ih =>
    rw [step n (by omega), det_mul, norm_mul, vol n (by omega),
      ih (fun j hj => step j (by omega)) (fun j hj => vol j (by omega)),
      Finset.sum_range_succ, Complex.add_re, Real.exp_add, mul_comm]

/-- `R` is the inverse product as read from the forward tangent.
Only its cofactors and the volume of `P` enter this estimate. -/
theorem entry {P R : Matrix ι ι ℂ} (inv : P * R = 1)
    (i j : ι) (minor : ‖R.adjugate i j‖ ≤ C) :
    ‖P i j‖ ≤ ‖P.det‖ * C := by
  have eq : P.det • R.adjugate = P := by
    calc
      _ = P.det • (P * R * R.adjugate) := by rw [inv, one_mul]
      _ = P := by
        rw [Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one,
          smul_smul, ← det_mul, inv, det_one, one_smul]
  conv_lhs => rw [← eq]
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left minor (norm_nonneg _)

/-- Strip estimate for the actual product, from real two-sided
determinant bounds, local log data and a complex cofactor bound. -/
theorem transfer (P D : ℕ → ℂ → Matrix ι ι ℂ) (a : ℕ → ℂ → ℂ)
    (hm : 0 < M) (hb : 0 ≤ B) (hr : r ≤ 1) (scale : B*r ≤ 1)
    (start : ∀ w, P 0 w = 1)
    (step : ∀ j < N, ∀ w, P (j+1) w = D j w * P j w)
    (vol : ∀ j < N, ∀ w : ℂ, |w.re| ≤ 1 → ‖(D j w).det‖ = Real.exp (a j w).re)
    (hol : ∀ j < N, ∀ w : ℂ, |w.re| ≤ 1 → DifferentiableAt ℂ (a j) w)
    (axis : ∀ j < N, ∀ w : ℂ, w.re = 0 → (a j w).im = 0)
    (realVol : ∀ w : ℂ, w.re = 0 →
      Real.exp (-M) ≤ ‖(P N w).det‖ ∧ ‖(P N w).det‖ ≤ Real.exp M)
    (outer : ∀ w : ℂ, |w.re| ≤ 1 → ∑ j ∈ Finset.range N, ‖a j w‖ ≤ M * Real.exp B)
    {z : ℂ} (hz : ‖z‖ ≤ r) {R : Matrix ι ι ℂ} (inv : P N z * R = 1)
    (i j : ι) (minor : ‖R.adjugate i j‖ ≤ C) :
    ‖P N z i j‖ ≤ Real.exp (M * Real.exp 1) * C := by
  let f (w : ℂ) := ∑ k ∈ Finset.range N, a k w
  have eq (w : ℂ) (hw : |w.re| ≤ 1) : ‖(P N w).det‖ = Real.exp (f w).re :=
    product (P · w) (D · w) (a · w) (start w) (fun k hk => step k hk w)
      (fun k hk => vol k hk w hw)
  have edge (w : ℂ) (hw : w.re = 0) : ‖f w‖ ≤ M := by
    have data := realVol w hw
    rw [eq w (by simp [hw]), Real.exp_le_exp, Real.exp_le_exp] at data
    have h : (f w).im = 0 := by
      simp only [f, Complex.im_sum]
      exact Finset.sum_eq_zero (fun k hk => axis k (Finset.mem_range.mp hk) w hw)
    have re : ((f w).re : ℂ) = f w := by apply Complex.ext <;> simp [h]
    rw [← re, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr data
  have d (w : ℂ) (hw : |w.re| ≤ 1) : DifferentiableAt ℂ f w :=
    DifferentiableAt.fun_sum (fun k hk => hol k (Finset.mem_range.mp hk) w hw)
  have small := ReturnSampling.disk hm hb hr scale d edge
    (fun w hw => (norm_sum_le _ _).trans (outer w hw)) hz
  apply (entry inv i j minor).trans
  apply mul_le_mul_of_nonneg_right _ ((norm_nonneg _).trans minor)
  rw [eq z ((Complex.abs_re_le_norm z).trans (hz.trans hr)), Real.exp_le_exp]
  exact (Complex.re_le_norm _).trans small

end ThreeBody.ReturnVolume
