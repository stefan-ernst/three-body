module

public import ThreeBody.ChartDerivative
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-73. A locally summable bound on analytic scalar maps gives
analyticity of their sum, with a normed complex space as source.
The order of the mixed derivative is independent of the series index. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open Metric
open scoped NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def mixed (f : E → ℂ) (x : E) (j : ℕ) : E [×j]→L[ℂ] ℂ :=
  (j.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ j f x

theorem mixed_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {x : E} {M : ℝ} (hm : 0 ≤ M)
    (hol : AnalyticOnNhd ℂ f (closedBall x 1))
    (bd : ∀ y ∈ closedBall x 1, ‖f y‖ ≤ M) (j : ℕ) :
    ‖(j.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ j f x‖ ≤ M * (Real.exp 1 * (Real.exp 1)^j) := by
  have room : (j:ℝ) * (1 / (j+1:ℝ)) ≤ 1 := by
    rw [← div_eq_mul_one_div,div_le_one (by positivity)]
    linarith
  have e := Chart.derivative_bound hm (by positivity) j room hol bd
  rw [one_div,inv_inv] at e
  have s := Real.pow_div_factorial_le_exp (j+1:ℝ) (by positivity) j
  have ej : Real.exp j = Real.exp 1 ^ j := by rw [← Real.exp_nat_mul,mul_one]
  rw [Real.exp_add,ej,mul_comm _ (Real.exp 1)] at s
  rw [norm_smul,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (j.factorial:ℝ)⁻¹)).trans
  convert mul_le_mul_of_nonneg_left s hm using 1
  ring

theorem analytic_series {f : ℕ → E → ℂ} {x : E} {u : ℕ → ℝ}
    (su : Summable u) (pos : ∀ k, 0 ≤ u k)
    (hol : ∀ k, AnalyticOnNhd ℂ (f k) (closedBall x 1))
    (bd : ∀ k, ∀ y ∈ closedBall x 1, ‖f k y‖ ≤ u k) :
    AnalyticAt ℂ (fun y => ∑' k, f k y) x := by
  let a := Real.exp 1
  have ha : 1 ≤ a := Real.one_le_exp_iff.mpr zero_le_one
  have pa : 0 < a := zero_lt_one.trans_le ha
  let r : ℝ≥0 := ⟨1/(2*a),by positivity⟩
  have rp : 0 < r := by change 0 < (1:ℝ)/(2*a); positivity
  have half : 2*(r:ℝ) ≤ 1 := by
    change 2*(1/(2*a)) ≤ 1
    rw [← div_eq_mul_one_div,div_le_one (by positivity)]
    linarith
  let A (j k : ℕ) := mixed (f k) x j
  let p : FormalMultilinearSeries ℂ E ℂ := fun j => ∑' k, A j k
  have bound (j k) : ‖A j k‖ ≤ u k * (a*a^j) :=
    mixed_bound (pos k) (hol k) (bd k) j
  have summ (j) : Summable (A j) := (su.mul_right _).of_norm_bounded (bound j)
  have scale (j : ℕ) : a^j * (r:ℝ)^j = (1/2:ℝ)^j := by
    rw [← mul_pow]
    congr 1
    change a*(1/(2*a)) = 1/2
    field_simp
  have rad : (r : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_bound ((∑' k, u k)*a)
    intro j
    have abs := (su.mul_right _).of_nonneg_of_le (fun _ => norm_nonneg _) (bound j)
    have e : ‖p j‖ ≤ ∑' k, u k * (a*a^j) :=
      (norm_tsum_le_tsum_norm abs).trans (abs.tsum_le_tsum (bound j) (su.mul_right _))
    rw [su.tsum_mul_right] at e
    apply (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (r:ℝ)^j)).trans
    rw [mul_assoc, mul_assoc,scale,← mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg (tsum_nonneg pos) pa.le)
      (pow_le_one₀ (by norm_num) (by norm_num))
  refine ⟨p,r,rad,by exact_mod_cast rp,?_⟩
  intro y hy
  rw [eball_coe,mem_ball_zero_iff] at hy
  let D (j k : ℕ) := A j k (fun _ => y)
  have sumD : Summable (Function.uncurry D) := by
    have geo := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_left a
    apply (geo.mul_of_nonneg su (fun _ => by dsimp; positivity) pos).of_norm_bounded
    rintro ⟨j,k⟩
    have e : ‖D j k‖ ≤ ‖A j k‖ * ‖y‖^j := by
      simpa using (A j k).le_opNorm (fun _ => y)
    apply e.trans
    apply (mul_le_mul (bound j k) (pow_le_pow_left₀ (norm_nonneg _) hy.le j)
      (by positivity) (by have := pos k; positivity)).trans
    rw [mul_assoc,mul_assoc,scale,mul_comm]
  have row (j) : p j (fun _ => y) = ∑' k, D j k := by
    let ev := ContinuousMultilinearMap.applyAddHom (R := ℂ) (M₂ := ℂ)
      (fun _ : Fin j => y)
    exact ((summ j).hasSum.map ev (continuous_eval_const _)).tsum_eq.symm
  have col (k) : (∑' j, D j k) = f k (x+y) := by
    have room : 2*‖y‖ ≤ 1 := (mul_le_mul_of_nonneg_left hy.le (by norm_num)).trans half
    have line := Chart.line_hol (hol k) room
    have h : HasSum (PlanetaryBlocks.coeff (fun z : ℂ => f k (x+z • y)))
        (f k (x + (1:ℂ) • y)) := by
      simpa [PlanetaryBlocks.coeff] using! Complex.hasSum_taylorSeries_on_ball
        line.differentiableOn (show (1:ℂ) ∈ ball 0 2 by simp [mem_ball])
    simpa only [Chart.radial_coeff (hol k x (mem_closedBall_self zero_le_one)),
      one_smul,D,A,mixed] using h.tsum_eq
  simp_rw [row]
  rw [← show (∑' k, ∑' j, D j k) = ∑' k, f k (x+y) from tsum_congr col,
    sumD.tsum_comm]
  exact sumD.prod.hasSum

end ThreeBody.PredictionTarget
