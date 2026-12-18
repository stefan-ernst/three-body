module

public import ThreeBody.ReturnDiagonal
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Positivity

/-! TB-98. The local primitive of a closed real analytic row is
real analytic. Integrate the actual series along each radial segment;
the same radius works in every direction. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open Filter Topology Metric Set MeasureTheory
open scoped NNReal ENNReal Interval

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {A : E → E →L[ℝ] F} {x : E}

private theorem radial {p : FormalMultilinearSeries ℝ E (E →L[ℝ] F)} {R : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall A p x R) {v : E} (hv : v ∈ eball 0 R) :
    HasSum (fun n : ℕ => ((n:ℝ)+1)⁻¹ • p n (fun _ => v) v)
      (∫ t in (0:ℝ)..1, A (x+t • v) v) := by
  let w (n : ℕ) := p n (fun _ => v) v
  have summ : Summable fun n => ‖w n‖ :=
    ((p.summable_norm_apply (eball_subset_eball hp.r_le hv)).mul_right ‖v‖).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => (p n (fun _ => v)).le_opNorm v)
  have val (n : ℕ) : (∫ t in (0:ℝ)..1, t^n • w n) = ((n:ℝ)+1)⁻¹ • w n := by
    rw [intervalIntegral.integral_smul_const,integral_pow]
    simp [one_div]
  change HasSum (fun n : ℕ => ((n:ℝ)+1)⁻¹ • w n) _
  simp_rw [← val]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun n t => t^n • w n) (fun n _ => ‖w n‖)
    (fun n => (show Continuous (fun t : ℝ => t^n • w n) by fun_prop).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun t ht => ?_) (Eventually.of_forall fun _ _ => summ)
    intervalIntegrable_const (Eventually.of_forall fun t ht => ?_)
  · rw [uIoc_of_le zero_le_one] at ht
    rw [norm_smul,norm_pow,Real.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2)
  rw [uIoc_of_le zero_le_one] at ht
  have small : t • v ∈ eball 0 R := by
    simpa only [smul_zero,zero_add] using (convex_eball (0:E) R) (mem_eball_self hp.r_pos) hv
      (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
  have h := (ContinuousLinearMap.apply ℝ F v).hasSum (hp.hasSum small)
  have scale (n : ℕ) : p n (fun _ => t • v) = t^n • p n (fun _ => v) := by
    simpa using (p n).map_smul_univ (fun _ => t) (fun _ => v)
  simpa only [ContinuousLinearMap.apply_apply,scale,smul_apply] using! h

theorem analytic_primitive (ha : AnalyticAt ℝ A x)
    (closed : ∀ᶠ z in 𝓝 x, ∀ u v, fderiv ℝ A z u v = fderiv ℝ A z v u) :
    ∃ Q : E → F, AnalyticAt ℝ Q x ∧ Q x = 0 ∧ ∀ᶠ z in 𝓝 x, HasFDerivAt Q (A z) z := by
  obtain ⟨p,R,hp⟩ := ha
  obtain ⟨s,hs,lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    (hp.analyticAt.eventually_analyticAt.and closed)
  obtain ⟨g,d⟩ := (convex_ball x r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    (ω := A) isOpen_ball (fun z hz => (sub hz).1.differentiableAt.differentiableWithinAt)
    (fun _ hz => (sub hz).2)
  let Q (z) := g z - g x
  have der (z) (hz : z ∈ ball x r) : HasFDerivAt Q (A z) z := (d z hz).sub_const _
  refine ⟨Q,?_,sub_self _,(eventually_mem_set.mpr (ball_mem_nhds _ hr)).mono der⟩
  let q : FormalMultilinearSeries ℝ E (E →L[ℝ] F) := fun n => ((n:ℝ)+1)⁻¹ • p n
  have rad : (s:ℝ≥0∞) ≤ q.radius := by
    apply q.le_radius_of_summable
    refine (p.summable_norm_mul_pow (lt.trans_le hp.r_le)).of_nonneg_of_le
      (fun _ => by positivity) fun n => mul_le_mul_of_nonneg_right ?_ (by positivity)
    unfold q
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by simp))
  have pos : (0:ℝ) < s := by exact_mod_cast hs
  let b : ℝ≥0 := min s ⟨r,hr.le⟩
  have bp : 0 < b := lt_min (by exact_mod_cast pos) (by exact_mod_cast hr)
  have bs : (b:ℝ≥0∞) ≤ s := by exact_mod_cast min_le_left s (⟨r,hr.le⟩:ℝ≥0)
  refine ⟨q.unshift 0,b,?_,by exact_mod_cast bp,?_⟩
  · rw [FormalMultilinearSeries.radius_unshift]
    exact bs.trans rad
  intro v hv
  have small : v ∈ eball 0 R :=
    eball_subset_eball (bs.trans lt.le) hv
  have bound : ‖v‖ < r := by
    rw [mem_eball_zero_iff] at hv
    have h : ‖v‖₊ < b := by exact_mod_cast hv
    exact_mod_cast h.trans_le (min_le_right s (⟨r,hr.le⟩:ℝ≥0))
  have mem (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : x+t • v ∈ ball x r := by
    rw [uIcc_of_le zero_le_one] at ht
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt bound
  have line (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t : ℝ => g (x+t • v)) (A (x+t • v) v) t := by
    have l : HasDerivAt (fun t : ℝ => x+t • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    exact (d _ (mem _ ht)).comp_hasDerivAt t l
  have cont : ContinuousOn (fun t : ℝ => A (x+t • v) v) (uIcc 0 1) :=
    fun t ht => (((sub (mem t ht)).1.continuousAt.comp
      (f := fun t : ℝ => x+t • v) (by fun_prop)).clm_apply continuousAt_const).continuousWithinAt
  have sum := radial hp small
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt line cont.intervalIntegrable,
    one_smul,zero_smul,add_zero] at sum
  rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one]
  have init : q.unshift 0 0 (fun _ => v) = 0 := by simp [FormalMultilinearSeries.unshift]
  rw [init,sub_zero]
  exact sum

end ThreeBody.ReturnRows
