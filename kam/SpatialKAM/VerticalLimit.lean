module

public import SpatialKAM.VerticalEntry
import LeanPool.FixedSunPlanetaryKAM.Planetary.SecularForm.Laplace
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! TB-73 / TB-79. The vertical entry in CP (8.6) in unit Kepler
coordinates. Use the inner action, not its square, as the parameter. -/
@[expose] public noncomputable section
namespace SpatialKAM.RPS.Ray
open KAM.Planetary SecularForm Set Filter Topology

theorem laplace_square {s : ℝ} (hs : 0 < s) (k : ℕ) :
    HasDerivAt (fun r : ℝ => laplaceDef s k (r^2)) 0 0 := by
  have hC := (differentiableOn_laplaceC hs k).analyticOnNhd Metric.isOpen_ball 0
    (Metric.mem_ball_self one_pos)
  let f := fun t : ℝ => (laplaceC s k t).re
  have ha : AnalyticAt ℝ f 0 := by
    have h : AnalyticAt ℝ (laplaceC s k) ((0:ℝ):ℂ) := by simpa using hC.restrictScalars (𝕜 := ℝ)
    exact (Complex.reCLM.analyticAt _).comp (h.comp (Complex.ofRealCLM.analyticAt 0))
  have hp : HasDerivAt (fun r : ℝ => r^2) 0 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).fun_pow 2
  have hf : HasDerivAt (fun r : ℝ => f (r^2)) 0 0 := by
    have h : HasDerivAt f (deriv f 0) ((0:ℝ)^2) := by
      simpa using ha.differentiableAt.hasDerivAt
    simpa [Function.comp_def] using h.comp (h := fun r : ℝ => r^2) 0 hp
  apply hf.congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.eventually (gt_mem_nhds (by norm_num : (0:ℝ)^2 < 1))]
    with r hr
  simp only [f,laplaceC_ofReal hs k (sq_nonneg r) hr,Complex.ofReal_re]

theorem first_limit :
    Tendsto (fun r : ℝ => laplaceDef (3/2) 1 (r^2) / r) (𝓝[>] 0) (𝓝 0) := by
  have h := (laplace_square (s := 3/2) (by norm_num) 1).tendsto_slope_zero_right
  have hz := laplace_def_zero (3/2) 1
  norm_num at hz
  simp [hz] at h
  simpa [div_eq_mul_inv,mul_comm] using h

theorem fifth_limit : Tendsto (fun r : ℝ => fifthMode (r^2) 1) (𝓝 0) (𝓝 1) := by
  have h := (laplace_square (s := 5/2) (by norm_num) 0).continuousAt.tendsto.add
    ((laplace_square (s := 5/2) (by norm_num) 2).continuousAt.tendsto.div_const 2)
  have hz := laplace_def_zero (5/2) 0
  have ht := laplace_def_zero (5/2) 2
  norm_num at hz ht
  simpa [fifthMode,hz,ht] using h

theorem vertical_scaled {r : ℝ} (hr : 0 < r) :
    vertical ![r,1] / r^2 =
      -(laplaceDef (3/2) 1 (r^2) / r) / 2 - 3 * ((r+1)/2)^2 * fifthMode (r^2) 1 := by
  simp [vertical,firstMode,scale,relativeCoeff,action,sq]
  field_simp
  ring

theorem vertical_limit :
    Tendsto (fun r : ℝ => vertical ![r,1] / r^2) (𝓝[>] 0) (𝓝 (-3/4)) := by
  have h : Tendsto (fun r : ℝ => 3 * ((r+1)/2)^2) (𝓝[>] 0) (𝓝 (3*((0+1)/2)^2)) :=
    (show Continuous (fun r : ℝ => 3 * ((r+1)/2)^2) by fun_prop).continuousWithinAt
  have e := (first_limit.neg.div_const 2).sub (h.mul (fifth_limit.mono_left nhdsWithin_le_nhds))
  norm_num at e ⊢
  exact e.congr' (eventually_mem_nhdsWithin.mono fun _ hr => (vertical_scaled hr).symm)

end SpatialKAM.RPS.Ray
