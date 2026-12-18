module

public import ThreeBody.ReturnKoenigs
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring

/-! TB-98. Restrict the complex linearizer to the real slice.
Only the given real germ is used in the return condition. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows.Koenigs
open PredictionTarget Filter Topology Metric

private def lift : Five →L[ℝ] CTrack :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i)

private def real : CTrack →L[ℝ] Five :=
  ContinuousLinearMap.pi fun i => Complex.reCLM.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℂ) i)

theorem linearize {d : Five → Five} (hd : AnalyticAt ℝ d 0) (zero : d 0 = 0)
    (half : ∀ v, fderiv ℝ d 0 v = (2:ℝ)⁻¹ • v) :
    ∃ H : Five → Five, AnalyticAt ℝ H 0 ∧ H 0 = 0 ∧
      HasFDerivAt H (ContinuousLinearMap.id ℝ Five) 0 ∧
      ∀ᶠ u in 𝓝 0, H u = (2:ℝ) • H (d u) := by
  obtain ⟨f,h,eq⟩ := extend_real hd
  have same : f ∘ lift =ᶠ[𝓝 0] lift ∘ d := eq
  change AnalyticAt ℂ f (lift 0) at h
  have der := ((h.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp 0 lift.hasFDerivAt).unique
    ((lift.hasFDerivAt.comp 0 hd.differentiableAt.hasFDerivAt).congr_of_eventuallyEq same)
  have f0 : f 0 = 0 := by
    have e := same.eq_of_nhds
    simpa only [Function.comp_apply,zero,map_zero] using e
  rw [map_zero] at h der
  have part (u : Five) : fderiv ℂ f 0 (lift u) = (2:ℂ)⁻¹ • lift u := by
    have e : fderiv ℂ f 0 (lift u) = lift (fderiv ℝ d 0 u) := DFunLike.congr_fun der u
    rw [e,half,map_smul]
    funext i
    simp [Complex.real_smul]
  have lin (z : CTrack) : fderiv ℂ f 0 z = (2:ℂ)⁻¹ • z := by
    have split : z = lift (real z) + Complex.I • lift (fun i => (z i).im) := by
      funext i
      change z i = ((z i).re:ℂ) + Complex.I * ((z i).im:ℂ)
      rw [mul_comm,Complex.re_add_im]
    conv_lhs => rw [split,map_add,map_smul,part,part,smul_comm Complex.I,← smul_add,← split]
  obtain ⟨r,B,a⟩ := small h f0 lin
  let H := real ∘ coord f ∘ lift
  have atZero : AnalyticAt ℂ (coord f) (lift 0) := by rw [map_zero]; exact a.analytic
  refine ⟨H,(real.analyticAt _).comp ((atZero.restrictScalars (𝕜 := ℝ)).comp
    (lift.analyticAt 0)),by simp [H,a.zero],?_,?_⟩
  · have d0 : HasFDerivAt (coord f) (ContinuousLinearMap.id ℂ CTrack) (lift 0) := by
      rw [map_zero]; exact a.derivative
    have dh := real.hasFDerivAt.comp 0 ((d0.restrictScalars ℝ).comp 0 lift.hasFDerivAt)
    exact dh
  filter_upwards [eq,closedBall_mem_nhds (0:Five) a.pos] with u hu small
  have le : ‖lift u‖ ≤ r := (Chart.norm_embed u).trans_le (mem_closedBall_zero_iff.mp small)
  change f (lift u) = lift (d u) at hu
  change real (coord f (lift u)) = (2:ℝ) • real (coord f (lift (d u)))
  rw [a.scale le,hu,two_smul,two_smul,map_add]

end ThreeBody.ReturnRows.Koenigs
