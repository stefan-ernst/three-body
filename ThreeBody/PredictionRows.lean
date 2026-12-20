module

public import ThreeBody.PredictionInvariant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-73. Discharge the last three derivative rows at every nearby
layer point from offset conservation, without assuming invariance of
the inverse chart away from the reference. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Metric Filter Topology Set
open Chart (CZ)

variable {μ h : ℚ} {K : Five → Relative} {w : Five} {J : CTrack →L[ℂ] Sliding}
    {D : Five → Frame → CZ} {P : Five → CZ → Frame} {ρ : ℝ} {k : ℕ}

theorem center_step (turn : Turns μ K w) (safe : Cell.Safe (masses μ) h (2^k+1))
    (bd : ∀ t, ‖reference μ (K t)‖ < 2^k) (t) :
    complexStep (masses μ) h (base μ K t) = base μ K (t+(h:ℝ) • w) := by
  have eq := sample_orbit safe (turn t) (fun _ => (bd _).le) 1
  simp only [Nat.cast_one,one_mul,zero_smul,add_zero] at eq
  exact (step_real _).trans (congrArg Chart.embed eq)

theorem Atlas.frozenGerm (a : Atlas μ K J D P ρ) (turn : Turns μ K w) (cal : Calibrated μ K P)
    (safe : Cell.Safe (masses μ) h (2^k+1)) (bd : ∀ t, ‖reference μ (K t)‖ < 2^k) (t) :
    AnalyticAt ℂ (transition μ w D P h t) 0 ∧
    (fun x => (transition μ w D P h t x).2.2) =ᶠ[𝓝 0] fun x => x.2.2 := by
  let S := complexStep (masses μ) h
  let t' := t+(h:ℝ) • w
  let U := transition μ w D P h t
  have hp := a.pos
  have move : S (base μ K t) = base μ K t' := center_step turn safe bd t
  have small : ‖base μ K t‖+1 ≤ (2:ℝ)^k+1 := by simpa [base] using (bd t).le
  have hs : AnalyticAt ℂ S (base μ K t) := step_analytic safe small
  have hd := a.chart t 0 (mem_closedBall_self (by positivity))
  have hD : Tendsto (D t) (𝓝 0) (𝓝 (base μ K t)) := by
    rw [← a.origin]; exact hd.continuousAt
  have hS : Tendsto S (𝓝 (base μ K t)) (𝓝 (base μ K t')) := by
    rw [← move]; exact hs.continuousAt
  have hol : AnalyticAt ℂ U 0 := by
    have first : AnalyticAt ℂ S (D t 0) := by rw [a.origin]; exact hs
    have next : AnalyticAt ℂ (P t') (S (D t 0)) := by
      rw [a.origin,move]; exact a.inverse _ _ (mem_closedBall_self (by positivity))
    exact next.comp (f := S ∘ D t) (first.comp hd)
  have inv := step_bias safe (add_lt_add_left (bd t) 1) (turn.nonzero t)
  have eq : (fun x => (U x).2.2) =ᶠ[𝓝 0] (fun x : Frame => x.2.2) := by
    filter_upwards [hD.eventually (a.calibration turn cal t),hD.eventually inv,
      hD.eventually (hS.eventually (a.calibration turn cal t')),closedBall_mem_nhds 0 hp]
      with x before same after hx
    change (P t' (S (D t x))).2.2 = x.2.2
    change bias (S (D t x)) = bias (D t x) at same
    rw [after,same,← before,a.left _ _ (mem_closedBall_zero_iff.mp hx)]
  exact ⟨hol,eq⟩

theorem Atlas.last (a : Atlas μ K J D P ρ) (turn : Turns μ K w) (cal : Calibrated μ K P)
    (safe : Cell.Safe (masses μ) h (2^k+1)) (bd : ∀ t, ‖reference μ (K t)‖ < 2^k) (t) :
    ∀ᶠ x in 𝓝 (0:Frame), ∀ u, (fderiv ℂ (transition μ w D P h t) x u).2.2 = u.2.2 := by
  obtain ⟨hol,eq⟩ := a.frozenGerm turn cal safe bd t
  filter_upwards [hol.eventually_analyticAt,eq.eventuallyEq_nhds] with x hx he
  have d := hx.differentiableAt.hasFDerivAt.snd.snd
  have id := (hasFDerivAt_id (𝕜 := ℂ) x).snd.snd
  exact fun u => DFunLike.congr_fun (d.unique (id.congr_of_eventuallyEq he)) u

end ThreeBody.PredictionTarget
