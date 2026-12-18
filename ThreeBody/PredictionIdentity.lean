module

public import ThreeBody.PredictionRetract
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-73. Two complex phase germs agreeing for all real angles near
zero agree on their common ball. Use only one-variable accumulation. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open Filter Topology Metric
open Chart (CZ)

theorem real_slice_identity {ι E : Type} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f g : (ι → ℂ) → E} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) (hg : AnalyticOnNhd ℂ g (ball 0 r))
    (agree : ∀ᶠ y : ι → ℝ in 𝓝 0, f (Chart.embed y) = g (Chart.embed y)) :
    Set.EqOn f g (ball 0 r) := by
  apply hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_ball _ _).isPreconnected
    (mem_ball_self hr)
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp agree
  filter_upwards [ball_mem_nhds (0:ι → ℂ) (by positivity : 0 < min r ε / 4)] with z hz
  rw [mem_ball_zero_iff] at hz
  let x : ι → ℝ := fun i => (z i).re
  let y : ι → ℝ := fun i => (z i).im
  let L := fun t : ℂ => Chart.embed x + t • Chart.embed y
  have bx : ‖x‖ ≤ ‖z‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (Complex.abs_re_le_norm _).trans (norm_le_pi_norm z i)
  have by' : ‖y‖ ≤ ‖z‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (Complex.abs_im_le_norm _).trans (norm_le_pi_norm z i)
  have small (t : ℂ) (ht : t ∈ ball 0 2) : ‖L t‖ < min r ε := by
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [norm_smul,Chart.norm_embed,Chart.norm_embed]
    linarith [mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp ht).le (norm_nonneg y),
      norm_nonneg z]
  have maps : Set.MapsTo L (ball 0 2) (ball 0 r) :=
    fun t ht => mem_ball_zero_iff.mpr ((small t ht).trans_le (min_le_left ..))
  have hol : AnalyticOnNhd ℂ L (ball 0 2) := fun _ _ => by unfold L; fun_prop
  have near : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt
      (x := (0:ℝ)) (s := {0}ᶜ)).tendsto_nhdsWithin (t := {(↑(0:ℝ):ℂ)}ᶜ)
        (fun _ h => by simpa using h)
  have freq : ∃ᶠ t in 𝓝[≠] (0:ℂ), (f ∘ L) t = (g ∘ L) t := by
    apply near.frequently
    apply Eventually.frequently
    filter_upwards [near.eventually (mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds 0 (by norm_num : (0:ℝ) < 2)))] with t ht
    have eq : Chart.embed (x + t • y) = L t := by
      funext i
      simp [L]
    have close : x + t • y ∈ ball 0 ε := by
      rw [mem_ball_zero_iff,← Chart.norm_embed,eq]
      exact (small t ht).trans_le (min_le_right ..)
    simpa only [eq,Function.comp_apply] using (show f (Chart.embed (x+t • y)) =
      g (Chart.embed (x+t • y)) from sub close)
  have endpt : L Complex.I = z := by
    funext i
    apply Complex.ext <;> simp [L,x,y]
  have eq := (hf.comp hol maps).eqOn_of_preconnected_of_frequently_eq (hg.comp hol maps)
    (convex_ball _ _).isPreconnected (mem_ball_self (by norm_num)) freq
    (show Complex.I ∈ ball 0 2 by simp)
  simpa only [Function.comp_apply,endpt] using eq

theorem phase_identity {f g : CTrack → CZ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) (hg : AnalyticOnNhd ℂ g (ball 0 r))
    (agree : ∀ᶠ y : Five in 𝓝 0, f (Chart.embed y) = g (Chart.embed y)) :
    Set.EqOn f g (ball 0 r) :=
  real_slice_identity hr hf hg agree

end ThreeBody.PredictionTarget
