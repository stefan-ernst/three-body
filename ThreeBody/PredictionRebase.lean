module

public import ThreeBody.PredictionAtlas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-73. Use two-sided coordinates centered on real phases only.
The uniform bounds for complex starts follow by shifting the origins
inside those charts. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Filter Topology Metric
open Chart (CZ)

def OneCell (μ : ℚ) (d : ℕ) (w : Five) (D : Five → Frame → CZ)
    (U : ℚ → Five → Frame → Frame) (r : ℝ) (σ : ℚ) : Prop :=
  ∀ t, Flag (U σ t) r 1 ∧ ∀ x : Frame, ‖x‖ ≤ r →
    let h := σ/2^d
    complexStep (masses μ) h (D t x) = D (t+(h:ℝ) • w) (U σ t x)

namespace Atlas
variable {μ : ℚ} {d k : ℕ} {K : Five → Relative} {w : Five} {J : CTrack →L[ℂ] Sliding}
    {D : Five → Frame → CZ} {P : Five → CZ → Frame} {ρ : ℝ}
    (a : Atlas μ K J D P ρ)
include a

theorem rebase {U : ℚ → Five → Frame → Frame} {R M : ℝ}
    (step : ∀ σ, |σ| = 1 → ∃ r, R ≤ r/2 ∧ 1+r ≤ M ∧ OneCell μ d w D U r σ)
    (hr : 0 < R) (small : R ≤ ρ/2) (thin : R ≤ ρ*ρ/2)
    (hm : 1 ≤ M) (large : ρ⁻¹ ≤ M) {b : Sliding} (hb : ‖b‖ ≤ R) :
    Moving μ d w (fun t => D t (layer b)) R M
      (fun t x => D t (layer b + x)) (fun σ t => moveOrigin (U σ t) b) := by
  have hp := a.pos
  have bound : ‖layer b‖ ≤ ρ := by rw [layer_norm]; linarith
  have sub (x : Frame) (hx : ‖x‖ ≤ R) : ‖layer b + x‖ ≤ ρ :=
    (norm_add_le _ _).trans (by rw [layer_norm]; linarith)
  refine ⟨hr,hm,by simp,?_,?_,?_,?_,?_⟩
  · intro t x hx
    have hx' := sub x (mem_closedBall_zero_iff.mp hx)
    exact (a.chart t (layer b + x) (mem_closedBall_zero_iff.mpr (by linarith))).comp
      (f := fun u => layer b + u) (analyticAt_const.add analyticAt_id)
  · intro t x hx
    apply (a.lip t (sub x hx) bound).trans
    rw [add_sub_cancel_left,inv_mul_le_iff₀ hp]
    linarith
  · intro t e he
    let z := D t (layer b)
    have h1 : ‖z - base μ K t‖ ≤ ρ/2 :=
      (a.near t bound).trans ((inv_mul_le_iff₀ hp).mpr (by rw [layer_norm]; linarith))
    have h2 : ‖z + e - base μ K t‖ ≤ ρ := by
      rw [add_sub_right_comm]
      exact (norm_add_le _ _).trans (by linarith)
    have inv : P t z = layer b := a.left _ _ bound
    refine ⟨P t (z+e) - layer b,by rw [add_sub_cancel,a.right _ _ h2],?_⟩
    have est := local_lip hp (a.inverse t)
      (fun y hy => a.cap t y (mem_closedBall_iff_norm.mp hy)) h2 (y := z) (by linarith)
    rw [inv,add_sub_cancel_left] at est
    exact est.trans (mul_le_mul_of_nonneg_right large (norm_nonneg _))
  · intro σ unit t
    obtain ⟨r,le,big,h⟩ := step σ unit
    exact (h t).1.move (hb.trans le) hr le big
  · intro σ unit t x hx
    obtain ⟨r,le,_,h⟩ := step σ unit
    have inc : ‖layer b + x‖ ≤ r := (norm_add_le _ _).trans (by rw [layer_norm]; linarith)
    dsimp only [moveOrigin]
    rw [add_sub_cancel]
    exact (h t).2 _ inc

theorem frames (turn : Turns μ K w) {F : Five → CTrack → CZ} {r : ℝ}
    (hk : 2 ≤ k) (s : Strip (angles μ k K) r F)
    (safe : ∀ σ : ℚ, |σ| = 1 → Cell.Safe (masses μ) (σ/2^d) (2^k+1))
    (test : ∀ σ : ℚ, |σ| = 1 → ∀ t, RealFlag (transition μ w D P (σ/2^d) t))
    {L : ℝ} (align : ∀ t, Aligned k (reference μ (K t)) (D t) L) :
    ∃ R M : ℝ, ∀ᶠ v in 𝓝 (0:CTrack), ∃ D U, Moving μ d w (centerAt k F v) R M D U ∧
      (v = 0 → ∀ t, Aligned k (reference μ (K t)) (D t) M) := by
  have eq := a.center s
  have at0 (t) : base μ K t = centerAt k F 0 t := by simpa [a.origin] using eq.self_of_nhds t
  have bd (t) : ‖base μ K t‖ ≤ 2^k*(3/4:ℝ) := by
    rw [at0]; exact s.margin _ (mem_ball_self s.pos)
  let U := fun (σ : ℚ) => transition μ w D P (σ/2^d)
  have each (σ : ℚ) (unit : |σ| = 1) : ∃ b > 0, OneCell μ d w D U b σ :=
    a.step hk turn (safe σ unit) bd (test σ unit)
  obtain ⟨p,hp,plus⟩ := each 1 (by simp)
  obtain ⟨m,hm,minus⟩ := each (-1) (by simp)
  let R := min (min (ρ/2) (ρ*ρ/2)) (min (p/2) (m/2))
  let M := max (max L ρ⁻¹) (1+p+m)
  have hρ := a.pos
  have hr : 0 < R := by unfold R; positivity
  have low : R ≤ min (ρ/2) (ρ*ρ/2) := min_le_left ..
  have high : R ≤ min (p/2) (m/2) := min_le_right ..
  have one : 1+p+m ≤ M := le_max_right ..
  have size : max L ρ⁻¹ ≤ M := le_max_left ..
  have step : ∀ σ : ℚ, |σ| = 1 → ∃ b, R ≤ b/2 ∧ 1+b ≤ M ∧ OneCell μ d w D U b σ := by
    intro σ unit
    rcases (abs_eq zero_le_one).mp unit with rfl | rfl
    · exact ⟨p,high.trans (min_le_left ..),by linarith,plus⟩
    · exact ⟨m,high.trans (min_le_right ..),by linarith,minus⟩
  have near : ∀ᶠ v in 𝓝 (0:CTrack), ‖J v‖ ≤ R := by
    filter_upwards [J.continuous.continuousAt.eventually
      (closedBall_mem_nhds (J 0) hr)] with v hv
    simpa using hv
  refine ⟨R,M,?_⟩
  filter_upwards [eq,near] with v hv small
  have result := a.rebase step hr (low.trans (min_le_left ..)) (low.trans (min_le_right ..))
    (by linarith) ((le_max_right ..).trans size) small
  rw [show (fun t => D t (layer (J v))) = centerAt k F v from funext hv] at result
  refine ⟨_,_,result,?_⟩
  rintro rfl t
  simp only [map_zero,zero_add]
  intro u
  obtain ⟨y,hy,le,he⟩ := align t u
  exact ⟨y,hy,le.trans (mul_le_mul_of_nonneg_right ((le_max_left ..).trans size)
    (norm_nonneg u)),he⟩

end Atlas
end ThreeBody.PredictionTarget
