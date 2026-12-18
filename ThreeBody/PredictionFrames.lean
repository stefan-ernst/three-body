module

public import ThreeBody.PredictionTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-73. Reduction to one-cell geometry. Neither the horizon nor
a bound on an iterated map occurs in `CellFrames`. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Filter Topology Metric
open Chart (CZ)

def CellFrames (μ : ℚ) (K : Five → Relative) (w : Five) : Prop :=
  ∀ k₀ : ℕ, ∃ k ≥ k₀, ∀ r F, Strip (angles μ k K) r F →
    ∀ d₀ : ℕ, ∃ d ≥ d₀, ∃ R M : ℝ, ∀ᶠ v in 𝓝 (0:CTrack),
      ∃ D U, Moving μ d w (centerAt k F v) R M D U ∧
        (v = 0 → ∀ t, Aligned k (reference μ (K t)) (D t) M)

theorem CellFrames.dynamics {μ : ℚ} {K : Five → Relative} {w : Five}
    (e : CellFrames μ K w) (θ : Five) : LocalDynamics μ K w θ := by
  intro k₀
  obtain ⟨k,hk,frames⟩ := e k₀
  refine ⟨k,hk,fun r F s d₀ => ?_⟩
  obtain ⟨j,safe⟩ := Cell.depth (masses μ)
    (show 1 ≤ (2:ℝ)^k+1 from le_add_of_nonneg_left (by positivity))
  obtain ⟨d,hd,R,M,localFrames⟩ := frames r F s (max d₀ j)
  obtain ⟨D,U,m,aligned⟩ := localFrames.self_of_nhds
  obtain ⟨b,bd⟩ := Moving.budget m.pos m.size k d
  have hr := m.pos
  have hm := zero_lt_one.trans_le m.size
  refine ⟨d,by omega,fun t => ⟨b,?_⟩,Moving.slope R M d,by unfold Moving.slope; positivity,?_⟩
  · filter_upwards [localFrames] with v hv
    obtain ⟨_,_,a,_⟩ := hv
    exact a.excursion bd t
  · refine Eventually.of_forall fun n σ unit i hi => ?_
    have atx : centerAt k F 0 θ = (2:ℂ)^k • inputPoint k (reference μ (K θ)) := by
      have zero : Chart.embed (0:Five) = 0 := by funext i; simp
      have eq := (s.real θ).self_of_nhds
      rw [zero,add_zero] at eq
      exact congrArg ((2:ℂ)^k • ·) eq
    refine m.tangent unit (fun t => ?_) atx (aligned rfl θ) hi
    have cap := s.margin t (mem_ball_self s.pos)
    exact (step_analytic (safe d (by omega) σ unit.le)
      (add_le_add_left (cap.trans
        (mul_le_of_le_one_right (by positivity) (by norm_num))) _)).differentiableAt

end ThreeBody.PredictionTarget
