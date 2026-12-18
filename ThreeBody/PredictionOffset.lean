module

public import ThreeBody.PredictionTranslate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-73. The remaining nonlinear estimate concerns differences up to
first exit, relative to an exactly translated complex phase center. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Metric Filter Topology Set
open Chart (CZ)

/-- Start the difference equation inside the normal radius (in
unscaled units). Only earlier differences are assumed to be small. -/
def Excursion (μ : ℚ) (k d b : ℕ) (w : Five) (F : Five → CTrack → CZ)
    (t : Five) (v : CTrack) : Prop :=
  ∀ n ≥ b, ∀ σ : ℚ, |σ| = 1 →
    let h := σ / 2^d
    let z := fun j : ℕ => (2:ℂ)^k • F (t + ((j:ℝ)*h) • w) v
    ∀ i ≤ 2^n, ∀ e : ℕ → CZ, ‖e 0‖ ≤ 2^k * Chart.radius b d n →
      (∀ j < i, e (j+1) = complexStep (masses μ) h (z j + e j) -
        complexStep (masses μ) h (z j)) →
      (∀ j < i, ‖e j‖ ≤ 1) → ‖e i‖ ≤ 1

/-- The strip is available by `PeriodicImage.strip`. Even the size
of the neighborhood in the complex angle increment may be local. -/
def LocalDynamics (μ : ℚ) (K : Five → Relative) (w θ : Five) : Prop :=
  ∀ k₀ : ℕ, ∃ k ≥ k₀, ∀ r F, Strip (angles μ k K) r F →
    ∀ d₀ : ℕ, ∃ d ≥ d₀,
      (∀ t, ∃ b, ∀ᶠ v in 𝓝 0, Excursion μ k d b w F t v) ∧
      ∃ C ≥ (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ σ : ℚ, |σ| = 1 → ∀ i ≤ 2^n,
        Tangent k (reference μ (K θ)) (longMap (masses μ) (σ / 2^d) k i) C (Chart.horizon d n)

variable {μ : ℚ} {K : Five → Relative} {w θ : Five}

theorem Strip.bounded {k d b : ℕ} {F : Five → CTrack → CZ} {r : ℝ}
    (s : Strip (angles μ k K) r F) (turn : Turns μ K w) (hk : 2 ≤ k)
    (step : ∀ σ : ℚ, |σ| = 1 → Cell.Safe (masses μ) (σ / 2^d) (2^k+1))
    {t : Five} {v : CTrack} (hv : v ∈ ball 0 r) (diff : Excursion μ k d b w F t v) :
    BoundedFrom μ k d b (F t v) := by
  intro n hn σ unit i hi u hu
  let h := σ / 2^d
  let z := fun j : ℕ => (2:ℂ)^k • F (t + ((j:ℝ)*h) • w) v
  let e := fun j => longMap (masses μ) h k j u - z j
  have init : ‖e 0‖ ≤ 2^k * Chart.radius b d n := by
    simp only [e,z,longMap,Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_smul,
      add_zero,← smul_sub,norm_smul,norm_pow,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hu) (by positivity)
  have along (j) : z j = longMap (masses μ) h k j (F t v) :=
    (s.translate turn (step σ unit) t hv j).symm
  have eq (j) : e (j+1) = complexStep (masses μ) h (z j + e j) -
      complexStep (masses μ) h (z j) := by
    simp only [e,along,longMap,Function.iterate_succ_apply',add_sub_cancel]
  have control (l) (hl : l ≤ 2^n) : ‖e l‖ ≤ 1 := by
    induction l using Nat.strong_induction_on with
    | ind l ih =>
      exact diff n hn σ unit l hl e init (fun j _ => eq j) (fun j hj => ih j hj (hj.le.trans hl))
  have center : ‖z i‖ ≤ 2^k * (3/4:ℝ) := s.margin _ hv
  have big : (2:ℝ)^2 ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
  exact (norm_le_norm_sub_add _ (z i)).trans
    ((add_le_add (control i hi) center).trans (by linarith))

theorem LocalDynamics.estimates (e : LocalDynamics μ K w θ)
    (image : ∀ k, PeriodicImage (angles μ k K)) (turn : Turns μ K w) :
    PhaseEstimates μ K θ := by
  obtain ⟨N,large⟩ := eventually_atTop.1 (angles_inside (image 0))
  intro k₀
  obtain ⟨k,hk,all⟩ := e (max k₀ (max 2 N))
  obtain ⟨r,F,s⟩ := (image k).strip (fun t => large k (by omega) _ (mem_range_self t))
  obtain ⟨D,safe⟩ := Cell.depth (masses μ)
    (show 1 ≤ (2:ℝ)^k+1 from le_add_of_nonneg_left (by positivity))
  refine ⟨k,by omega,fun d₀ => ?_⟩
  obtain ⟨d,hd,offset,lin⟩ := all r F s (max d₀ D)
  refine ⟨d,by omega,?_,lin⟩
  intro t G hg
  obtain ⟨b,hb⟩ := offset t
  have sh : Tendsto (fun u => u-Chart.embed t) (𝓝 (Chart.embed t)) (𝓝 0) := by
    simpa using (continuous_sub_right (Chart.embed t)).tendsto (Chart.embed t)
  refine ⟨b,?_⟩
  filter_upwards [s.unique hg,sh.eventually hb,sh.eventually (ball_mem_nhds _ s.pos)]
    with u eq diff mem
  rw [eq]
  exact s.bounded turn (by omega) (fun σ h => safe d (by omega) σ h.le) mem diff

end ThreeBody.PredictionTarget
