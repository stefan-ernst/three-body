module

public import ThreeBody.PredictionImage
public import ThreeBody.PredictionRetract
public import ThreeBody.BlockPack
import Mathlib.Tactic.Positivity

/-! TB-73. Only estimates on complex phase germs and physical tangent
directions remain in the dynamical premise. Neither ambient projection
maps nor a finite list of complex patches is requested. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Filter Topology Metric Set
open Chart (CZ)

/-- `b` pays for both the normal radius and the first usable horizon.
Increasing it relaxes both conditions. -/
def BoundedFrom (μ : ℚ) (k d b : ℕ) (z : CZ) : Prop :=
  ∀ n ≥ b, ∀ σ : ℚ, |σ| = 1 → ∀ i ≤ 2^n,
    ∀ u ∈ closedBall z (Chart.radius b d n),
      ‖longMap (masses μ) (σ / 2^d) k i u‖ ≤ 2^k

theorem bounded_mono (μ : ℚ) (k d : ℕ) : Monotone (BoundedFrom μ k d) := by
  intro b c le z h n hn σ unit i hi u hu
  apply h n (le.trans hn) σ unit i hi u
  exact closedBall_subset_closedBall
    (div_le_div_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) le)) (pow_pos (Chart.horizon_pos d n) 3).le) hu

/-- Constants and the neighborhood may depend on the phase and on
the local representative of its analytic extension, but not on `n`. -/
def PhaseEstimates (μ : ℚ) (K : Five → Relative) (θ : Five) : Prop :=
  ∀ k₀ : ℕ, ∃ k ≥ k₀, ∀ d₀ : ℕ, ∃ d ≥ d₀,
    (∀ t F, ExtendsPhase (angles μ k K) t F → ∃ b, ∀ᶠ u in 𝓝 (Chart.embed t),
      BoundedFrom μ k d b (F u)) ∧
    ∃ C ≥ (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ σ : ℚ, |σ| = 1 → ∀ i ≤ 2^n,
      Tangent k (reference μ (K θ)) (longMap (masses μ) (σ / 2^d) k i) C (Chart.horizon d n)

theorem PhaseEstimates.bounds {μ : ℚ} {K : Five → Relative} {θ : Five}
    (e : PhaseEstimates μ K θ) (image : ∀ k, PeriodicImage (angles μ k K)) :
    PhaseBounds μ (range K) (K θ) := by
  obtain ⟨k₀,late⟩ := eventually_atTop.1 (angles_inside (image 0))
  obtain ⟨k,hk,data⟩ := e k₀
  refine ⟨k,fun d₀ => ?_⟩
  obtain ⟨d,hd,values,C,hC,linear⟩ := data d₀
  obtain ⟨a,atlas⟩ := (image k).uniform (bounded_mono μ k d) values
  refine ⟨d,hd,a,C,hC,?_⟩
  filter_upwards [linear,eventually_ge_atTop a] with n lin hn
  intro σ unit
  refine ⟨?_,lin σ unit⟩
  rw [phaseSet,← range_comp]
  change Patches _ _ _ _ _ _ (range (angles μ k K))
  refine ⟨late k hk,fun z hz => ?_⟩
  obtain ⟨P,h⟩ := atlas z hz
  exact ⟨P,fun u hu => (h u hu).1,fun w hw hw' => (h _ hw').2.1 (mem_image_of_mem _ hw),
    fun i hi u hu => (h u hu).2.2 n hn σ unit i hi⟩

/-- TB-70 v6 runs budget decoding, scalar assembly and trial control.
The prefix programs must meet their time bounds also on rejected trials. -/
theorem algorithm_of_programs (cols : Binary.Trial.Columns) (out : Binary.Trial.Readout)
    (check : Binary.Trial.Verifier) : Nonempty Algorithm := by
  obtain ⟨engine,p,ok⟩ := Binary.Trial.assemble cols out check
  exact ⟨engine,p,ok⟩

end ThreeBody.PredictionTarget
