module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

/-! TB-89. One-sided residence traces and transverse instability. -/
@[expose] public section
noncomputable section
namespace ThreeBody.CaptureTrace
open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- A symplectic passage on a full phase circle preserves the positive
normal side. `pair` evaluates the section two-form on the phase vector
and a unit normal variation, at an interior point of a lifted turn. -/
theorem side {f : ℝ → ℝ} {P t A B N : ℝ}
    (ht : t ∈ Ioo 0 P) (ct : ContinuousOn f (Icc 0 P))
    (inj : InjOn f (Icc 0 P)) (shift : f P = f 0 + P)
    (ha : 0 < A) (hb : 0 < B) (pair : A = deriv f t * B * N) : 0 < N := by
  have p := ht.1.trans ht.2
  have inc := ct.strictMonoOn_of_injOn_Icc p.le (by linarith) inj
  have d : 0 ≤ derivWithin f (Icc 0 P) t := inc.monotoneOn.derivWithin_nonneg
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] at d
  by_contra! h
  exact ha.not_ge (pair.trans_le (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg d hb.le) h))

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Take the collar limit first, then the moment limit. `X` may include
the rescaled normal variable. No integrable bound on the residence
itself, or rate of convergence to its graph value, is used. -/
theorem mass [IsFiniteMeasure μ] {b : ℕ → X → ℝ} {g : X → ℝ} {trap : Set X}
    (meas : ∀ n, Measurable (b n)) (mg : Measurable g) (mt : MeasurableSet trap)
    (unit : ∀ n x, b n x ∈ Icc (0 : ℝ) 1) (range : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (trace : ∀ᵐ x ∂μ, Tendsto (fun n => b n x) atTop (𝓝 (g x)))
    (captured : ∀ᵐ x ∂μ, g x = 1 ↔ x ∈ trap) :
    ∃ L : ℕ → ℝ, (∀ k, Tendsto (fun n => ∫ x, b n x ^ k ∂μ) atTop (𝓝 (L k))) ∧
      Tendsto L atTop (𝓝 (μ.real trap)) := by
  have bound {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (k : ℕ) : ‖y ^ k‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hy.1 _)]
    exact pow_le_one₀ hy.1 hy.2
  refine ⟨fun k => ∫ x, g x ^ k ∂μ, fun k => ?_, ?_⟩
  · exact tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ((meas n).pow_const k).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun x => bound (unit n x) k)
      (trace.mono fun x h => h.pow k)
  · have lim : ∀ᵐ x ∂μ, Tendsto (fun k : ℕ => g x ^ k) atTop
        (𝓝 (trap.indicator (fun _ => (1 : ℝ)) x)) := by
      filter_upwards [captured] with x hx
      by_cases h : x ∈ trap
      · simp [h, hx.mpr h]
      · rw [indicator_of_notMem h]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (range x).1
          ((range x).2.lt_of_ne (fun he => h (hx.mp he)))
    have l := tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun k : ℕ => (mg.pow_const k).aestronglyMeasurable) (integrable_const _)
      (fun k => Eventually.of_forall fun x => bound (range x) k) lim
    simpa [integral_indicator mt] using l

/-- A one-sided lower estimate on the moments with any nonsummable
sequence of widths forces the mass at infinity to vanish. `cost k` is
the unnormalized integral of the kth moment over the whole collar. -/
theorem noSpike {I cost : ℕ → ℝ} {m : ℝ} (nonneg : 0 ≤ m)
    (lim : Tendsto I atTop (𝓝 m)) (budget : Summable cost)
    (spread : ∀ ε : ℝ, 0 < ε → ∃ w : ℕ → ℝ, (∀ k, 0 ≤ w k) ∧ ¬ Summable w ∧
      ∀ᶠ k in atTop, w k * (I k - ε) ≤ cost k) : m = 0 := by
  by_contra h
  have pos := nonneg.lt_of_ne (Ne.symm h)
  obtain ⟨w,hw,ns,lower⟩ := spread (m/4) (by linarith)
  apply ns
  apply Summable.of_norm_bounded_eventually_nat (budget.div_const (m/4))
  filter_upwards [lower, lim.eventually (lt_mem_nhds (show m/2 < m by linarith))]
    with k hk big
  rw [Real.norm_eq_abs, abs_of_nonneg (hw k)]
  apply (le_div_iff₀ (by linarith : 0 < m/4)).mpr
  exact (mul_le_mul_of_nonneg_left (by linarith : m/4 ≤ I k - m/4) (hw k)).trans hk

/-- A strip of width `w` about each hot graph observation forces at
least that much ambient occupation. Use arbitrary observation time
measure, e.g. regular time on the positive half-line. -/
theorem pressure {T : Type*} [MeasurableSpace T] {ν : Measure T} [SFinite ν]
    {G : (X × T) × ℝ → ℝ≥0∞} {w : X → T → ℝ}
    (mg : Measurable G)
    (finite : (∫⁻ z, G z ∂(μ.prod ν).prod volume) ≠ ∞)
    (tube : ∀ x t q, q ∈ Ioo 0 (w x t) → 1 ≤ G ((x,t),q)) :
    ∀ᵐ x ∂μ, (∫⁻ t, ENNReal.ofReal (w x t) ∂ν) < ∞ := by
  rw [lintegral_prod _ mg.aemeasurable,
    lintegral_prod _ mg.lintegral_prod_right'.aemeasurable] at finite
  filter_upwards [ae_lt_top mg.lintegral_prod_right'.lintegral_prod_right' finite] with x hx
  refine lt_of_le_of_lt (lintegral_mono fun t => ?_) hx
  have h : (Ioo 0 (w x t)).indicator (fun _ => (1 : ℝ≥0∞)) ≤ fun q => G ((x,t),q) := by
    intro q
    by_cases hq : q ∈ Ioo 0 (w x t)
    · simpa only [indicator_of_mem hq] using tube x t q hq
    · simp [indicator_of_notMem hq]
  have e := lintegral_mono (μ := volume) h
  rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, one_mul,
    Real.volume_Ioo, sub_zero] at e
  exact e

/-- Bootstrap for the normal variation. A continuous error starting
below `2a` cannot reach `2a` if its quadratic feedback is small. -/
theorem barrier {z : ℝ → ℝ} {a b T : ℝ} (time : 0 ≤ T)
    (ct : ContinuousOn z (Icc 0 T)) (start : z 0 < 2*a)
    (small : 4*b*a < 1) (pos : 0 < a)
    (ineq : ∀ t ∈ Icc 0 T, z t ≤ a + b * z t ^ 2) : z T < 2*a := by
  by_contra! h
  obtain ⟨t,ht,hit⟩ := intermediate_value_Icc time ct
    (show 2*a ∈ Icc (z 0) (z T) from ⟨start.le,h⟩)
  have e := ineq t ht
  rw [hit] at e
  nlinarith [mul_lt_mul_of_pos_right small pos]

end ThreeBody.CaptureTrace
