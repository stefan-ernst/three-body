module

public import ThreeBody.EscapeBounds
public import ThreeBody.UniformError
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! After subtracting a linear trend, the base length escapes to infinity
with vanishing increments. This excludes uniform absolute accuracy for
polynomial observations of finite linear systems on a changing shape. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape
open Filter Topology Prediction

private theorem linear_shifts (a δ : ℝ) : FiniteShifts (sample δ (fun t => a*t)) := by
  apply finite_of_recurrence ⟨2, ![-1, 2]⟩
  intro k
  simp [Fin.sum_univ_two, sample]
  ring

-- A forward-ray version of the mean value argument: no equation is needed
-- for negative times, where this family has no continuation promise.
private theorem ray_slow {f g : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (df : ∀ t ≥ 0, HasDerivAt f (g t) t)
    (hu : Tendsto f atTop atTop) (hg : Tendsto g atTop (𝓝 0)) :
    SlowEscape (sample δ f) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hδ
  refine ⟨hu.comp ht, ?_⟩
  have h (k : ℕ) := exists_hasDerivAt_eq_slope f g (lt_add_of_pos_right (k*δ) hδ)
    (fun t h => (df t ((by positivity : (0 : ℝ) ≤ k*δ).trans h.1)).continuousAt.continuousWithinAt)
    (fun t h => df t ((by positivity : (0 : ℝ) ≤ k*δ).trans h.1.le))
  choose u hu eq using h
  have tu := tendsto_atTop_mono (fun k => (hu k).1.le) ht
  have lim := (hg.comp tu).mul_const δ
  rw [zero_mul] at lim
  apply lim.congr
  intro k
  simp [Function.comp, eq, diff, sample, add_mul, div_mul_cancel₀ _ hδ.ne']

namespace Flight
variable {μ : ℝ} (f : Flight μ)

theorem residual (hm : 0 < μ) {δ c : ℝ} (hδ : 0 < δ) (hc : Tendsto f.u atTop (𝓝 c)) :
    SlowEscape (sample δ (fun t => 2*f.x t - 2*c*t)) := by
  have d (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun s => 2*f.x s - 2*c*s) (2*f.u t - 2*c) t := by
    simpa using ((f.dx t ht).const_mul 2).fun_sub ((hasDerivAt_id' t).const_mul (2*c))
  apply ray_slow hδ d
  · have top : Tendsto (fun s : ℝ => 1+s) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_id
    have lim := (Real.tendsto_log_atTop.comp top).const_mul_atTop (by positivity : 0 < μ/18)
    apply tendsto_atTop_mono' atTop _ lim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h := (f.limit_bounds hm hc ht).1
    simp only [drift, Function.comp_apply] at h ⊢
    linarith
  · simpa using (hc.const_mul 2).sub_const (2*c)

theorem unbounded_error (hm : 0 < μ) {δ : ℝ} (hδ : 0 < δ)
    {g : Signal} (hg : FiniteShifts g) (C : ℝ) :
    ∃ k : ℕ, C < |g k - f.base (k*δ)| := by
  obtain ⟨c, _, hc⟩ := f.speed_limit hm
  have hs := hg.add (linear_shifts (-(2*c)) δ)
  obtain ⟨k, hk⟩ := (f.residual hm hδ hc).unbounded_error hs C
  refine ⟨k, ?_⟩
  rw [f.base_eq (by positivity)]
  simp only [Pi.add_apply, sample] at hk
  rwa [show g k - 2*f.x (k*δ) =
    g k + -(2*c)*(k*δ) - (2*f.x (k*δ) - 2*c*(k*δ)) by ring]

end Flight

/-- One global forward orbit for each common mass. The time grid and
the fitted model can both be chosen after the launch is fixed. -/
theorem changing_shape_obstruction {μ : ℝ} (hm : 0 < μ) (hμ : μ ≤ 1) :
    ∃ f : Flight μ, Solves (fun _ => μ) (Set.Ici 0) f.position f.velocity ∧
      2 * f.side 0 ^ 2 = f.base 0 ^ 2 ∧
      (∀ t > 0, f.base t ^ 2 < 2 * f.side t ^ 2) ∧
      ∀ δ > 0, ∀ g ∈ polynomialOutputs δ, ∀ C : ℝ, ∃ k : ℕ, C < |g k - f.base (k*δ)| := by
  obtain ⟨f⟩ := exists_flight hm hμ
  exact ⟨f, f.solves hm, f.changes_shape.1, f.changes_shape.2, fun _ hδ _ hg =>
    f.unbounded_error hm hδ (finite_of_polynomial hδ hg)⟩

end ThreeBody.Escape
