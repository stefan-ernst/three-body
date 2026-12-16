module

public import ThreeBody.EscapeNewton
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrate two inverse-square bounds, first from launch and then from
the limiting speed. The latter reveals a logarithmic error in extrapolating
even with the exact velocity at infinity. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape
open Filter Topology Set

def drift (a b t : ℝ) := 1 + a*t + b*Real.log (1+t)

variable {μ t : ℝ}

theorem drift_deriv (a b : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (drift a b) (a + b/(1+t)) t := by
  have d := ((hasDerivAt_id' t).const_add 1).log (by positivity)
  apply ((line_deriv 1 a t).fun_add (d.const_mul b)).congr_deriv
  ring

-- Exact composition at two physical times without any intermediate state.
theorem drift_add (a b : ℝ) {s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    drift a b (t+s) = drift a b t + a*s + b*Real.log (1 + s/(1+t)) := by
  have eq : 1 + (t+s) = (1+t)*(1+s/(1+t)) := by field_simp; ring
  unfold drift
  rw [eq, Real.log_mul (by positivity) (by positivity)]
  ring

-- Integrating 1/(1+t) below the trapezoid gives a rational upper bound.
theorem log_upper (ht : 0 ≤ t) :
    Real.log (1+t) ≤ t - t^2/(2*(1+t)) := by
  have d (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt (fun z => z - z^2/(2*(1+z))) (1/(1+s) + s^2/(2*(1+s)^2)) s := by
    have e := hasDerivAt_id' s
    apply (e.fun_sub ((e.fun_pow 2).fun_div ((e.const_add 1).const_mul 2)
      (by positivity))).congr_deriv
    field_simp
    ring
  exact compare (fun s hs => ((hasDerivAt_id' s).const_add 1).log (by positivity))
    d (by simp) (fun _ _ => le_add_of_nonneg_right (by positivity)) ht

theorem shift_deriv {u : ℝ → ℝ} {v : ℝ} (d : HasDerivAt u v t)
    (b : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => u s - b/(1+s)) (v + b/(1+t)^2) t := by
  apply (d.fun_sub ((hasDerivAt_const t b).fun_div ((hasDerivAt_id' t).const_add 1)
    (by positivity))).congr_deriv
  ring

theorem decreasing {f g : ℝ → ℝ} (df : ∀ t ≥ 0, HasDerivAt f (g t) t)
    (hg : ∀ t ≥ 0, g t ≤ 0) : AntitoneOn f (Ici 0) := by
  have h := increasing (fun s hs => (df s hs).neg) (fun s hs => neg_nonneg.mpr (hg s hs))
  exact fun _ ha _ hb hab => neg_le_neg_iff.mp (h ha hb hab)

theorem ray_limit {u : ℝ → ℝ} {a : ℝ} (hu : AntitoneOn u (Ici 0))
    (ha : ∀ t ≥ 0, a ≤ u t) : ∃ c : ℝ, a ≤ c ∧ Tendsto u atTop (𝓝 c) := by
  let v (s : ℝ) := u (max 0 s)
  have anti : Antitone v := fun _ _ h =>
    hu (le_max_left _ _) (le_max_left _ _) (max_le_max le_rfl h)
  have lb : BddBelow (range v) := ⟨a, by rintro _ ⟨s, rfl⟩; exact ha _ (le_max_left _ _)⟩
  have lim : Tendsto u atTop (𝓝 (⨅ s, v s)) := by
    apply (tendsto_atTop_ciInf anti lb).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    simp [v, max_eq_right hs]
  exact ⟨_, ge_of_tendsto lim ((eventually_ge_atTop (0 : ℝ)).mono ha), lim⟩

namespace Flight
variable (f : Flight μ)

theorem curvature (hm : 0 < μ) (ht : 0 ≤ t) :
    -(2*μ)/(1+t)^2 ≤ fx μ (f.x t) (f.y t) ∧
    fx μ (f.x t) (f.y t) ≤ -(μ/36)/(1+t)^2 := by
  have hx := f.x_pos ht
  have h := (force_bounds hm (by positivity : 0 < 1+t) (f.xb t ht).1
    (by linarith [f.yb t ht] : 1+t ≤ f.y t)).1
  refine ⟨by rw [← neg_mul]; exact h.1, h.2.trans ?_⟩
  have hp : f.x t ≤ 3*(1+t) := by linarith [(f.xb t ht).2]
  rw [neg_div, neg_div, neg_le_neg_iff]
  field_simp
  nlinarith [pow_le_pow_left₀ hx.le hp 2]

theorem speed_anti (hm : 0 < μ) : AntitoneOn f.u (Ici 0) :=
  decreasing f.du fun _ ht => (f.curvature hm ht).2.trans (by
    rw [neg_div]; exact neg_nonpos.mpr (by positivity))

theorem speed_limit (hm : 0 < μ) :
    ∃ c : ℝ, 1 ≤ c ∧ Tendsto f.u atTop (𝓝 c) :=
  ray_limit (f.speed_anti hm) f.ub

private theorem shifted (hm : 0 < μ) :
    MonotoneOn (fun s => f.u s - 2*μ/(1+s)) (Ici 0) ∧
    AntitoneOn (fun s => f.u s - (μ/36)/(1+s)) (Ici 0) := by
  constructor
  · apply increasing (fun s hs => shift_deriv (f.du s hs) (2*μ) hs)
    intro s hs
    have h := (f.curvature hm hs).1
    rw [neg_div] at h
    linarith
  · apply decreasing (fun s hs => shift_deriv (f.du s hs) (μ/36) hs)
    intro s hs
    have h := (f.curvature hm hs).2
    rw [neg_div] at h
    linarith

theorem launch_bounds (hm : 0 < μ) (ht : 0 ≤ t) :
    drift (3-2*μ) (2*μ) t ≤ f.x t ∧ f.x t ≤ drift (3-μ/36) (μ/36) t := by
  constructor
  · refine compare (fun _ hs => drift_deriv _ _ hs) f.dx (by simp [drift, f.x0]) ?_ ht
    intro s hs
    have h := (f.shifted hm).1 le_rfl hs hs
    simp only [f.u0, add_zero, div_one] at h
    linarith
  · refine compare f.dx (fun _ hs => drift_deriv _ _ hs) (by simp [drift, f.x0]) ?_ ht
    intro s hs
    have h := (f.shifted hm).2 le_rfl hs hs
    simp only [f.u0, add_zero, div_one] at h
    linarith

theorem limit_bounds (hm : 0 < μ) {c : ℝ} (hc : Tendsto f.u atTop (𝓝 c)) (ht : 0 ≤ t) :
    drift c (μ/36) t ≤ f.x t ∧ f.x t ≤ drift c (2*μ) t := by
  have top : Tendsto (fun s : ℝ => 1+s) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_id
  have lim (b : ℝ) : Tendsto (fun s => f.u s - b/(1+s)) atTop (𝓝 c) := by
    simpa using hc.sub ((tendsto_const_nhds (x := b)).div_atTop top)
  constructor
  · refine compare (fun _ hs => drift_deriv _ _ hs) f.dx (by simp [drift, f.x0]) ?_ ht
    intro s hs
    have h := le_of_tendsto (lim (μ/36)) ((eventually_ge_atTop s).mono
      fun _ hu => (f.shifted hm).2 hs (hs.trans hu) hu)
    linarith
  · refine compare f.dx (fun _ hs => drift_deriv _ _ hs) (by simp [drift, f.x0]) ?_ ht
    intro s hs
    have h := ge_of_tendsto (lim (2*μ)) ((eventually_ge_atTop s).mono
      fun _ hu => (f.shifted hm).1 hs (hs.trans hu) hu)
    linarith

/-- An entirely rational outer enclosure using only launch parameters.
Its width is explicit and grows with the horizon for fixed positive mass. -/
theorem rational_bounds (hm : 0 < μ) (ht : 0 ≤ t) :
    2 + 6*t - 4*μ*t^2/(1+t) ≤ f.base t ∧
    f.base t ≤ 2 + 6*t - μ*t^2/(36*(1+t)) := by
  rw [f.base_eq ht]
  obtain ⟨hl, hu⟩ := f.launch_bounds hm ht
  unfold drift at hl hu
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos
    (by positivity : 0 < 1+t)) hm.le
  have eq : t^2/(1+t) = t - (1-(1+t)⁻¹) := by field_simp; ring
  constructor
  · rw [mul_div_assoc, eq]
    linarith
  · have h' := mul_le_mul_of_nonneg_left (log_upper ht) hm.le
    rw [show μ*t^2/(36*(1+t)) = μ*(t^2/(2*(1+t)))/18 by field_simp; ring]
    linarith

end Flight
end ThreeBody.Escape
