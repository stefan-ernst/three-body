module

public import SpatialKAM.VerticalKernel
import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.Asymptotics
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The pure inclination coefficient and its normalized limit for the
actual Newtonian mean. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS.Vertical
open KAM.Planetary Real Filter Set Asymptotics
open scoped Topology

private theorem average {t s : ℝ} (ht : 0 < t) (ht' : t < 1/4) (hs : |s| < 1) :
    Ray.coeff (Gram.path t) axis s =
      t * (1+t) / 4 * p11cLaplace (3/2) 1 (t^2) +
      s^2 * (t^2 * mean t s - t / 16 * p11cLaplace (3/2) 1 (t^2)) := by
  have hb : t^2 < 1 := by nlinarith
  have hc : Continuous (fun φ : Fast => circleKernel (t^2) 1 (1,0) (φ 0) (φ 1)) := by
    unfold circleKernel project SecularForm.cvec
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero]
    refine (by fun_prop : Continuous (fun φ : Fast => cos (φ 0) * cos (φ 1))).mul ?_
    exact ((((SecularForm.continuous_sep2 (t^2) 1).comp
      ((continuous_apply 0).sub (continuous_apply 1))).sqrt.pow 3).inv₀
      fun _ => pow_ne_zero _ (sqrt_pos.mpr (SecularForm.sep2_pos (by positivity) hb _)).ne')
  have hk : Continuous (kernel t s) := continuous_iff_continuousAt.mpr fun φ =>
    (smooth (by rwa [abs_of_pos ht] : |t| < 1/4) hs φ).continuousAt.comp
      (f := fun ψ : Fast => ((t,s),ψ)) (continuousAt_const.prodMk continuousAt_id)
  unfold Ray.coeff
  rw [funext (quotient ht ht' hs)]
  rw [SecularForm.avg_add
    (f := fun φ : Fast => t * factor t s * circleKernel (t^2) 1 (1,0) (φ 0) (φ 1))
    (g := fun φ => s^2 * (t^2 * kernel t s φ))
    (continuous_const.mul hc |>.continuousOn.integrableOn_compact SecularForm.isCompact_cell)
    (continuous_const.mul (continuous_const.mul hk)),
    SecularForm.avg_const_mul, SecularForm.avg_const_mul, SecularForm.avg_const_mul,
    circle_average (sq_pos_of_pos ht) hb, p11c_laplace_eq_laplace_def]
  norm_num [factor, mean, action, sq]
  ring

def coefficient (t : ℝ) := iteratedDeriv 2 (Ray.coeff (Gram.path t) axis) 0 / 2

theorem formula {t : ℝ} (ht : 0 < t) (ht' : t < 1/4) :
    coefficient t = t^2 * mean t 0 - t / 16 * p11cLaplace (3/2) 1 (t^2) := by
  let f := fun s => t^2 * mean t s - t / 16 * p11cLaplace (3/2) 1 (t^2)
  have hm : ContDiffAt ℝ 2 (mean t) 0 :=
    (smooth_mean (by rwa [abs_of_pos ht] : |t| < 1/4) (by norm_num : |(0 : ℝ)| < 1)).comp
      (f := fun s : ℝ => (t,s)) 0 (contDiffAt_const.prodMk contDiffAt_id)
  have hf : ContDiffAt ℝ 2 f 0 := (contDiffAt_const.mul hm).sub contDiffAt_const
  have he : Ray.coeff (Gram.path t) axis =ᶠ[𝓝 0] fun s =>
      t * (1+t) / 4 * p11cLaplace (3/2) 1 (t^2) + s^2 * f s := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos] with s hs
    exact average ht ht' (abs_lt.mpr hs)
  rw [coefficient, he.iteratedDeriv_eq, iteratedDeriv_const_add (by decide : 0 < 2),
    iteratedDeriv_fun_mul (by fun_prop : ContDiffAt ℝ 2 (fun x : ℝ => x^2) 0) hf]
  norm_num [Finset.sum_range_succ, Nat.descFactorial, Nat.choose, f]

private theorem first_harmonic :
    Tendsto (fun t : ℝ => p11cLaplace (3/2) 1 (t^2) * t⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hsq : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.pow 2, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t h using sq_pos_of_pos h
  apply ((p11cAe_b1_lead.comp_tendsto hsq).mul (isBigO_refl (fun t : ℝ => t⁻¹) _)).trans_tendsto
  refine ht.congr' ?_
  filter_upwards [Gram.small] with t h
  simp only [Function.comp_apply, rpow_one]
  have := h.1
  field_simp

theorem limit : Tendsto (fun t => 8 * coefficient t / t^2) (𝓝[>] 0) (𝓝 (-3/4)) := by
  have hc : ContinuousAt (fun t => mean t 0) 0 :=
    (smooth_mean (by norm_num : |(0 : ℝ)| < 1/4) (by norm_num : |(0 : ℝ)| < 1)).continuousAt.comp
      (f := fun t : ℝ => (t,0)) (continuousAt_id.prodMk continuousAt_const)
  have h := ((hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul 8).sub
    (first_harmonic.div_const 2)
  simp only [mean_zero] at h
  norm_num at h ⊢
  refine h.congr' ?_
  filter_upwards [Gram.small] with t ht
  have hp := ht.1
  rw [formula hp (by linarith [ht.2.1])]
  field_simp
  ring

theorem last {d : Fast → Gram.Tilt}
    (he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z,
      iteratedDeriv 2 (Ray.coeff (Gram.path t) (rotated (Gram.path t) z)) 0 / 2 =
        Gram.inclination (d (Gram.path t)) z) :
    Tendsto (fun t => Gram.lastColumn (d (Gram.path t)) 2 / t^2) (𝓝[>] 0) (𝓝 (-3/4)) := by
  refine limit.congr' ?_
  filter_upwards [he] with t ht
  have hh := ht axis
  rw [rotated_axis] at hh
  rw [coefficient, hh]
  simp [Gram.lastColumn, Gram.inclination, Modes.dot, axis]

end SpatialKAM.RPS.Vertical

namespace SpatialKAM.RPS
open Gram Filter MeasureTheory Set
open scoped Topology

/-- Only the eccentricity–inclination entries need asymptotic estimates. -/
theorem five_tori_of_mixed {d : Fast → Gram.Tilt}
    (ha : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, AnalyticAt ℝ (fun J => d J i) (path t))
    (hex : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ I in 𝓝 (path t), ∀ z,
      iteratedDeriv 2 (Ray.coeff I (rotated I z)) 0 / 2 = inclination (d I) z)
    (hi : Tendsto (fun t => lastColumn (d (path t)) 0 / t^2) (𝓝[>] 0) (𝓝 3))
    (ho : Tendsto (fun t => lastColumn (d (path t)) 1 / t^3) (𝓝[>] 0) (𝓝 (9/4)))
    {cap : ℝ} (hc : 0 < cap) :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) < cap ∧ ∃ S : Set Relative, MeasurableSet S ∧
      0 < volume S ∧ ∀ x ∈ S, ∃ w K, Physical q w K ∧ x ∈ range K ∧ range K ⊆ S := by
  have h : Gram.Limits d := ⟨hi, ho, Vertical.last (hex.mono fun _ he => he.self_of_nhds)⟩
  obtain ⟨A⟩ := h.realization ha hex
  exact A.five_tori hc

end SpatialKAM.RPS
