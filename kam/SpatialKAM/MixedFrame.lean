module

public import SpatialKAM.MixedScale
import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.AsymptoticEntries.Projector
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Along the separated path, the second component of the lower
eigenvector still tends to zero after division by √t. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS.Mixed
open KAM.Planetary Real Filter Gram Asymptotics
open scoped Topology

def entry (t : ℝ) (i : Fin 2) := Axial.col (path t) 0 i

theorem right : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds

private theorem square_right : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using right.pow 2, ?_⟩
  filter_upwards [Gram.small] with t ht using sq_pos_of_pos ht.1

private theorem projection :
    Tendsto (fun t => p11cProjector unitPlanets ![t^2,1] 1 1 * t⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have h := (as_pi _ unit_valid).2.2.1.comp_tendsto square_right
  apply (h.mul (isBigO_refl (fun t : ℝ => t⁻¹) _)).trans_tendsto
  have hz : Tendsto (fun t : ℝ => t^4) (𝓝[>] 0) (𝓝 0) := by simpa using right.pow 4
  refine hz.congr' ?_
  filter_upwards [Gram.small] with t ht
  have he : (t^2) ^ (5/2 : ℝ) = t^5 := by
    rw [← rpow_natCast, ← rpow_mul ht.1.le, show (↑(2 : ℕ) : ℝ) * (5/2) = ↑(5 : ℕ) by norm_num,
      rpow_natCast]
  simp only [Function.comp_apply, he]
  have := ht.1
  field_simp

private theorem second : Tendsto (fun t => entry t 1 / √t) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have h := projection.sqrt
  rw [sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [Gram.small] with t ht
  have ha := ht.2.2
  rw [path_axes] at ha
  rw [Function.comp_apply, projector ha, ← pow_two, sqrt_mul (sq_nonneg _), sqrt_sq_eq_abs, sqrt_inv, abs_div,
    abs_of_nonneg (sqrt_nonneg _), div_eq_mul_inv, entry, Axial.col, path_axes]

private theorem first : Tendsto (fun t => entry t 0) (𝓝[>] 0) (𝓝 (-1)) := by
  have h := ((projection.mul right).const_sub 1).sqrt
  norm_num at h
  refine h.neg.congr' ?_
  filter_upwards [Gram.small, square_right.eventually (as_pi _ unit_valid).1] with t ht hpi
  have ha := ht.2.2
  rw [path_axes] at ha
  have he : p11cProjector unitPlanets ![t^2,1] 0 0 =
      1 - p11cProjector unitPlanets ![t^2,1] 1 1 := hpi.2.2.2
  have hn : p11cFrame unitPlanets ![t^2,1] 0 0 ≤ 0 := by
    simp only [p11cFrame, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (neg_nonpos.mpr (p11c_Q_off_pos _ unit_valid ha).le)
  rw [mul_assoc, inv_mul_cancel₀ ht.1.ne', mul_one, ← he, projector ha, ← pow_two,
    sqrt_sq_eq_abs, abs_of_nonpos hn, neg_neg, entry, Axial.col, path_axes]

theorem inner_frame : Tendsto (fun t => √t • scaled t (Axial.col (path t) 0))
    (𝓝[>] 0) (𝓝 (![-1,0] : Fast)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · refine first.congr' ?_
    filter_upwards [Gram.small] with t ht
    change entry t 0 = √t * (entry t 0 / √t)
    have := sqrt_pos.mpr ht.1
    field_simp
  · have h := right.mul second
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [Gram.small] with t ht
    change t * (entry t 1 / √t) = √t * entry t 1
    have := sqrt_pos.mpr ht.1
    field_simp
    rw [sq_sqrt ht.1.le, mul_comm]

theorem outer_frame : Tendsto (fun t => scaled t (Axial.col (path t) 1))
    (𝓝[>] 0) (𝓝 (![0,-1] : Fast)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · have h := second.neg
    rw [neg_zero] at h
    refine h.congr' (Eventually.of_forall fun t => ?_)
    simp [entry, scaled, Axial.col, p11cFrame, neg_div]
  · exact first

end SpatialKAM.RPS.Mixed
