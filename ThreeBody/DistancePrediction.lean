module

public import ThreeBody.Parabolic
public import ThreeBody.LinearPrediction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One collision-free launch defeats finite linear prediction of a distance,
its square and hence the Gram table. All limits below are in physical time. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Prediction
open Filter Topology

def increment (δ : ℝ) (f : ℝ → ℝ) (t : ℝ) := f (t+δ) - f t

variable {δ : ℝ} {f g : ℝ → ℝ}

theorem sample_diff (δ : ℝ) (f : ℝ → ℝ) :
    diff (sample δ f) = sample δ (increment δ f) := by
  funext k
  simp [diff, sample, increment, add_mul]

private theorem intermediate (hδ : 0 < δ) (d : ∀ t, HasDerivAt f (g t) t) :
    ∃ u : ℝ → ℝ, Tendsto u atTop atTop ∧ ∀ t, increment δ f t = g (u t) * δ := by
  have h (t : ℝ) := exists_hasDerivAt_eq_slope f g (lt_add_of_pos_right t hδ)
    (fun s _ => (d s).continuousAt.continuousWithinAt) (fun s _ => d s)
  choose u hu eq using h
  refine ⟨u, tendsto_atTop_mono (fun t => (hu t).1.le) tendsto_id, fun t => ?_⟩
  rw [eq, add_sub_cancel_left, div_mul_cancel₀ _ hδ.ne']
  rfl

theorem increment_zero (hδ : 0 < δ) (d : ∀ t, HasDerivAt f (g t) t)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto (increment δ f) atTop (𝓝 0) := by
  obtain ⟨u, hu, eq⟩ := intermediate hδ d
  have lim := (hg.comp hu).mul_const δ
  rw [zero_mul] at lim
  exact lim.congr fun t => (eq t).symm

theorem increment_top (hδ : 0 < δ) (d : ∀ t, HasDerivAt f (g t) t)
    (hg : Tendsto g atTop atTop) : Tendsto (increment δ f) atTop atTop := by
  obtain ⟨u, hu, eq⟩ := intermediate hδ d
  exact ((hg.comp hu).atTop_mul_const hδ).congr fun t => (eq t).symm

def SlowEscape (u : Signal) : Prop :=
  Tendsto u atTop atTop ∧ Tendsto (diff u) atTop (𝓝 0)

theorem slow_escape (hδ : 0 < δ) (hu : Tendsto f atTop atTop)
    (hd : Tendsto (increment δ f) atTop (𝓝 0)) : SlowEscape (sample δ f) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hδ
  refine ⟨hu.comp ht, ?_⟩
  rw [sample_diff]
  exact hd.comp ht

/-- Even the dimension, matrix, initial vector and readout may be chosen after
seeing the entire orbit. A fixed step only has to work on the indicated grid. -/
def Obstruction (f : ℝ → ℝ) : Prop :=
  (¬ FlowModel f) ∧ ∀ δ > 0, ¬ StepModel (sample δ f)

theorem obstruction_of_samples (h : ∀ δ > 0, ¬ FiniteShifts (sample δ f)) : Obstruction f :=
  ⟨fun model => h 1 one_pos (model.finite one_pos), fun δ hδ model => h δ hδ model.finite⟩

end ThreeBody.Prediction

namespace ThreeBody.Parabolic
open Filter Topology Prediction
variable {m : Body → ℝ} {δ : ℝ}

theorem anomaly_top (hm : ∀ i, 0 < m i) : Tendsto (anomaly m) atTop atTop :=
  clock.symm.tendsto_atTop.comp (tendsto_id.const_mul_atTop (scale_pos hm))

theorem side_top (hm : ∀ i, 0 < m i) : Tendsto (side m) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (anomaly_top hm))

-- r' = 2κs/(1+s²) tends to zero, although r itself is unbounded.
theorem distance_escape (hm : ∀ i, 0 < m i) (hδ : 0 < δ) :
    SlowEscape (sample δ (side m)) := by
  apply slow_escape hδ (side_top hm)
  apply increment_zero hδ (side_deriv m)
  have hp := scale_pos hm
  have hs := (anomaly_top hm).eventually (eventually_gt_atTop 0)
  refine tendsto_const_nhds.squeeze' (tendsto_const_nhds.div_atTop (anomaly_top hm)
    (a := 2 * scale m)) ?_ ?_
  · filter_upwards [hs] with t ht
    exact div_nonneg (by positivity) (side_pos m t).le
  · filter_upwards [hs] with t ht
    rw [div_le_div_iff₀ (side_pos m t) ht]
    unfold side
    nlinarith

-- (r²)' = 4κs grows without bound. The derivative of its forward
-- increment is 4κ times an increment of s, which vanishes since s' = κ/r.
theorem square_diff_escape (hm : ∀ i, 0 < m i) (hδ : 0 < δ) :
    SlowEscape (diff (sample δ (fun t => side m t ^ 2))) := by
  rw [sample_diff]
  apply slow_escape hδ
  · exact increment_top hδ (square_deriv m)
      ((anomaly_top hm).const_mul_atTop (mul_pos (by norm_num) (scale_pos hm)))
  · have hd (t : ℝ) : HasDerivAt (increment δ (fun u => side m u ^ 2))
        (4 * scale m * increment δ (anomaly m) t) t := by
      apply (((square_deriv m (t+δ)).comp_add_const t δ).fun_sub (square_deriv m t)).congr_deriv
      unfold increment
      ring
    apply increment_zero hδ hd
    have lim := increment_zero hδ (anomaly_deriv m) (tendsto_const_nhds.div_atTop (side_top hm))
    simpa using lim.const_mul (4 * scale m)

theorem distance_samples (hm : ∀ i, 0 < m i) (hδ : 0 < δ) :
    ¬ FiniteShifts (sample δ (side m)) := by
  obtain ⟨hu, hd⟩ := distance_escape hm hδ
  exact no_finite_shifts hu hd

theorem square_samples (hm : ∀ i, 0 < m i) (hδ : 0 < δ) :
    ¬ FiniteShifts (sample δ (fun t => side m t ^ 2)) := by
  obtain ⟨hu, hd⟩ := square_diff_escape hm hδ
  exact fun model => no_finite_shifts hu hd model.difference

theorem gram_entry (m : Body → ℝ) (t : ℝ) :
    table (position m t) (velocity m t) 0 0 = side m t ^ 2 := by
  rw [← edge m t (show (0 : Body) ≠ 1 by decide), ← edge_length, length_sq]
  rfl

/-- One and the same global orbit works for every sampling interval, with
arbitrary fixed positive masses. The final output is entry (0,0) of the
relative Gram table, so predicting the entire table would also be impossible. -/
theorem no_linear_distances (hm : ∀ i, 0 < m i) :
    ∃ x w, Solves m Set.univ x w ∧
      Obstruction (radius x) ∧ Obstruction (fun t => radius x t ^ 2) ∧
      Obstruction (fun t => table (x t) (w t) 0 0) := by
  refine ⟨position m, velocity m, solves hm, ?_⟩
  have hr : radius (position m) = side m := funext fun t => edge m t (by decide)
  simp only [hr, gram_entry]
  have hs := obstruction_of_samples (fun _ => square_samples hm)
  exact ⟨obstruction_of_samples (fun _ => distance_samples hm), hs, hs⟩

end ThreeBody.Parabolic
