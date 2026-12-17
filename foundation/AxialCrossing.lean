module

public import AxialSystem
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-52: persistent crossings of the base plane by Sturm comparison. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.Axial
open Real Set

variable {b : ℝ} {r v z w d : ℝ → ℝ} (h : Reduced b r v z w d)
  (box : ∀ t, 9/10 ≤ d t ∧ d t ≤ 11/10)
include h box

private theorem frequency (t : ℝ) : 1 ≤ 2/(d t)^3 ∧ 2/(d t)^3 ≤ 3 := by
  have hp := pow_pos (h.side t) 3
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · linarith [pow_le_pow_left₀ (h.side t).le (box t).2 3]
  · linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/10) (box t).1 3]

/-- Test against the positive half-wave of `sin (t-T)`. -/
theorem Reduced.crossing (T : ℝ) : ∃ s ∈ Icc T (T+π), z s = 0 := by
  by_contra! hn
  have ht : T ≤ T+π := le_add_of_nonneg_right pi_pos.le
  have nz := hn T (left_mem_Icc.mpr ht)
  have sign : ∀ t ∈ Icc T (T+π), 0 < z T*z t := by
    intro t tmem
    by_contra! neg
    have cz : Continuous z := continuous_iff_continuousAt.mpr fun x => (h.hz x).continuousAt
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc' tmem.1 (cz.const_mul (z T)).continuousOn
      (show (0:ℝ) ∈ Icc (z T*z t) (z T*z T) from ⟨neg,mul_self_nonneg _⟩)
    exact hn s ⟨hs.1,hs.2.trans tmem.2⟩ ((mul_eq_zero.mp he).resolve_left nz)
  let W := fun t => z T*(w t*sin (t-T) - z t*cos (t-T))
  have rate (t : ℝ) : HasDerivAt W ((1-2/(d t)^3)*(z T*z t)*sin (t-T)) t := by
    have dt := (hasDerivAt_id' t).sub_const T
    convert (((h.hw t).mul dt.sin).sub ((h.hz t).mul dt.cos)).const_mul (z T) using 1
    ring
  have anti : AntitoneOn W (Icc T (T+π)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc ..)
      (fun t _ => (rate t).continuousAt.continuousWithinAt)
      (fun t _ => (rate t).differentiableAt.differentiableWithinAt) ?_
    intro t mem
    have tm := interior_subset mem
    rw [(rate t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (frequency h box t).1) (sign t tm).le)
      (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr tm.1) (by linarith [tm.2]))
  have e := anti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp [W] at e
  nlinarith [sign _ (right_mem_Icc.mpr ht)]

theorem Reduced.persistence (hb : 0 < b) :
    ∀ T ≥ 0, ∃ s u, T ≤ s ∧ T ≤ u ∧ z s = 0 ∧ z u ≠ 0 := by
  let E := fun t => (z t^2+w t^2)*exp (2*t)
  have rate (t : ℝ) : HasDerivAt E (((3-2/(d t)^3)*(z t^2+w t^2) +
      (2/(d t)^3-1)*(z t-w t)^2)*exp (2*t)) t := by
    convert (((h.hz t).pow 2).add ((h.hw t).pow 2)).mul
      ((hasDerivAt_id' t).const_mul 2).exp using 1
    norm_num
    ring
  have mono : Monotone E := by
    refine monotone_of_hasDerivAt_nonneg rate (fun t => ?_)
    obtain ⟨lo,hi⟩ := frequency h box t
    exact mul_nonneg (add_nonneg
      (mul_nonneg (sub_nonneg.mpr hi) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (mul_nonneg (sub_nonneg.mpr lo) (sq_nonneg _))) (exp_pos _).le
  intro T hT
  obtain ⟨s,hs,zero⟩ := h.crossing box T
  suffices ∃ u ≥ T, z u ≠ 0 by
    obtain ⟨u,hu,ne⟩ := this
    exact ⟨s,u,hs.1,hu,zero,ne⟩
  by_contra! flat
  have lt : T < T+1 := by linarith
  have ww : w (T+1) = 0 := (h.hz _).unique ((hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds lt) fun t ht => flat t (le_of_lt ht)))
  have e := mono (hT.trans lt.le)
  simp [E, h.z0, h.w0, flat _ lt.le, ww] at e
  exact hb.ne' e

end ThreeBody.Foundation.Axial
