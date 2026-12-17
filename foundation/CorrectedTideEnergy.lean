module

public import Survivor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The cancellation in `Scattering.corrected_rate`, with finite budgets
starting at the supplied state. This part needs no normalized launch box. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.Survivor.Cubic
open Space Space.Tidal Space.Tidal.Scattering Space.Burrau Space.Flyout Set
open scoped RealInnerProductSpace
variable {M : Masses} {b : Bounds M} {Q V : Triple3} {f : ℝ → Triple3} {t : ℝ}

def outerCap (b : Bounds M) (Q V : Triple3) :=
  ‖Flyout.offset M V‖ + M.G*M.total/(b.v*b.gap Q)

def strength (b : Bounds M) :=
  M.G*M.m₁ * (b.w*b.L)^2 * ((right M)⁻¹ + (left M)⁻¹)

def allowance (b : Bounds M) (Q V : Triple3) :=
  strength b * (2 + 3*outerCap b Q V/(2*b.v)) / b.gap Q^3

theorem strength_pos (b : Bounds M) : 0 < strength b := by
  have := b.weight
  have := b.length
  have := M.grav
  have := M.h₁
  have := left_pos M
  have := right_pos M
  unfold strength
  positivity

theorem gap_le (h : b.Arc f 0 t) : b.gap (f 0) ≤ b.gap (f t) := by
  linarith only [h.growth,mul_nonneg b.pace.le h.time]

/-- Integrate the full outer acceleration, not just its radial projection. -/
theorem outer (h : b.Arc f 0 t) :
    ‖Flyout.offset M (deriv f t)‖ ≤ outerCap b (f 0) (deriv f 0) := by
  let W := fun s => Flyout.offset M (deriv f s)
  let A := M.G*M.total
  let tail := fun s => A/(b.v*b.gap (f s))
  have hv := b.pace
  have ha : 0 < A := mul_pos M.grav M.total_pos
  have d : ‖W t-W 0‖ ≤ tail 0-tail t := by
    apply displacement h.time
    intro s hs
    have z := h.zone s hs
    have hg := z.outer
    let v := Flyout.speed M (f s) (deriv f s)
    refine ⟨_, -(A*v/(b.v*b.gap (f s)^2)), Flyout.offset_deriv M (h.force s hs), ?_, ?_⟩
    · convert! (hasDerivAt_const s A).div
        ((b.gap_rate z (h.velocity s hs)).const_mul b.v) (by dsimp; positivity) using 1
      dsimp [v]
      field_simp
      ring
    · refine z.force.trans ?_
      rw [neg_neg]
      change A/b.gap (f s)^2 ≤ _
      field_simp
      exact (h.restrict hs).rapid.le
  have n : 0 ≤ tail t := div_nonneg ha.le
    (mul_pos hv (h.zone t (right_mem_Icc.mpr h.time)).outer).le
  change ‖W t‖ ≤ ‖W 0‖ + tail 0
  linarith only [n,(norm_sub_norm_le (W t) (W 0)).trans d]

theorem potential_le (h : b.Zone Q) :
    |M.G*M.m₁ * potential M Q| ≤ strength b/b.gap Q^3 := by
  have hl := left_pos M
  have hr := right_pos M
  have ha := mul_pos M.grav M.h₁
  rw [abs_mul,abs_of_pos ha,potential]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le ..) ha.le)
  rw [abs_div,abs_div,abs_of_pos hl,abs_of_pos hr,← Real.norm_eq_abs,← Real.norm_eq_abs
    (remValue M Q (left M))]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_right (remValue_bound h (mass_left b)) hr.le)
    (div_le_div_of_nonneg_right (remValue_bound h (mass_right b)) hl.le)) ha.le)
  unfold strength
  exact le_of_eq (by ring)

theorem recoil_le (h : b.Zone Q) :
    M.G*M.m₁ * ‖recoil M Q‖ ≤ 3*strength b/b.gap Q^4 := by
  have hl := left_pos M
  have hr := right_pos M
  have ha := mul_pos M.grav M.h₁
  unfold recoil
  apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le ..) ha.le)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,
    Real.norm_of_nonneg (inv_pos.mpr hl).le]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (remForce_bound h (mass_left b)) (inv_pos.mpr hr).le)
    (mul_le_mul_of_nonneg_left (remForce_bound h (mass_right b)) (inv_pos.mpr hl).le)) ha.le)
  unfold strength
  exact le_of_eq (by ring)

/-- Spend one inverse power at launch to reuse the cubic transfer lemma. -/
theorem corrected_change (h : b.Arc f 0 t) :
    |corrected M (f t) (deriv f t) - corrected M (f 0) (deriv f 0)| ≤
      b.tail (3*strength b*outerCap b (f 0) (deriv f 0)/b.gap (f 0)) (f 0) := by
  let U := outerCap b (f 0) (deriv f 0)
  have hu : 0 ≤ U := (norm_nonneg _).trans (outer (h.restrict (left_mem_Icc.mpr h.time)))
  have hd := h.initial.clear
  have hc := strength_pos b
  have ha : 0 ≤ 3*strength b*U/b.gap (f 0) := by positivity
  rw [← Real.norm_eq_abs]
  refine (h.transfer (m:=fun s => corrected M (f s) (deriv f s)) ha ?_).trans
    (sub_le_self _ (b.cost_nonneg ha _))
  intro s hs
  have z := h.zone s hs
  have a := h.restrict hs
  have hg := z.outer
  have hm := mul_pos M.grav M.h₁
  refine ⟨_,corrected_rate z (h.velocity s hs) (h.force s hs),?_⟩
  rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos hm]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..) hm.le)
  rw [mul_left_comm]
  apply le_trans (mul_le_mul (outer a) (recoil_le z) (by positivity) hu)
  change U * _ ≤ _
  field_simp
  exact mul_le_mul_of_nonneg_left (gap_le a) hu

theorem energy (h : b.Arc f 0 t) :
    |specific M (f t) (deriv f t) - specific M (f 0) (deriv f 0)| ≤
      allowance b (f 0) (deriv f 0) := by
  have hd := h.initial.clear
  have hv := b.pace
  have hp := potential_le h.initial.zone
  have hq := (potential_le (h.zone t (right_mem_Icc.mpr h.time))).trans
    (div_le_div_of_nonneg_left (strength_pos b).le (pow_pos hd 3)
      (pow_le_pow_left₀ hd.le (gap_le h) 3))
  have he := corrected_change h
  have eq : allowance b (f 0) (deriv f 0) =
      2*(strength b/b.gap (f 0)^3) +
        b.tail (3*strength b*outerCap b (f 0) (deriv f 0)/b.gap (f 0)) (f 0) := by
    unfold allowance Bounds.tail
    field_simp
  rw [eq]
  unfold corrected at he
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hp,abs_le.mp hq,abs_le.mp he]

end ThreeBody.Foundation.Survivor.Cubic
