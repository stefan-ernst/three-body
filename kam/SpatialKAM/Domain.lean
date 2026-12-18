module

public import SpatialKAM.RPS
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A longitude-uniform domain for the unnormalized chart. The two orbital
planes may differ: compare radii, not planar interplanetary distances. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS
open ThreeBody KAM.Planetary KAM.Kepler Set

theorem up_dot (z : Vec 2) : dot (up z) (up z) = planeSq z := by
  simp [dot, ThreeBody.up, Fin.sum_univ_three, planeSq_fin2, pow_two]

theorem up_length (z : Vec 2) : length3 (up z) = planeLength z := by
  rw [length3, up_dot]; rfl

theorem regular.metrics {x : Flat} (h : regular x) :
    length3 (mount x 0 0) = planeLength x.1.1.1 ∧
    length3 (mount x 0 1) = planeLength x.1.2.1 ∧
    dot (mount x 1 0) (mount x 1 0) = planeSq x.1.1.2 ∧
    dot (mount x 1 1) (mount x 1 1) = planeSq x.1.2.2 := by
  unfold regular at h
  simp only [mount, pack, pairUp, Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply,
    common, tilt, neg_one_mul, one_mul, neg_div,
    transverse_comm (momentum x.1.1) (momentum x.1.2), h.passive.length,
    h.first.length, h.second.length, h.passive.inner, h.first.inner, h.second.inner,
    up_dot, up_length, and_self]

private theorem radius_bounds {w : Phase 2} (hw : w ∈ poincareDom) :
    let r := planeLength (poincare 1 1 w).1
    0 < r ∧ (w.2 0 - poincareGamma w) ^ 2 ≤ 2 * r ∧ r ≤ 2 * w.2 0 ^ 2 := by
  let z := poincare 1 1 w
  let r := planeLength z.1
  have he := poincare_elements one_pos one_pos hw
  have hr : 0 < r := he.1.1
  have hI : 0 < w.2 0 := hw.1
  have hv : 0 ≤ planeSq z.2 := by rw [← up_dot]; exact dot_nonneg _
  have hE : planeSq z.2 / 2 - 1 / r = -1 / (2 * w.2 0 ^ 2) := by
    simpa only [energyMK, one_pow, mul_one] using he.2.1
  have hn : planeSq z.2 / 2 - 1 / r < 0 := hE.trans_lt (by
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity))
  refine ⟨hr, ?_, ?_⟩
  · have hg : momentum z ^ 2 ≤ r ^ 2 * planeSq z.2 := by
      have hc := gram (up z.1) (up z.2)
      rw [cross_up z, up_dot, up_dot] at hc
      have hvv (a : ℝ) : dot (vertical a) (vertical a) = a ^ 2 := by
        simp [dot, vertical, Fin.sum_univ_three, pow_two]
      rw [hvv] at hc
      rw [show r = planeLength z.1 from rfl, planeLength_sq, hc]
      exact sub_le_self _ (sq_nonneg _)
    rw [← momentum_eq hw]
    refine hg.trans ?_
    have hh : r * planeSq z.2 < 2 := by
      have := (lt_div_iff₀ hr).mp (sub_neg.mp hn)
      linarith
    nlinarith [mul_lt_mul_of_pos_left hh hr]
  · have hi : 1 / (2 * w.2 0 ^ 2) ≤ 1 / r := by rw [neg_div] at hE; linarith
    exact (one_div_le_one_div (by positivity) hr).mp hi

def Apart (z : Canonical) := ∀ i j : Body, i ≠ j →
  0 < separation (sunFrame (z 0) i) (sunFrame (z 0) j)

private theorem apart_of_lt {z : Canonical} (ha : 0 < length3 (z 0 0))
    (hb : length3 (z 0 0) < length3 (z 0 1)) : Apart z := by
  have h0 : length3 0 = 0 := by simp [length3, dot]
  intro i j hij
  have hn : length3 (sunFrame (z 0) i) ≠ length3 (sunFrame (z 0) j) := by
    fin_cases i <;> fin_cases j <;> simp [sunFrame, h0] at hij ⊢ <;> linarith
  obtain ⟨k, hk⟩ := Function.ne_iff.mp (mt (congrArg length3) hn)
  exact Real.sqrt_pos.mpr (Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨k, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hk.symm)⟩)

structure Window (l u : Fast) (R : ℝ) : Prop where
  width : ∀ i, l i < u i
  radius : 0 < R
  small : R ^ 2 < l 0
  gap : 4 * u 0 < l 1

namespace Window
variable {l u : Fast} {R : ℝ} (h : Window l u R)

private theorem bounds {z : Active} (hz : z ∈ closure (tube (box l u) R)) :
    (∀ i, l i ≤ fast (b := 3) z.2 i ∧ fast (b := 3) z.2 i ≤ u i) ∧
    ∀ j, slow (a := 2) z.2 j ^ 2 + slow (a := 2) z.1 j ^ 2 ≤ R ^ 2 := by
  constructor
  · intro i
    exact closure_minimal (s := tube (box l u) R)
      (t := {x : Active | fast (b := 3) x.2 i ∈ Icc (l i) (u i)})
      (fun x hx => Ioo_subset_Icc_self (hx.1 i trivial))
      (isClosed_Icc.preimage (by unfold fast; fun_prop)) hz
  · intro j
    exact closure_minimal (s := tube (box l u) R) (t := {x : Active |
        slow (a := 2) x.2 j ^ 2 + slow (a := 2) x.1 j ^ 2 ≤ R ^ 2})
      (fun x hx => (hx.2 j).le) (isClosed_le (by unfold slow; fun_prop) continuous_const) hz

include h

theorem positive (i : Fin 2) : 0 < l i := by
  fin_cases i <;> simp <;> linarith [h.small, sq_nonneg R, h.width 0, h.gap]

theorem safe {z : Active} (hz : z ∈ closure (tube (box l u) R))
    {v : Node} (hv : sq v ≤ R ^ 2) : admissible (z, v) ∧ Apart (raw (z, v)) := by
  obtain ⟨hI, hs⟩ := bounds hz
  let w := split (z, v)
  have h0 : l 0 ≤ w.1.1.2 0 ∧ w.1.1.2 0 ≤ u 0 := hI 0
  have h1 : l 1 ≤ w.1.2.2 0 := (hI 1).1
  have ha : 2 * poincareGamma w.1.1 ≤ R ^ 2 := by
    unfold poincareGamma
    have : w.1.1.2 1 ^ 2 + w.1.1.1 1 ^ 2 ≤ R ^ 2 := hs 0
    linarith
  have hb : 2 * poincareGamma w.1.2 ≤ R ^ 2 := by
    unfold poincareGamma
    have : w.1.2.2 1 ^ 2 + w.1.2.1 1 ^ 2 ≤ R ^ 2 := hs 1
    linarith
  have hu : 2 * action w.2.1 ≤ R ^ 2 := by
    unfold action sq
    have : w.2.1.2 ^ 2 + w.2.1.1 ^ 2 ≤ R ^ 2 := hs 2
    linarith
  have hh : 2 * action w.2.2 ≤ R ^ 2 := by
    change 2 * (sq v / 2) ≤ _; linarith
  have hr := h.small
  have hg := h.gap
  have hp := h.positive 0
  have hw := h.width 0
  have hA : w.1.1 ∈ poincareDom := ⟨hp.trans_le h0.1, by linarith⟩
  have hB : w.1.2 ∈ poincareDom := ⟨(h.positive 1).trans_le h1, by linarith⟩
  have hm : regular (planes w) := by
    simp only [regular, planes, momentum_eq hA, momentum_eq hB]
    constructor <;> linarith
  refine ⟨⟨hA, hB, hm⟩, apart_of_lt ?_ ?_⟩
  · exact hm.metrics.1.symm ▸ (radius_bounds hA).1
  · change length3 (mount (planes w) 0 0) < length3 (mount (planes w) 0 1)
    rw [hm.metrics.1, hm.metrics.2.1]
    have hgap : 2 * w.1.1.2 0 < w.1.2.2 0 - poincareGamma w.1.2 := by linarith
    have hsq := pow_lt_pow_left₀ hgap (by linarith) (by decide : (2 : ℕ) ≠ 0)
    apply lt_of_le_of_lt (radius_bounds hA).2.2
    apply lt_of_lt_of_le _ (div_le_iff₀' (by norm_num : (0 : ℝ) < 2) |>.mpr
      (radius_bounds hB).2.1)
    linarith

end Window
end SpatialKAM.RPS
