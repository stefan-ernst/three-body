module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-56 / R14. Use a discounted quadratic form for a single date.
The displayed trial need not be an exact torus. -/
@[expose] public section
noncomputable section
namespace ThreeBody.DateMetric
open Real Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Feedback acts on the linear equation only. Its price on the
actual error is proportional to the monitored constraint error. -/
theorem feedback {A : E →L[ℝ] E} {G : E →L[ℝ] F} {U : F →L[ℝ] E}
    {e : ℝ → E} {t : ℝ} {b : E} {δ : ℝ}
    (de : HasDerivAt e (A (e t) + b) t) (hg : ‖G (e t)‖ ≤ δ) :
    ∃ r, HasDerivAt e ((A - U.comp G) (e t) + r) t ∧
      ‖r‖ ≤ ‖b‖ + ‖U‖ * δ := by
  refine ⟨b + U (G (e t)), ?_, ?_⟩
  · convert de using 1
    simp only [sub_apply, ContinuousLinearMap.comp_apply]
    abel
  exact (norm_add_le ..).trans (add_le_add le_rfl
    ((U.le_opNorm _).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg _))))

/-- The homogeneous derivative inequality leaves only the cross
term with the forcing. -/
theorem energy {P : ℝ → E →L[ℝ] E →L[ℝ] ℝ} {Q : E →L[ℝ] E →L[ℝ] ℝ}
    {e : ℝ → E} {t : ℝ} {B : E →L[ℝ] E} {b : E} {a : ℝ}
    (dp : HasDerivAt P Q t) (de : HasDerivAt e (B (e t) + b) t)
    (symm : ∀ u v, P t u v = P t v u)
    (form : ∀ u, Q u u + 2 * P t u (B u) ≤ a * P t u u - ‖u‖^2 / 2) :
    ∃ d, HasDerivAt (fun s => P s (e s) (e s)) d t ∧
      d ≤ a * P t (e t) (e t) + 2 * ‖P t‖ * ‖e t‖ * ‖b‖ := by
  refine ⟨_, (dp.clm_apply de).clm_apply de, ?_⟩
  have bound : P t (e t) b ≤ ‖P t‖ * ‖e t‖ * ‖b‖ := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    exact ((P t (e t)).le_opNorm b).trans
      (mul_le_mul_of_nonneg_right ((P t).le_opNorm _) (norm_nonneg _))
  simp only [map_add, add_apply]
  rw [symm b (e t), symm (B (e t)) (e t)]
  linarith [form (e t), sq_nonneg ‖e t‖]

/-- Pull a positive value at a later return back to the current phase.
Apply to the form evaluated on a homogeneous variation. -/
theorem backward {y : ℝ → ℝ} {s t a : ℝ} (hst : s ≤ t) (ht : 0 < y t)
    (rate : ∀ u, ∃ d, HasDerivAt y d u ∧ d ≤ a * y u) : 0 < y s := by
  let z := fun u => exp (-a*u) * y u
  have dz (u : ℝ) : ∃ v, HasDerivAt z v u ∧ v ≤ 0 := by
    obtain ⟨d, dy, hd⟩ := rate u
    refine ⟨_, (((hasDerivAt_id' u).const_mul (-a)).exp).mul dy, ?_⟩
    linarith [mul_le_mul_of_nonneg_left hd (exp_pos (-a*u)).le]
  have anti : Antitone z := antitone_of_deriv_nonpos
    (fun u => (dz u).choose_spec.1.differentiableAt)
    (fun u => (dz u).choose_spec.1.deriv.symm ▸ (dz u).choose_spec.2)
  exact pos_of_mul_pos_right ((mul_pos (exp_pos _) ht).trans_le (anti hst))
    (exp_pos _).le

/-- Evaluate at a unit eigenvector at a minimum over a period.
`b` is the component of the linear velocity in that direction. -/
theorem coercive {m b L a : ℝ} (hm : 0 < m) (hb : -L ≤ b)
    (ineq : 2 * m * b ≤ a*m - 1/2) : 1/2 ≤ (a+2*L)*m := by
  linarith [mul_le_mul_of_nonneg_left hb hm.le]

/-- For `a*T ≤ 1/2` the linear weight `1-a*t` suffices in the
finite-date calculation; no exponential is needed in the check. -/
theorem discounted {y : ℝ → ℝ} {T a D : ℝ}
    (ht : 0 ≤ T) (ha : 0 ≤ a) (hd : 0 ≤ D) (budget : a*T ≤ 1/2)
    (cy : ContinuousOn y (Icc 0 T)) (pos : ∀ t ∈ Icc 0 T, 0 ≤ y t)
    (rate : ∀ t ∈ Ioo 0 T, ∃ d, HasDerivAt y d t ∧ d ≤ a*y t+D) :
    y T ≤ 2*(y 0 + T*D) := by
  let z := fun t => (1-a*t)*y t - t*D
  have dz (t : ℝ) (h : t ∈ interior (Icc 0 T)) : ∃ v, HasDerivAt z v t ∧ v ≤ 0 := by
    rw [interior_Icc] at h
    obtain ⟨d,dy,bd⟩ := rate t h
    refine ⟨_, (((hasDerivAt_id' t).const_mul a).const_sub 1 |>.mul dy).sub
      ((hasDerivAt_id' t).mul_const D), ?_⟩
    have lo : 0 ≤ a*t := mul_nonneg ha h.1.le
    have hi : 0 ≤ 1-a*t := by linarith [mul_le_mul_of_nonneg_left h.2.le ha]
    have nn := pos t (Ioo_subset_Icc_self h)
    linarith [mul_le_mul_of_nonneg_left bd hi,
      mul_nonneg lo (add_nonneg (mul_nonneg ha nn) hd)]
  have anti : AntitoneOn z (Icc 0 T) := antitoneOn_of_deriv_nonpos (convex_Icc ..)
    (by unfold z; fun_prop)
    (fun t h => (dz t h).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun t h => (dz t h).choose_spec.1.deriv.symm ▸ (dz t h).choose_spec.2)
  have endpt := anti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  unfold z at endpt
  linarith [mul_le_mul_of_nonneg_right budget (pos T (right_mem_Icc.mpr ht))]

omit [NormedSpace ℝ E] in
/-- No first exit from the ordinary tube, given the energy and its
derivative bounds up to that exit. -/
theorem verify {e : ℝ → E} {y : ℝ → ℝ} {T r a D c : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ D) (budget : a*T ≤ 1/2)
    (ce : ContinuousOn e (Icc 0 T)) (cy : ContinuousOn y (Icc 0 T))
    (init : ‖e 0‖ < r) (pos : ∀ t ∈ Icc 0 T, 0 ≤ y t)
    (lower : ∀ t ∈ Icc 0 T, c*‖e t‖^2 ≤ y t)
    (rate : ∀ t ∈ Ioo 0 T, ‖e t‖ < r → ∃ d, HasDerivAt y d t ∧ d ≤ a*y t+D)
    (test : 2*(y 0 + T*D) < c*r^2) :
    ∀ t ∈ Icc 0 T, ‖e t‖ < r := by
  intro t h
  by_contra! big
  let S := {s ∈ Icc 0 T | ‖e s‖ = r}
  have compact : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq ce.norm continuousOn_const) (fun _ hu => hu.1)
  have hit (v : ℝ) (hv : v ∈ Icc 0 T) (bad : r ≤ ‖e v‖) : ∃ w ∈ S, w ≤ v := by
    obtain ⟨w,hw,eq⟩ := intermediate_value_Icc hv.1
      (ce.norm.mono (Icc_subset_Icc_right hv.2)) (show r ∈ Icc _ _ from ⟨init.le,bad⟩)
    exact ⟨w,⟨Icc_subset_Icc_right hv.2 hw,eq⟩,hw.2⟩
  obtain ⟨w,hw,_⟩ := hit t h big
  obtain ⟨u,hu,first⟩ := compact.exists_isLeast ⟨w,hw⟩
  have sub : Icc 0 u ⊆ Icc 0 T := Icc_subset_Icc_right hu.1.2
  have up : y u ≤ 2*(y 0 + u*D) := by
    apply discounted hu.1.1 ha hd ((mul_le_mul_of_nonneg_left hu.1.2 ha).trans budget)
      (cy.mono sub) (fun v hv => pos v (sub hv))
    intro v hv
    refine rate v ⟨hv.1,hv.2.trans_le hu.1.2⟩ ?_
    by_contra! bad
    obtain ⟨s,hs,le⟩ := hit v (sub (Ioo_subset_Icc_self hv)) bad
    exact hv.2.not_ge ((first hs).trans le)
  have low := lower u hu.1
  rw [hu.2] at low
  linarith [mul_le_mul_of_nonneg_right hu.1.2 hd]

open scoped RealInnerProductSpace in
/-- The distance of the convex hull of the metric rows from zero
prices the coefficient budget exactly. `v` is its nearest point. -/
theorem budget_iff {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {rows : Set W} {v : W} {R : ℝ} (hr : 0 ≤ R)
    (hv : v ∈ convexHull ℝ rows)
    (least : ‖(0 : W) - v‖ = ⨅ w : convexHull ℝ rows, ‖(0 : W) - w‖) :
    (∃ p : W, ‖p‖ ≤ R ∧ ∀ x ∈ rows, 1 ≤ ⟪p, x⟫) ↔ 1 ≤ R * ‖v‖ := by
  constructor
  · rintro ⟨p,hp,hx⟩
    have cv : Convex ℝ {x : W | 1 ≤ ⟪p, x⟫} :=
      convex_halfSpace_ge (f := fun x => ⟪p, x⟫)
        ⟨inner_add_right p, fun a x => inner_smul_right p x a⟩ 1
    have h : 1 ≤ ⟪p, v⟫ := convexHull_min (fun x h => hx x h) cv hv
    exact (h.trans (real_inner_le_norm p v)).trans
      (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  · intro cost
    have hn : 0 < ‖v‖ := by
      by_contra! bad
      linarith [mul_nonpos_of_nonneg_of_nonpos hr bad]
    refine ⟨(R / ‖v‖) • v, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr hn.le), div_mul_cancel₀ _ hn.ne']
    intro x hx
    have h := (norm_eq_iInf_iff_real_inner_le_zero
      (convex_convexHull ℝ rows) hv).mp least x (subset_convexHull ℝ rows hx)
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
    rw [real_inner_smul_left]
    calc
      1 ≤ R * ‖v‖ := cost
      _ = R / ‖v‖ * ‖v‖ ^ 2 := by rw [sq, ← mul_assoc, div_mul_cancel₀ _ hn.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hr hn.le)

end ThreeBody.DateMetric
