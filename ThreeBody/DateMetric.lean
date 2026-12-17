module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus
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

private theorem pull {y : ℝ → ℝ} {s t a : ℝ} (hst : s ≤ t)
    (rate : ∀ u ≤ t, ∃ d, HasDerivAt y d u ∧ d ≤ a * y u) :
    exp (-a*t) * y t ≤ exp (-a*s) * y s := by
  let z := fun u => exp (-a*u) * y u
  have dz (u : ℝ) (hu : u ∈ Iic t) : ∃ v, HasDerivAt z v u ∧ v ≤ 0 := by
    obtain ⟨d, dy, hd⟩ := rate u hu
    refine ⟨_, (((hasDerivAt_id' u).const_mul (-a)).exp).mul dy, ?_⟩
    linarith [mul_le_mul_of_nonneg_left hd (exp_pos (-a*u)).le]
  have anti : AntitoneOn z (Iic t) := antitoneOn_of_deriv_nonpos (convex_Iic _)
    (fun u hu => (dz u hu).choose_spec.1.continuousAt.continuousWithinAt)
    (fun u hu => (dz u (interior_subset hu)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun u hu => by
      obtain ⟨v,dv,hv⟩ := dz u (interior_subset hu)
      exact dv.deriv.trans_le hv)
  exact anti hst le_rfl hst

/-- Pull a positive value at a later return back to the current phase.
Apply to the form evaluated on a homogeneous variation. -/
theorem backward {y : ℝ → ℝ} {s t a : ℝ} (hst : s ≤ t) (ht : 0 < y t)
    (rate : ∀ u, ∃ d, HasDerivAt y d u ∧ d ≤ a * y u) : 0 < y s :=
  pos_of_mul_pos_right ((mul_pos (exp_pos _) ht).trans_le
    (pull hst (fun u _ => rate u))) (exp_pos _).le

/-- The derivative deficit forces a quantitative lower bound from
unbounded returns to nonnegative energy. No minimum is required. -/
theorem return_bound {y n : ℝ → ℝ} {a J : ℝ} (hd : 0 ≤ a + 2*J)
    (nn : ∀ t, 0 ≤ n t) (returns : ∀ s, ∃ t > s, 0 ≤ y t)
    (rate : ∀ t, ∃ v w, HasDerivAt y v t ∧ HasDerivAt n w t ∧
      v ≤ a*y t - n t/2 ∧ -2*J*n t ≤ w) (s : ℝ) :
    n s ≤ 2*(a+2*J)*y s := by
  have pos (u : ℝ) : 0 ≤ y u := by
    obtain ⟨t,ht,hy⟩ := returns u
    have h : exp (-a*t)*y t ≤ exp (-a*u)*y u := by
      apply pull ht.le
      intro r _
      obtain ⟨v,_,dv,_,hv,_⟩ := rate r
      exact ⟨v,dv,by linarith [nn r]⟩
    exact nonneg_of_mul_nonneg_right ((mul_nonneg (exp_pos _).le hy).trans h) (exp_pos _)
  let D := fun t => 2*(a+2*J)*y t - n t
  by_contra! bad
  have neg : 0 < -D s := neg_pos.mpr (sub_neg.mpr bad)
  obtain ⟨T,hT,hret⟩ := returns (s + 2*y s / (-D s))
  have hs : s ≤ T := (le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (by norm_num) (pos s)) neg.le)).trans hT.le
  let z := fun t => 2*y t + (T-t)*D t
  have hz : exp (-a*T)*z T ≤ exp (-a*s)*z s := by
    apply pull hs
    intro t ht
    obtain ⟨v,w,dv,dw,hv,hw⟩ := rate t
    have dd : HasDerivAt D (2*(a+2*J)*v - w) t := (dv.const_mul _).sub dw
    have bd : 2*(a+2*J)*v - w ≤ a*D t := by
      unfold D
      linarith [mul_le_mul_of_nonneg_left hv hd]
    refine ⟨_, (dv.const_mul 2).add (((hasDerivAt_id' t).const_sub T).mul dd), ?_⟩
    have h := mul_le_mul_of_nonneg_left bd (sub_nonneg.mpr ht)
    unfold z
    unfold D at h ⊢
    linarith [mul_nonneg hd (pos t)]
  have endpt : 0 ≤ z T := by simpa [z] using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hret
  have start := nonneg_of_mul_nonneg_right ((mul_nonneg (exp_pos _).le endpt).trans hz)
    (exp_pos _)
  have gap := (div_lt_iff₀ neg).mp (show 2*y s / (-D s) < T-s by linarith)
  unfold z at start
  linarith

open scoped RealInnerProductSpace in
/-- The trial metric need only be semidefinite at the returning phase.
The solution premise is discharged by PaperLib's linear propagator. -/
theorem periodic_lower {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {B : ℝ → V →L[ℝ] V} {a J τ : ℝ}
    (hd : 0 ≤ a+2*J) (hb : ∀ t, ‖B t‖ ≤ J)
    (hp : 0 < τ) (per : Function.Periodic P τ) (init : ∀ x, 0 ≤ P 0 x x)
    (symm : ∀ t x y, P t x y = P t y x)
    (form : ∀ t, ∃ Q, HasDerivAt P Q t ∧
      ∀ x, Q x x + 2 * P t x (B t x) ≤ a * P t x x - ‖x‖^2 / 2)
    (solve : ∀ s x, ∃ u : ℝ → V, u s = x ∧ ∀ t, HasDerivAt u (B t (u t)) t)
    (s : ℝ) (x : V) : ‖x‖^2 ≤ 2*(a+2*J)*P s x x := by
  obtain ⟨u, rfl, du⟩ := solve s x
  refine return_bound (y := fun t => P t (u t) (u t)) (n := fun t => ‖u t‖^2)
    hd (fun t => sq_nonneg _) ?_ ?_ s
  · intro r
    obtain ⟨k,hk⟩ := exists_nat_gt (r / τ)
    refine ⟨k*τ, (div_lt_iff₀ hp).mp hk, ?_⟩
    rw [per.nat_mul_eq]
    exact init _
  intro t
  obtain ⟨Q,dQ,hQ⟩ := form t
  refine ⟨_,_, (dQ.clm_apply (du t)).clm_apply (du t), (du t).norm_sq, ?_, ?_⟩
  · simp only [add_apply]
    rw [symm t (B t (u t)) (u t)]
    linarith [hQ (u t)]
  · have h := (abs_real_inner_le_norm (u t) (B t (u t))).trans
      (mul_le_mul_of_nonneg_left ((B t).le_of_opNorm_le (hb t) (u t)) (norm_nonneg _))
    linarith [(abs_le.mp h).1]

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
