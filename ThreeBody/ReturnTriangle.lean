module

public import ThreeBody.ReturnOrbit
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-98. A bounded primitive on arbitrarily large disks rules
out a nonzero constant symplectic pullback. No period data. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget BlockArc Filter Topology Metric Set

abbrev Form := Five →L[ℝ] Five →L[ℝ] ℝ
variable {A : Form} {B r : ℝ} {p : Body → ℚ} {g : Five → Z}

private theorem boundary {F : Five → ℝ} {α : Five → Five →L[ℝ] ℝ}
    (d : ∀ t ∈ ball 0 r, HasFDerivAt F (α t - A t) t)
    (bd : ∀ t ∈ ball 0 r, ‖α t‖ ≤ B) (diag : ∀ t, A t t = 0)
    {u v : Five} (hu : u ∈ ball 0 r) (hv : v ∈ ball 0 r) :
    |F v - F u + A u v| ≤ B * ‖v-u‖ := by
  let w := v-u
  let z := fun s : ℝ => u + s • w
  let f := fun s : ℝ => F (z s) + s * A u v
  have mem (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : z s ∈ ball 0 r := by
    have e : z s = (1-s) • u + s • v := by
      simp only [z,w,smul_sub,sub_smul,one_smul]; abel
    rw [e]
    exact convex_ball _ _ hu hv (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have bound : ‖f 1 - f 0‖ ≤ B * ‖w‖ := by
    refine norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f' := fun s => α (z s) w) ?_ ?_
    · intro s hs
      have dz : HasDerivAt z w s := by
        simpa [z] using ((hasDerivAt_id' s).smul_const w).const_add u
      have df := ((d _ (mem s hs)).comp_hasDerivAt s dz).add ((hasDerivAt_id' s).mul_const (A u v))
      have same : A (z s) w = A u v := by
        rw [show z s = u + s • w from rfl,map_add,add_apply,map_smul,smul_apply,
          diag,smul_zero,add_zero,show w = v-u from rfl,map_sub,diag,sub_zero]
      simp only [sub_apply,same,one_mul,sub_add_cancel] at df
      exact df.hasDerivWithinAt
    · intro s hs
      exact ((α (z s)).le_opNorm w).trans (mul_le_mul_of_nonneg_right
        (bd _ (mem s (Ico_subset_Icc_self hs))) (norm_nonneg _))
  simpa [f,z,w,Real.norm_eq_abs,sub_add_eq_add_sub] using bound

private theorem triangle (hol : AnalyticOnNhd ℝ g (ball 0 r))
    (same : ∀ t ∈ ball 0 r, ∀ u v, massForm p (fderiv ℝ g t u) (fderiv ℝ g t v) = A u v)
    (diag : ∀ t, A t t = 0)
    (bd : ∀ t ∈ ball 0 r, ‖(massForm p (g t)).comp (fderiv ℝ g t)‖ ≤ B)
    {u v : Five} (hu : u ∈ ball 0 r) (hv : v ∈ ball 0 r) :
    |A u v| ≤ B * (‖u‖ + ‖v‖ + ‖v-u‖) := by
  let α := fun t => (massForm p (g t)).comp (fderiv ℝ g t)
  let β := fun t => α t - A t
  have der (t) (ht : t ∈ ball 0 r) := (((massForm p).hasFDerivAt.comp t
    (hol t ht).differentiableAt.hasFDerivAt).clm_comp
      (hol t ht).fderiv.differentiableAt.hasFDerivAt).sub A.hasFDerivAt
  have eval (t) (ht : t ∈ ball 0 r) (a b) : fderiv ℝ β t a b =
      massForm p (g t) (fderiv ℝ (fderiv ℝ g) t a b) := by
    have h : HasFDerivAt β _ t := der t ht
    rw [h.fderiv]
    change massForm p (g t) (fderiv ℝ (fderiv ℝ g) t a b) +
      massForm p (fderiv ℝ g t a) (fderiv ℝ g t b) - A a b = _
    rw [same t ht,add_sub_cancel_right]
  have sym (t) (ht : t ∈ ball 0 r) (a b) : fderiv ℝ β t a b = fderiv ℝ β t b a := by
    rw [eval t ht,eval t ht,((hol t ht).contDiffAt (n := 2)).isSymmSndFDerivAt (by simp) a b]
  obtain ⟨F,d⟩ := (convex_ball _ _).exists_forall_hasFDerivAt_of_fderiv_symmetric
    (ω := β) isOpen_ball (fun t ht => (der t ht).differentiableAt.differentiableWithinAt) sym
  have z := mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp hu)) (x := (0:Five))
  have a := boundary (α := α) d bd diag z hu
  have b := boundary (α := α) d bd diag z hv
  have c := boundary (α := α) d bd diag hu hv
  simp only [map_zero,zero_apply,add_zero,sub_zero] at a b
  rw [abs_le] at a b c ⊢
  constructor <;> linarith

theorem vanishing (diag : ∀ t, A t t = 0)
    (large : ∀ r : ℝ, 0 < r → ∃ g : Five → Z, AnalyticOnNhd ℝ g (ball 0 r) ∧
      (∀ t ∈ ball 0 r, ∀ u v, massForm p (fderiv ℝ g t u) (fderiv ℝ g t v) = A u v) ∧
      (∀ t ∈ ball 0 r, ‖(massForm p (g t)).comp (fderiv ℝ g t)‖ ≤ B))
    (u v : Five) : A u v = 0 := by
  by_contra bad
  have pos := abs_pos.mpr bad
  obtain ⟨t,ht⟩ := exists_gt (max 0 (B * (‖u‖ + ‖v‖ + ‖v-u‖) / |A u v|))
  have tp := (max_lt_iff.mp ht).1
  have big := (div_lt_iff₀ pos).mp (max_lt_iff.mp ht).2
  let r := ‖t • u‖ + ‖t • v‖ + 1
  obtain ⟨f,hol,same,bd⟩ := large r (by unfold r; positivity)
  have a : t • u ∈ ball 0 r := mem_ball_zero_iff.mpr (by unfold r; linarith [norm_nonneg (t • v)])
  have b : t • v ∈ ball 0 r := mem_ball_zero_iff.mpr (by unfold r; linarith [norm_nonneg (t • u)])
  have le := triangle hol same diag bd a b
  rw [← smul_sub] at le
  simp only [map_smul,smul_apply,smul_eq_mul,abs_mul,norm_smul,Real.norm_eq_abs,abs_of_pos tp] at le
  linarith [mul_lt_mul_of_pos_left big tp]

end ThreeBody.ReturnRows
