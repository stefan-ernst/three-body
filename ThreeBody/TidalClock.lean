module

public import ThreeBody.PowerStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite launch term in the clock of a departing binary (TB-126).
The two moments g and b have approximate derivatives 4b and -g.
The envelopes E and A bound accumulated errors, not phase or spin. -/
@[expose] public noncomputable section
namespace ThreeBody.TidalClock
open Set Escape.Power

private theorem cancel (x y z w : ℝ) :
    |x - 3/4*(y+z+w)| ≤ |x| + 3/4*(|y|+|z|+|w|) := by
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self x, neg_le_abs x, le_abs_self y, neg_le_abs y,
    le_abs_self z, neg_le_abs z, le_abs_self w, neg_le_abs w]

theorem phase {T M : ℝ} {θ d h p g b A E : ℝ → ℝ}
    (time : 0 ≤ T) (angle : θ 0 = 0) (radial : d 0 = 0) (spin : h 0 = 1)
    (smooth : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ θ t ∧ DifferentiableAt ℝ d t ∧
      DifferentiableAt ℝ h t ∧ DifferentiableAt ℝ p t ∧ DifferentiableAt ℝ (deriv p) t ∧
      DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ b t ∧
      DifferentiableAt ℝ A t ∧ DifferentiableAt ℝ E t)
    (initial : A 0 = 0 ∧ E 0 = 0) (cap : ∀ t ∈ Icc 0 T, E t ≤ M)
    (torque : ∀ t ∈ Icc 0 T,
      |deriv h t - 3*p t*b t| + 3/4*(|p t*(deriv g t - 4*b t)| +
        |deriv p t*(deriv b t + g t)| + |deriv (deriv p) t*b t|) ≤ deriv E t)
    (clock : ∀ t ∈ Icc 0 T,
      |deriv θ t - 1 + 3*(h t - 1) - 2*deriv d t| +
        9/4*(|p t*g t| + |deriv p t*b t|) ≤ deriv A t) :
    |θ T - (1 + 9/4*p 0*g 0)*T| ≤
      2*|d T| + A T + (3*M + 9/4*|deriv p 0*b 0|)*T := by
  let H := fun t => h t - 3/4*(p t*g t + deriv p t*b t)
  let D := fun t => deriv h t - 3*p t*b t - 3/4*(p t*(deriv g t - 4*b t) +
    deriv p t*(deriv b t + g t) + deriv (deriv p) t*b t)
  have drift (t) (ht : t ∈ Icc 0 T) : |H t - H 0| ≤ M := by
    have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    refine le_trans (growOn (f := fun s => H s - H 0) (u := D) (v := deriv E) ht.1
      ?_ (fun s hs => (smooth s (sub hs)).2.2.2.2.2.2.2.2.hasDerivAt)
      (sub_self _) initial.2.ge ?_) (cap t ht)
    · intro s hs
      obtain ⟨_,_,dh,dp,ddp,dg,db,_⟩ := smooth s (sub hs)
      have m := (dp.hasDerivAt.fun_mul dg.hasDerivAt).fun_add
        (ddp.hasDerivAt.fun_mul db.hasDerivAt)
      apply ((dh.hasDerivAt.fun_sub (m.const_mul (3/4))).sub_const (H 0)).congr_deriv
      unfold D
      ring
    · exact fun s hs => (cancel _ _ _ _).trans (torque s (sub hs))
  let ω := 1 + 9/4*p 0*g 0
  let L := 3*M + 9/4*|deriv p 0*b 0|
  have bound : |θ T - 2*d T - ω*T| ≤ A T + L*T := by
    refine growOn (f := fun t => θ t - 2*d t - ω*t) (g := fun t => A t + L*t)
      (u := fun t => deriv θ t - 2*deriv d t - ω) (v := fun t => deriv A t + L)
      time ?_ ?_ (by simp [angle, radial]) (by simp [initial.1]) ?_
    · intro t ht
      obtain ⟨y,r,_⟩ := smooth t ht
      simpa using (y.hasDerivAt.fun_sub (r.hasDerivAt.const_mul 2)).fun_sub
        ((hasDerivAt_id' t).const_mul ω)
    · intro t ht
      simpa using (smooth t ht).2.2.2.2.2.2.2.1.hasDerivAt.fun_add
        ((hasDerivAt_id' t).const_mul L)
    · intro t ht
      have h₁ := abs_le.mp (drift t ht)
      unfold H at h₁
      rw [spin] at h₁
      have h₂ := clock t ht
      let r := deriv θ t - 1 + 3*(h t - 1) - 2*deriv d t
      unfold ω L
      apply abs_le.mpr
      constructor <;> linarith only [h₁.1, h₁.2, h₂, le_abs_self r, neg_le_abs r,
        le_abs_self (p t*g t), neg_le_abs (p t*g t), le_abs_self (deriv p t*b t),
        neg_le_abs (deriv p t*b t), le_abs_self (deriv p 0*b 0), neg_le_abs (deriv p 0*b 0)]
  change |θ T - ω*T| ≤ 2*|d T| + A T + L*T
  exact abs_le.mpr ⟨by linarith [(abs_le.mp bound).1, neg_le_abs (d T)],
    by linarith [(abs_le.mp bound).2, le_abs_self (d T)]⟩

end ThreeBody.TidalClock
