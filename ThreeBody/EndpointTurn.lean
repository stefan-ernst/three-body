module

public import ThreeBody.GramNormal
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-243. Turning a small gap at a specified time into a nearby
pair minimum. Everything below is in ordinary physical time. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointTurn
open Set LaunchVariation VirialClock

variable {m : Body → ℝ} {x v : Path 3} {a t b : ℝ}

/-- A single earlier sample works for all three pairs. The numerator
is the change of the dilation after removing the energy drift. -/
theorem sample (h : Solves m (Icc a t) x v) (ha : a < t) :
    ∃ s ∈ Ioo a t, potential m (x s) * (t-a) =
      (pair m (x t) (v t) - 2*t*energy m (x t) (v t)) -
      (pair m (x a) (v a) - 2*a*energy m (x a) (v a)) := by
  let f := fun u => pair m (x u) (v u) - 2*u*energy m (x u) (v u)
  have der (s) (hs : s ∈ Icc a t) : HasDerivAt f (potential m (x s)) s := by
    exact ((virial h hs).fun_sub (((hasDerivAt_id' s).const_mul 2).fun_mul
      (h.energy_deriv hs))).congr_deriv (by ring)
  obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_slope f (fun u => potential m (x u)) ha
    (fun u hu => (der u hu).continuousAt.continuousWithinAt)
    (fun u hu => der u (Ioo_subset_Icc_self hu))
  exact ⟨s,hs,(eq_div_iff (sub_pos.mpr ha).ne').mp e⟩

/-- Dilation and angular momentum recover the norm of the outer
velocity even at collinear states. Subtract the inner contributions first. -/
theorem exterior (y w : V3) (ν D : ℝ) (J : V3) (u : ℝ) (l : V3)
    (hd : D = u + ν * dot y w) (hj : J = l + ν • cross y w) :
    (ν*length3 y)^2 * length3 w^2 = (D-u)^2 + length3 (J-l)^2 := by
  rw [hd,hj,add_sub_cancel_left,add_sub_cancel_left,mul_pow,length_sq,length_sq,length_sq,
    show dot (ν • cross y w) (ν • cross y w) = ν^2 * dot (cross y w) (cross y w) by
      simp [dot, Fin.sum_univ_three]; ring,gram]
  ring

variable {f g k : ℝ → ℝ}

theorem trapped (ha : a < t) (c : ContinuousOn f (Icc a b))
    (hi : f t < f a)
    (none : ∀ s ∈ Ioo a b, f s ≤ f t → ¬ IsLocalMin f s) :
    ∀ s ∈ Icc t b, f s ≤ f t := by
  intro s hs
  by_contra! up
  obtain ⟨u,hu,low⟩ := isCompact_Icc.exists_isMinOn ⟨t,ha.le,hs.1⟩
    (c.mono (Icc_subset_Icc le_rfl hs.2))
  have h : f u ≤ f t := low ⟨ha.le,hs.1⟩
  have l : a < u := lt_of_le_of_ne hu.1 (by rintro rfl; exact hi.not_ge h)
  have r : u < s := lt_of_le_of_ne hu.2 (by rintro rfl; exact up.not_ge h)
  exact none u ⟨l,r.trans_le hs.2⟩ h (low.isLocalMin (Icc_mem_nhds l r))

/-- A nonnegative quantity with this much curvature cannot stay in
the band for a full interval. No sign assumption on the initial slope. -/
theorem escape {A K : ℝ} (ht : t < b)
    (df : ∀ s ∈ Icc t b, HasDerivAt f (g s) s)
    (dg : ∀ s ∈ Icc t b, HasDerivAt g (k s) s)
    (bend : ∀ s ∈ Icc t b, K ≤ k s)
    (mid : 0 ≤ f ((t+b)/2)) (left : f t ≤ A) (right : f b ≤ A) :
    K*(b-t)^2 ≤ 8*A := by
  let F := fun s => f s - K*(s-t)^2/2
  let G := fun s => g s - K*(s-t)
  have dF (s) (hs : s ∈ Icc t b) : HasDerivAt F (G s) s := by
    apply ((df s hs).fun_sub (((((hasDerivAt_id' s).sub_const t).pow 2).const_mul K).div_const 2)).congr_deriv
    unfold G
    ring
  have dG (s) (hs : s ∈ Icc t b) : HasDerivAt G (k s-K) s := by
    exact ((dg s hs).fun_sub (((hasDerivAt_id' s).sub_const t).const_mul K)).congr_deriv (by ring)
  let c := (t+b)/2
  have l : t < c := by unfold c; linarith
  have r : c < b := by unfold c; linarith
  obtain ⟨u,hu,eu⟩ := exists_hasDerivAt_eq_slope F G l
    (fun s hs => (dF s ⟨hs.1,hs.2.trans r.le⟩).continuousAt.continuousWithinAt)
    (fun s hs => dF s ⟨hs.1.le,(hs.2.trans r).le⟩)
  obtain ⟨w,hw,ew⟩ := exists_hasDerivAt_eq_slope F G r
    (fun s hs => (dF s ⟨l.le.trans hs.1,hs.2⟩).continuousAt.continuousWithinAt)
    (fun s hs => dF s ⟨(l.trans hs.1).le,hs.2.le⟩)
  have uw := hu.2.trans hw.1
  have sub : Icc u w ⊆ Icc t b := Icc_subset_Icc hu.1.le hw.2.le
  obtain ⟨z,hz,ez⟩ := exists_hasDerivAt_eq_slope G (fun s => k s-K) uw
    (fun s hs => (dG s (sub hs)).continuousAt.continuousWithinAt)
    (fun s hs => dG s (sub (Ioo_subset_Icc_self hs)))
  have pos := mul_nonneg (sub_nonneg.mpr (bend z (sub (Ioo_subset_Icc_self hz))))
    (sub_nonneg.mpr uw.le)
  rw [(eq_div_iff (sub_pos.mpr uw).ne').mp ez] at pos
  rw [eu,ew,show b-c = c-t by unfold c; ring] at pos
  have e := (div_le_div_iff_of_pos_right (sub_pos.mpr l)).mp (sub_nonneg.mp pos)
  unfold F c at e
  linarith

/-- Either the selected pair turns or the proposed lower curvature
fails somewhere while it is still short. -/
theorem turn {K : ℝ} (ha : a < t) (ht : t < b) (c : ContinuousOn f (Icc a b))
    (hi : f t < f a) (nn : ∀ s ∈ Icc t b, 0 ≤ f s)
    (df : ∀ s ∈ Icc t b, HasDerivAt f (g s) s)
    (dg : ∀ s ∈ Icc t b, HasDerivAt g (k s) s)
    (force : (∀ s ∈ Icc t b, f s ≤ f t) → ∀ s ∈ Icc t b, K ≤ k s)
    (small : 8*f t < K*(b-t)^2) :
    ∃ s ∈ Ioo a b, f s ≤ f t ∧ IsLocalMin f s := by
  by_contra! none
  have h := trapped ha c hi none
  exact small.not_ge (escape ht df dg (force h) (nn _ ⟨by linarith,by linarith⟩)
    le_rfl (h b ⟨ht.le,le_rfl⟩))

/-- Use the true Cartesian accelerations. It suffices to prove a
curvature bound in the case where this pair stays short. -/
theorem isolated {K : ℝ} {i j : Body} (ij : i ≠ j)
    (h : Solves m (Icc a b) x v) (ha : a < t) (ht : t < b)
    (hi : halfSquare x i j t < halfSquare x i j a)
    (force : (∀ s ∈ Icc t b, halfSquare x i j s ≤ halfSquare x i j t) →
      ∀ s ∈ Icc t b, K ≤ bend m (x s) (v s) i j)
    (small : 8*halfSquare x i j t < K*(b-t)^2) :
    ∃ s ∈ Ioo a b, halfSquare x i j s ≤ halfSquare x i j t ∧
      IsLocalMin (halfSquare x i j) s := by
  have df (s) (hs : s ∈ Icc a b) :
      HasDerivAt (halfSquare x i j) (radial (x s) (v s) i j) s := by
    apply (((h.distance_deriv hs ij).fun_pow 2).div_const 2).congr_deriv
    norm_num
    rw [mul_assoc,mul_div_cancel₀ _ (h.apart _ hs i j ij).ne']
    ring
  have sub : Icc t b ⊆ Icc a b := Icc_subset_Icc ha.le le_rfl
  exact turn ha ht (fun s hs => (df s hs).continuousAt.continuousWithinAt) hi
    (fun s _ => div_nonneg (sq_nonneg _) (by norm_num)) (fun s hs => df s (sub hs))
    (fun s hs => h.radial_deriv (sub hs) i j) force small

/-- If two edges stay short, apply the same escape estimate to
inertia, without assuming either pair is isolated. -/
theorem crowded {A K : ℝ} (h : Solves m (Icc a b) x v) (ha : a < t) (ht : t < b)
    (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc a b))
    (hf : f t < f a) (hg : g t < g a)
    (bounds : ∀ s ∈ Icc t b, f s ≤ f t → g s ≤ g t →
      pair m (x s) (x s) ≤ A ∧ K ≤ 4*energy m (x s) (v s) + 2*potential m (x s))
    (small : 8*A < K*(b-t)^2) :
    ∃ s ∈ Ioo a b, (f s ≤ f t ∧ IsLocalMin f s) ∨ (g s ≤ g t ∧ IsLocalMin g s) := by
  by_contra! none
  have ff := trapped ha cf hf (fun s hs => (none s hs).1)
  have gg := trapped ha cg hg (fun s hs => (none s hs).2)
  have p (s) (hs : s ∈ Icc t b) := bounds s hs (ff s hs) (gg s hs)
  have sub : Icc t b ⊆ Icc a b := Icc_subset_Icc ha.le le_rfl
  have mid (s : ℝ) : 0 ≤ pair m (x s) (x s) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (h.positive i).le (dot_nonneg _)
  exact small.not_ge (escape ht (fun s hs => (GramNormal.moment h (sub hs)).1)
    (fun s hs => (GramNormal.moment h (sub hs)).2) (fun s hs => (p s hs).2)
    (mid _) (p t ⟨le_rfl,ht.le⟩).1 (p b ⟨ht.le,le_rfl⟩).1)

end ThreeBody.EndpointTurn
