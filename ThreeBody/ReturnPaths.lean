module

public import ThreeBody.ReturnGroup
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! TB-98. A derivative estimate is needed only on the constraint
kernel. The paths are in the carrier; no ambient segment estimate
or inverse transport bound is used. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnGroup
open Set
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {M : Set E} {L : ℝ}

def Paths (M : Set E) (L : ℝ) : Prop :=
  ∀ a b : M, ∃ (γ : ℝ → M) (u : ℝ → E), γ 0 = b ∧ γ 1 = a ∧
    ∀ s ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun t => (γ t).val) (u s) (Icc 0 1) s ∧
      ‖u s‖ ≤ L * dist a b

theorem restricted (paths : Paths M L) (g : E → F)
    (zero : ∀ a : M, g a = 0) (dg : ∀ a : M, DifferentiableAt ℝ g a)
    (f : E → E) (df : ∀ a : M, DifferentiableAt ℝ f a)
    (B : ℝ) (hb : 0 ≤ B)
    (bound : ∀ (a : M) (v : E), fderiv ℝ g a v = 0 → ‖fderiv ℝ f a v‖ ≤ B * ‖v‖)
    (a b : M) : dist (f a) (f b) ≤ B * L * dist a b := by
  obtain ⟨γ,u,left,right,path⟩ := paths a b
  let c (t : ℝ) := (γ t).val
  have ker (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : fderiv ℝ g (γ s) (u s) = 0 := by
    have d := (dg (γ s)).hasFDerivAt.comp_hasDerivWithinAt s (path s hs).1
    have same : g ∘ (fun t => (γ t).val) = fun _ => 0 := funext fun t => zero (γ t)
    rw [same] at d
    have unique := uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1) s hs
    exact (d.derivWithin unique).symm.trans
      ((hasDerivWithinAt_const s (Icc 0 1) (0:F)).derivWithin unique)
  have h : ‖(f ∘ c) 1 - (f ∘ c) 0‖ ≤ B * L * dist a b := by
    refine norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f' := fun s => fderiv ℝ f (γ s) (u s)) (fun s hs =>
        (df (γ s)).hasFDerivAt.comp_hasDerivWithinAt s (path s hs).1) ?_
    intro s h
    have hs := Ico_subset_Icc_self h
    rw [mul_assoc]
    exact (bound _ _ (ker s hs)).trans (mul_le_mul_of_nonneg_left (path s hs).2 hb)
  simpa only [Function.comp_apply,c,left,right,dist_eq_norm] using h

/-- A single statement from constrained spatial variations to a
continuous translation law for the original real-time motion.
`f k` is any differentiable ambient extension of the mesh map. -/
theorem constrained [CompactSpace M] (φ : Flow ℝ M) (x : M) (h : ℝ)
    (paths : Paths M L) (hl : 1 ≤ L)
    (g : E → F) (zero : ∀ a : M, g a = 0) (dg : ∀ a : M, DifferentiableAt ℝ g a)
    (f : ℕ → E → E) (agree : ∀ k (a : M), f k a = (φ (k*h) a).val)
    (df : ∀ k (a : M), DifferentiableAt ℝ (f k) a)
    (N : ℕ) (B : ℕ → ℝ) (hb : ∀ n ≥ N, 1 ≤ B n)
    (bound : ∀ n ≥ N, ∀ k ≤ 2^(n+1), ∀ (a : M) (v : E),
      fderiv ℝ g a v = 0 → ‖fderiv ℝ (f k) a v‖ ≤ B n * ‖v‖)
    (visits : ∀ n ≥ N, ∀ y, ∃ i : ℕ, i ≤ 2^n ∧
      3*(B n*L)*(n+2:ℝ)^2 * dist (φ (i*h) x) y ≤ 1) :
    ∃ _g : AddCommGroup M, IsTopologicalAddGroup M ∧ x = 0 ∧
      ∃ v : ContinuousAddMonoidHom ℝ M, DenseRange (fun i : ℕ => v (i*h)) ∧
        (∀ t, v t = φ t x) ∧ ∀ t y, φ t y = v t + y := by
  refine physical_time φ h x N (fun n => B n * L)
    (fun n hn => one_le_mul_of_one_le_of_one_le (hb n hn) hl) ?_ visits
  intro n hn k hk a b
  have est := restricted paths g zero dg (f k) (df k) (B n)
    (zero_le_one.trans (hb n hn)) (bound n hn k hk) a b
  rw [agree,agree] at est
  exact est

end ThreeBody.ReturnGroup
