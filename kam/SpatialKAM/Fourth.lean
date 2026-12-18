module

public import SpatialKAM.SpatialJet
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith

/-! Fourth-order composition on a line. For an even outer function
and odd inner curve the only corrections to the all-singletons term
are the four partitions with sizes three and one. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS
open KAM.Planetary
open scoped Topology

private abbrev Weight := (k : ℕ) → (Fin k → ℕ) → ℝ

private def extendWeight (H : Weight) : Weight := fun k b =>
  H (k+1) (Fin.cons 1 b) + ∑ j, H k (Function.update b j (b j + 1))

private theorem next_sum (H : Weight) (n : ℕ) :
    ∑ c : OrderedFinpartition (n+1), H c.length c.partSize =
      ∑ c : OrderedFinpartition n, extendWeight H c.length c.partSize := by
  rw [← (OrderedFinpartition.extendEquiv n).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_option]
  rfl

private theorem parts_four (H : Weight) (h₁ : ∀ b, H 1 b = 0) (h₃ : ∀ b, H 3 b = 0)
    (B : ℕ → ℕ → ℝ) (h₂ : ∀ b, H 2 b = B (b 0) (b 1)) (hz : B 2 2 = 0)
    (hs : B 3 1 = B 1 3) :
    ∑ c : OrderedFinpartition 4, H c.length c.partSize =
      H 4 (fun _ => 1) + 4 * B 1 3 := by
  rw [next_sum H 3, next_sum _ 2, next_sum _ 1, Fintype.sum_unique,
    OrderedFinpartition.default_eq]
  change extendWeight (extendWeight (extendWeight H)) 1 (fun _ => 1) = _
  have hone : (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 fun _ => 1)) : Fin 4 → ℕ) = fun _ => 1 := by
    funext i; fin_cases i <;> rfl
  simp [extendWeight, Fin.sum_univ_two, h₁, h₂, h₃, hone, Function.update_apply, hz, hs]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem odd_zero {x : E} (h : x = -x) : x = 0 := by
  have h2 : (2 : ℝ) • x = 0 := by rw [two_smul, ← eq_neg_iff_add_eq_zero]; exact h
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

theorem even_odd_chain {F : E → ℝ} {g : ℝ → E}
    (hF : ContDiffAt ℝ 4 F 0) (hg : ContDiffAt ℝ 4 g 0)
    (he : F =ᶠ[𝓝 0] fun x => F (-x))
    (ho : (fun t => g (-t)) =ᶠ[𝓝 0] fun t => -g t) :
    iteratedDeriv 2 (F ∘ g) 0 = iteratedFDeriv ℝ 2 F 0 (fun _ => deriv g 0) ∧
    iteratedDeriv 4 (F ∘ g) 0 = iteratedFDeriv ℝ 4 F 0 (fun _ => deriv g 0) +
      4 * fderiv ℝ (fderiv ℝ F) 0 (deriv g 0) (iteratedDeriv 3 g 0) := by
  have h0 : g 0 = 0 := odd_zero (by simpa using ho.eq_of_nhds)
  have hz : iteratedDeriv 2 g 0 = 0 := by
    apply odd_zero
    have h := ho.iteratedDeriv_eq 2
    rw [iteratedDeriv_comp_neg, iteratedDeriv_fun_neg] at h
    simpa using h
  have hF' : ContDiffAt ℝ 4 F (g 0) := h0.symm ▸ hF
  constructor
  · rw [iteratedDeriv_vcomp_two (hF'.of_le (by norm_num)) (hg.of_le (by norm_num)), h0,
      hz, map_zero, add_zero]
  let H : Weight := fun n b => iteratedFDeriv ℝ n F 0 (fun j => iteratedDeriv (b j) g 0)
  let B := fun i j => fderiv ℝ (fderiv ℝ F) 0 (iteratedDeriv i g 0) (iteratedDeriv j g 0)
  have h₁ (b) : H 1 b = 0 := by
    unfold H
    rw [iteratedFDeriv_odd_eq_zero he (by decide : Odd 1)]; rfl
  have h₃ (b) : H 3 b = 0 := by
    unfold H
    rw [iteratedFDeriv_odd_eq_zero he (by decide : Odd 3)]; rfl
  have h₂ (b) : H 2 b = B (b 0) (b 1) := iteratedFDeriv_two_apply _ _ _
  have hs : B 3 1 = B 1 3 := hF.isSymmSndFDerivAt (by norm_num) _ _
  rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition hF' hg (by norm_num), h0]
  exact (parts_four H h₁ h₃ B h₂ (by simp [B, hz]) hs).trans (by simp [H, B])

end SpatialKAM.RPS
