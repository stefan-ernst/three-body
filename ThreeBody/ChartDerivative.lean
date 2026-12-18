module

public import ThreeBody.Recenter
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-68. Pass between Taylor coefficients on lines and bounded multilinear
forms on the ambient space. Each differentiation spends one radius gap. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Chart
open Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem line_hol {f : E → F} {z v : E} {r R : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall z R)) (room : r * ‖v‖ ≤ R) :
    DiffContOnCl ℂ (fun t : ℂ => f (z + t • v)) (ball 0 r) := by
  refine DifferentiableOn.diffContOnCl_ball (U := closedBall 0 r) ?_ (Set.Subset.refl _)
  intro t ht
  have mem : z + t • v ∈ closedBall z R := by
    simp only [mem_closedBall_iff_norm, sub_zero] at ht
    simpa [mem_closedBall_iff_norm, norm_smul] using
      (mul_le_mul_of_nonneg_right ht (norm_nonneg v)).trans room
  exact ((hf _ mem).differentiableAt.comp t
    (show DifferentiableAt ℂ (fun u : ℂ => z + u • v) t by fun_prop)).differentiableWithinAt

/-- A Cauchy bound on the full multilinear norm, including mixed terms. -/
theorem derivative_bound [CompleteSpace F] {f : E → F} {M δ : ℝ}
    (hm : 0 ≤ M) (hd : 0 < δ) (j : ℕ) {z : E} {R : ℝ} (room : j * δ ≤ R)
    (hf : AnalyticOnNhd ℂ f (closedBall z R))
    (bd : ∀ u ∈ closedBall z R, ‖f u‖ ≤ M) :
    ‖iteratedFDeriv ℂ j f z‖ ≤ M * (δ⁻¹)^j := by
  induction j generalizing z R with
  | zero =>
    simpa using bd z (mem_closedBall_self (by simpa using room))
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at room
    have sub : closedBall z δ ⊆ closedBall z R :=
      closedBall_subset_closedBall ((le_add_of_nonneg_left (by positivity)).trans room)
    have hol := (hf.iteratedFDeriv j).mono sub
    rw [← norm_fderiv_iteratedFDeriv, pow_succ, ← mul_assoc, ← div_eq_mul_inv]
    apply Recenter.transport hd (by positivity)
      (hol z (mem_closedBall_self hd.le)).differentiableAt.hasFDerivAt
    · intro v hv
      exact line_hol hol (by rw [hv, mul_one])
    · intro y hy
      have incl : closedBall y (j * δ) ⊆ closedBall z R :=
        closedBall_subset_closedBall' (by rwa [mem_sphere.mp hy])
      exact ih le_rfl (hf.mono incl) fun u hu => bd u (incl hu)

/-- The radial coefficient is the diagonal of one common multilinear form.
Only local analyticity at the center is used for this identity. -/
theorem radial_coeff [CompleteSpace F] {f : E → F} {z : E}
    (hf : AnalyticAt ℂ f z) (v : E) (j : ℕ) :
    PlanetaryBlocks.coeff (fun t : ℂ => f (z + t • v)) j =
      ((j.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ j f z) (fun _ => v) := by
  let g : E → F := fun y => f (z + y)
  let L : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  let s := {y | AnalyticAt ℂ g y}
  have hs : IsOpen s := isOpen_analyticAt ℂ g
  have hL : IsOpen (L ⁻¹' s) := hs.preimage L.continuous
  have h0 : L 0 ∈ s := by
    change AnalyticAt ℂ g (L 0)
    exact AnalyticAt.comp (show AnalyticAt ℂ f (z + L 0) by simpa using hf)
      (show AnalyticAt ℂ (fun y => z + y) (L 0) by fun_prop)
  have hg : AnalyticOnNhd ℂ g s := fun _ hy => hy
  have h := L.iteratedFDerivWithin_comp_right
    (hg.contDiffOn (n := j) hs.uniqueDiffOn) hs.uniqueDiffOn hL.uniqueDiffOn
    h0 (i := j) le_rfl
  rw [iteratedFDerivWithin_of_isOpen j hL (show (0 : ℂ) ∈ L ⁻¹' s from h0),
    iteratedFDerivWithin_of_isOpen j hs h0] at h
  change (j.factorial : ℂ)⁻¹ • iteratedDeriv j (g ∘ L) 0 = _
  rw [iteratedDeriv_eq_iteratedFDeriv, h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [g, L, iteratedFDeriv_comp_add_left]

end ThreeBody.Chart
