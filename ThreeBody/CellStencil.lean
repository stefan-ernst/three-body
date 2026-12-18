module

public import ThreeBody.CellData
public import ThreeBody.BlockDifference
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-74. A complex extension of a true scalar label on a short
launch line controls the first derivative and its real modulus. -/
@[expose] public section
noncomputable section
namespace ThreeBody.BlockLearn.Cell
open BlockArc Chart Metric Set MvPolynomial

variable {δ B : ℝ} {f : ℝ → ℝ}

def Disk (δ B : ℝ) (f : ℝ → ℝ) :=
  ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (closedBall 0 (4*δ)) ∧
    (∀ w ∈ closedBall (0:ℂ) (4*δ), ‖F w‖ ≤ B) ∧
    ∀ s : ℝ, |s| ≤ 4*δ → F s = (f s : ℂ)

private theorem cauchy {F : ℂ → ℂ} {w : ℂ} (hd : 0 < δ)
    (hol : AnalyticOnNhd ℂ F (closedBall w δ))
    (bd : ∀ u ∈ closedBall w δ, ‖F u‖ ≤ B) : ‖deriv F w‖ ≤ B / δ :=
  Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd
    (hol.differentiableOn.diffContOnCl_ball (Set.Subset.refl _))
    (fun u hu => bd u (sphere_subset_closedBall hu))

theorem Disk.slope (a : Disk δ B f) (hd : 0 < δ) {t : ℝ} (ht : t ∈ Icc 0 δ) :
    HasDerivAt f (deriv f t) t ∧ |deriv f t| ≤ B / δ ∧
      |deriv f t - deriv f 0| ≤ (B / δ / δ) * t := by
  obtain ⟨F,hol,bd,eq⟩ := a
  have first (w : ℂ) (hw : ‖w‖ ≤ 3*δ) : ‖deriv F w‖ ≤ B / δ := by
    have sub : closedBall w δ ⊆ closedBall 0 (4*δ) :=
      closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)
    exact cauchy hd (hol.mono sub) (fun u hu => bd _ (sub hu))
  have mem (s : ℝ) (hs : s ∈ Icc 0 δ) : (s:ℂ) ∈ closedBall (0:ℂ) (4*δ) := by
    simp only [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    linarith [hs.2]
  have real (s : ℝ) (hs : s ∈ Icc 0 δ) : HasDerivAt f (deriv F s).re s := by
    apply (hol _ (mem s hs)).differentiableAt.hasDerivAt.real_of_complex.congr_of_eventuallyEq
    have lt : |s| < 4*δ := by rw [abs_of_nonneg hs.1]; linarith [hs.2]
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds lt)] with y hy
    simp only [eq y (le_of_lt hy), Complex.ofReal_re]
  have second (s : ℝ) (hs : s ∈ Icc 0 δ) : ‖deriv (deriv F) s‖ ≤ B / δ / δ := by
    have sub : closedBall (s:ℂ) δ ⊆ closedBall 0 (3*δ) := by
      apply closedBall_subset_closedBall'
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      linarith [hs.2]
    apply cauchy hd (hol.deriv.mono (sub.trans (closedBall_subset_closedBall (by linarith))))
    exact fun w hw => first w (by simpa using mem_closedBall.mp (sub hw))
  have zero : (0:ℝ) ∈ Icc 0 δ := left_mem_Icc.mpr hd.le
  rw [(real t ht).deriv, (real 0 zero).deriv]
  refine ⟨real t ht,(Complex.abs_re_le_norm _).trans (first _ ?_),?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2]
  have le := (convex_Icc (0:ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hol.deriv _ (mem s hs)).differentiableAt.hasDerivAt.real_of_complex.hasDerivWithinAt)
    (fun s hs => (Complex.abs_re_le_norm _).trans (second s hs)) zero ht
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] using le

theorem poly_hol (p : Polynomial21) (z : CZ) :
    AnalyticAt ℂ (fun y : CZ => eval₂Hom Complex.ofRealHom y p) z := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval₂Hom_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval₂Hom_X']
    exact hp.mul ((ContinuousLinearMap.proj i : CZ →L[ℂ] ℂ).analyticAt _)

theorem poly_real (p : Polynomial21) (x : Z) :
    eval₂Hom Complex.ofRealHom (embed x) p = (eval x p : ℂ) := by
  have eq : eval₂Hom Complex.ofRealHom (embed x) = Complex.ofRealHom.comp (eval x) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [eval₂Hom_X']
  rw [eq]
  rfl

end ThreeBody.BlockLearn.Cell
