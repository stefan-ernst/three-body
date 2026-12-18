module

public import ThreeBody.PredictionRebase
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-73. If the offset coordinates vanish on the physical graph,
the chart automatically represents the required launch tangents. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Filter Topology Metric Set
open Chart (CZ)

def OnGraph (μ : ℚ) (K : Five → Relative) (P : Five → CZ → Frame) : Prop :=
  ∀ t, ∀ᶠ y in 𝓝 (reference μ (K t)), (P t (regraph 0 y)).2.2 = 0

variable {μ : ℚ} {K : Five → Relative} {w : Five} {J : CTrack →L[ℂ] Sliding}
    {D : Five → Frame → CZ} {P : Five → CZ → Frame} {ρ : ℝ}

theorem reference_bound (image : PeriodicImage (angles μ 0 K)) (turn : Turns μ K w) :
    ∃ L : ℝ, ∀ t, ‖fderiv ℝ (regraph 0) (reference μ (K t))‖ ≤ L ∧
      ContDiffAt ℝ 2 (regraph 0) (reference μ (K t)) := by
  let G := fun t => reference μ (K t)
  have eq : angles μ 0 K = G := by funext t i; simp [G,angles,scaled]
  rw [eq] at image
  have compact : IsCompact (range G) := by
    rw [image.cube]
    exact isCompact_Icc.image
      (continuous_iff_continuousAt.mpr fun t => (image.analytic t).continuousAt)
  have smooth (t) : ContDiffAt ℝ 2 (regraph 0) (G t) := by
    apply regraph_smooth
    simpa only [zero_smul,add_zero] using! (turn t).apart 0 (mem_univ _)
  have cont : ContinuousOn (fderiv ℝ (regraph 0)) (range G) := by
    rintro _ ⟨t,rfl⟩
    exact ((smooth t).continuousAt_fderiv (by norm_num)).continuousWithinAt
  obtain ⟨L,h⟩ := (compact.image_of_continuousOn cont).isBounded.exists_norm_le
  exact ⟨L,fun t => ⟨h _ (mem_image_of_mem _ (mem_range_self t)),smooth t⟩⟩

theorem Atlas.aligned (a : Atlas μ K J D P ρ) (graph : OnGraph μ K P)
    (image : PeriodicImage (angles μ 0 K)) (turn : Turns μ K w) (k : ℕ) :
    ∃ M : ℝ, ∀ t, Aligned k (reference μ (K t)) (D t) M := by
  obtain ⟨L,bd⟩ := reference_bound image turn
  have hp := a.pos
  refine ⟨ρ⁻¹*L,fun t u => ?_⟩
  let x := reference μ (K t)
  let g := regraph 0
  have fixed : g x = base μ K t := by
    funext i
    simp [g,x,reference,base,regraph,inputPoint,scaled]
    rfl
  have dg : DifferentiableAt ℝ g x := (bd t).2.differentiableAt (by norm_num)
  have dp := (a.inverse t (g x) (by rw [fixed]; exact mem_closedBall_self (by positivity))).differentiableAt
  have p0 : P t (g x) = 0 := by
    rw [fixed,← a.origin t,a.left t 0 (by simpa using hp.le)]
  have dd := (a.chart t (P t (g x)) (by rw [p0]; exact mem_closedBall_self (by positivity))).differentiableAt
  have dp' := dp.hasFDerivAt.restrictScalars ℝ
  have dy := dp'.comp x dg.hasFDerivAt
  let y := fderiv ℂ (P t) (g x) (fderiv ℝ g x u)
  refine ⟨y,?_,?_,?_⟩
  · have same := (hasFDerivAt_const (𝕜 := ℝ) (0:Offset) x).congr_of_eventuallyEq (graph t)
    exact DFunLike.congr_fun (dy.snd.snd.unique same) u
  · have sub : closedBall (g x) ρ ⊆ closedBall (base μ K t) (2*ρ) := by
      rw [fixed]
      exact closedBall_subset_closedBall (by linarith)
    have est := Chart.derivative_bound zero_le_one hp 1 (by simp : (1:ℕ)*ρ ≤ ρ)
      ((a.inverse t).mono sub) (fun w hw => a.cap _ _ (mem_closedBall_iff_norm.mp (sub hw)))
    rw [norm_iteratedFDeriv_one,pow_one,one_mul] at est
    apply ((fderiv ℂ (P t) (g x)).le_opNorm _).trans
    rw [mul_assoc]
    exact mul_le_mul est (((fderiv ℝ g x).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (bd t).1 (norm_nonneg _))) (norm_nonneg _) (by positivity)
  · have near : D t ∘ P t ∘ g =ᶠ[𝓝 x] g := by
      filter_upwards [dg.continuousAt.eventually (closedBall_mem_nhds (g x) hp)] with w hw
      rw [fixed] at hw
      exact a.right _ _ (mem_closedBall_iff_norm.mp hw)
    have der := ((dd.hasFDerivAt.restrictScalars ℝ).comp x dy).unique
      (dg.hasFDerivAt.congr_of_eventuallyEq near)
    rw [p0] at der
    have scale : g = fun z => (2:ℂ)^k • regraph k z := by
      funext z i
      simp [g,regraph,inputPoint,scaled]
      field_simp
    have diff := (regraph_smooth k (x := x) (by
      simpa only [zero_smul,add_zero] using! (turn t).apart 0 (mem_univ _))).differentiableAt
        (by norm_num)
    have deriv := diff.hasFDerivAt.const_smul ((2:ℂ)^k)
    change HasFDerivAt (fun z => (2:ℂ)^k • regraph k z) _ x at deriv
    rw [← scale] at deriv
    exact (DFunLike.congr_fun der u).trans (DFunLike.congr_fun deriv.fderiv u)

end ThreeBody.PredictionTarget
