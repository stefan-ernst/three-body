module

public import ThreeBody.SpaceNewtonTransportNonlinear
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Solve for a correction and its derivative with zero data at infinity.
Integrating a force bounded by C exp(-6t) twice costs C/36. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.Future
open MeasureTheory Set Real Space
open scoped BoundedContinuousFunction NNReal

def W (t : ℝ) := exp (-6*t)
theorem positive (t : ℝ) : 0 < W t := exp_pos _
theorem cont : Continuous W := by unfold W; fun_prop

def tail (f : ℝ → Triple3) (t : ℝ) := ∫ s in Ioi t, f s

structure Decay (f : ℝ → Triple3) (C : ℝ) : Prop where
  continuous : Continuous f
  bound : ∀ t, ‖f t‖ ≤ C*W t

namespace Decay
variable {f g : ℝ → Triple3} {C D : ℝ} (h : Decay f C)
include h

theorem integrable (t : ℝ) : IntegrableOn f (Ioi t) := by
  exact ((integrableOn_exp_mul_Ioi (by norm_num : (-6:ℝ) < 0) t).const_mul C).mono'
    h.continuous.aestronglyMeasurable (.of_forall h.bound)

theorem deriv (t : ℝ) : HasDerivAt (tail f) (-f t) t := by
  have e : tail f = fun u => tail f 0 - ∫ s in (0:ℝ)..u, f s := by
    funext u
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' (h.integrable 0) (h.integrable u)]
    simp [tail]
  rw [e]
  exact (intervalIntegral.integral_hasDerivAt_right
    (h.continuous.intervalIntegrable _ _) (h.continuous.stronglyMeasurableAtFilter _ _)
    h.continuous.continuousAt).const_sub _

theorem integrate : Decay (tail f) (C/6) := by
  refine ⟨continuous_iff_continuousAt.mpr fun t => (h.deriv t).continuousAt,fun t => ?_⟩
  apply (norm_integral_le_of_norm_le
    ((integrableOn_exp_mul_Ioi (by norm_num : (-6:ℝ) < 0) t).const_mul C)
    (Filter.Eventually.of_forall h.bound)).trans
  rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-6:ℝ) < 0),W]
  exact le_of_eq (by ring)

theorem sub (k : Decay g D) : tail (fun t => f t-g t) = fun t => tail f t-tail g t := by
  funext t
  exact integral_sub (h.integrable t) (k.integrable t)

end Decay

abbrev Ball (R : ℝ) := Metric.closedBall (0 : ℝ →ᵇ Triple3) R

def correction {R : ℝ} (y : ↥(Ball R)) (t : ℝ) := W t • y.val t

theorem size {R : ℝ} (y : ↥(Ball R)) (t : ℝ) : ‖correction y t‖ ≤ R*W t := by
  rw [correction,norm_smul,Real.norm_of_nonneg (positive t).le,mul_comm]
  exact mul_le_mul_of_nonneg_right ((y.val.norm_coe_le_norm t).trans
    (by rw [← dist_zero_right]; exact y.property)) (positive t).le

structure Problem (R : ℝ) where
  nonneg : 0 ≤ R
  F : ↥(Ball R) → ℝ → Triple3
  maps : ∀ y, Decay (F y) (36*R)
  lip : ∀ y z, Decay (fun t => F y t-F z t) (30*dist y z)

namespace Problem
variable {R : ℝ} (p : Problem R)

def step (y : ↥(Ball R)) : ↥(Ball R) := by
  let f := tail (tail (p.F y))
  have hf := (p.maps y).integrate.integrate
  have c : Continuous (fun t => (W t)⁻¹ • f t) :=
    (cont.inv₀ fun t => (positive t).ne').smul hf.continuous
  have b : ∀ t, ‖(W t)⁻¹ • f t‖ ≤ R := by
    intro t
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (positive t).le),
      inv_mul_le_iff₀ (positive t)]
    exact (hf.bound t).trans_eq (by ring)
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ c R b,?_⟩
  rw [Ball,Metric.mem_closedBall,dist_zero_right]
  exact (BoundedContinuousFunction.norm_le p.nonneg).mpr b

theorem contract : ContractingWith (5/6 : ℝ≥0) p.step := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun y z => ?_⟩
  have h := (p.lip y z).integrate.integrate
  rw [(p.maps y).sub (p.maps z),(p.maps y).integrate.sub (p.maps z).integrate] at h
  rw [Subtype.dist_eq]
  apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
  intro t
  change dist ((W t)⁻¹ • tail (tail (p.F y)) t) ((W t)⁻¹ • tail (tail (p.F z)) t) ≤ _
  rw [dist_smul₀,Real.norm_of_nonneg (inv_nonneg.mpr (positive t).le),
    inv_mul_le_iff₀ (positive t),dist_eq_norm]
  exact (h.bound t).trans_eq (by norm_num; ring)

theorem fixed : ∃ y : ↥(Ball R), p.step y = y ∧
    ∀ z : ↥(Ball R), ∀ n : ℕ, dist (p.step^[n] z) y ≤ (5/6:ℝ)^n*(2*R) := by
  let : Nonempty ↥(Ball R) := ⟨⟨0,Metric.mem_closedBall_self p.nonneg⟩⟩
  let : IsClosed (Ball R) := Metric.isClosed_closedBall
  let y := ContractingWith.fixedPoint p.step p.contract
  have eq : p.step y = y := p.contract.fixedPoint_isFixedPt
  refine ⟨y,eq,fun z n => ?_⟩
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply,pow_zero,one_mul,Subtype.dist_eq]
    exact (dist_triangle_right _ _ 0).trans
      (by rw [two_mul]; exact add_le_add z.property y.property)
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 5/6))
    have h := p.contract.2.dist_le_mul (p.step^[n] z) y
    rw [eq] at h
    simpa using h

theorem solve (y : ↥(Ball R)) (fix : p.step y = y) :
    ∀ t, HasDerivAt (correction y) (-(tail (p.F y) t)) t ∧
      HasDerivAt (-(tail (p.F y))) (p.F y t) t ∧ ‖tail (p.F y) t‖ ≤ 6*R*W t := by
  have e : correction y = tail (tail (p.F y)) := by
    funext t
    conv => lhs; rw [← fix]
    exact smul_inv_smul₀ (positive t).ne' _
  intro t
  rw [e]
  exact ⟨(p.maps y).integrate.deriv t,by simpa using ((p.maps y).deriv t).neg,
    ((p.maps y).integrate.bound t).trans_eq (by ring)⟩

end Problem
end ThreeBody.Foundation.Future
