module

public import SpatialKAM.RadialTrace
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The limiting diagonal entries of the desingularized trace Hessian. -/
@[expose] public noncomputable section
namespace SpatialKAM.RPS.Hierarchy
open KAM.Planetary KAM.Kepler SecularForm Real Set Topology MeasureTheory

theorem circle_sq (x : Fast) :
    ∫ t in (0:ℝ)..2*π, planeDot x (orbitalUnit t)^2 = π * planeLength x ^ 2 := by
  have e (t : ℝ) : planeDot x (orbitalUnit t)^2 =
      x 0 ^ 2 * cos t ^ 2 + (2*x 0*x 1) * (cos t * sin t) + x 1 ^ 2 * sin t ^ 2 := by
    simp [planeDot_fin2,orbitalUnit]; ring
  simp_rw [e]
  rw [quad_integral,planeLength_sq,planeSq_fin2]

theorem inner_circle (x : Fast) :
    ∫ t in (0:ℝ)..2*π, divided 0 x (orbit 0 t) = 3*π * planeLength x ^ 2 := by
  have hd (t) : planeLength (orbitalUnit t) = 1 := by
    simp [planeLength,planeSq_fin2,orbitalUnit,cos_sq_add_sin_sq]
  have he (t) : divided 0 x (orbit 0 t) = 3 * planeDot x (orbitalUnit t)^2 := by
    rw [circular,at_zero _ (by rw [hd]; exact one_pos),hd,one_pow,div_one]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,circle_sq,mul_assoc]

theorem outer_circle {y : Fast} (hy : 0 < planeLength y) :
    ∫ t in (0:ℝ)..2*π, divided 0 (orbit 0 t) y = 3*π * (1/planeLength y ^ 3) := by
  have he (t) : divided 0 (orbit 0 t) y =
      3 * planeDot y (orbitalUnit t)^2 / planeLength y ^ 5 := by
    rw [circular,at_zero _ hy]; simp [planeDot_fin2,mul_comm]
  simp_rw [he]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,circle_sq]
  field_simp

private theorem swap {g : Fast → ℝ} (h : Continuous g) :
    ∫ t in SecularForm.cell 2, g t =
      ∫ t in (0:ℝ)..2*π, ∫ s in (0:ℝ)..2*π, g ![s,t] := by
  rw [integral_cell_two h.continuousOn]
  refine intervalIntegral_intervalIntegral_swap ?_
  have hc : Continuous (Function.uncurry fun s t : ℝ => g ![s,t]) := by
    refine h.comp (f := fun p : ℝ × ℝ => ![p.1,p.2]) (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  apply (hc.continuousOn.integrableOn_compact
    ((isCompact_Icc (a := (0:ℝ)) (b := 2*π)).prod (isCompact_Icc (a := (0:ℝ)) (b := 2*π)))).mono_set
  rw [uIoc_of_le (by positivity : (0:ℝ) ≤ 2*π)]
  exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

def vec (inner : Bool) : Fast := if inner then ![1,0] else ![0,1]

theorem axis_mean (b : Bool) {s : ℝ} (hs : |s| < 1/2) :
    potential (0,s • vec b) = (2*π)^(-(2:ℤ)) * (3*π * radial b s) := by
  have h : ((0:ℝ),s • vec b) ∈ region := by
    cases b <;> simpa [region,vec] using hs
  have hc := continuous_integrand h
  rw [potential,avg,smul_eq_mul]
  congr 1
  cases b
  · rw [swap hc]
    have hd (t) : 0 < planeLength (orbit s t) := lt_trans (by norm_num) (bounds hs t).1
    simp only [integrand,vec,Bool.false_eq_true,ite_false,Pi.smul_apply,smul_eq_mul,
      Matrix.cons_val_zero,Matrix.cons_val_one,mul_zero,mul_one,outer_circle (hd _)]
    rw [intervalIntegral.integral_const_mul]
    rfl
  · rw [integral_cell_two hc.continuousOn]
    simp only [integrand,vec,ite_true,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero,
      Matrix.cons_val_one,mul_zero,mul_one,inner_circle]
    rw [intervalIntegral.integral_const_mul]
    rfl

def B (a : ℝ) (v : Fast) :=
  fderiv ℝ (fderiv ℝ potential) (a,0) (0,v) (0,v)

theorem continuous_B (v : Fast) : ContinuousAt (fun a => B a v) 0 := by
  have hc := smooth_potential (w := (0,0)) (by norm_num [region])
  have h := (hc.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv (by norm_num)
  exact ((h.comp (f := fun a => (a,0)) (continuousAt_id.prodMk continuousAt_const)).clm_apply
    continuousAt_const).clm_apply continuousAt_const

theorem B_eq {a : ℝ} (ha : |a| < 1/4) (v : Fast) :
    B a v = iteratedDeriv 2 (fun s : ℝ => potential (a,s • v)) 0 := by
  let g := fun s : ℝ => (a,s • v)
  have hg : ContDiffAt ℝ 2 g 0 := by unfold g; fun_prop
  have hd : deriv g = fun _ => (0,v) := by
    funext s
    exact ((hasDerivAt_const s a).prodMk ((hasDerivAt_id' s).smul_const v)).deriv.trans
      (by rw [one_smul])
  have h2 : iteratedDeriv 2 g 0 = 0 := by
    rw [iteratedDeriv_succ,iteratedDeriv_one,hd,deriv_const]
  have hf : ContDiffAt ℝ 2 potential (g 0) :=
    smooth_potential (by simpa [region,g] using ha)
  change _ = iteratedDeriv 2 (potential ∘ g) 0
  rw [iteratedDeriv_vcomp_two hf hg,h2,map_zero,add_zero,hd,iteratedFDeriv_two_apply,
    show g 0 = (a,0) by simp [g]]
  rfl

theorem diagonal (b : Bool) : B 0 (vec b) = 9/2 := by
  have he : (fun s : ℝ => potential (0,s • vec b)) =ᶠ[𝓝 0]
      fun s => (2*π)^(-(2:ℤ)) * (3*π * radial b s) :=
    (continuous_abs.continuousAt.eventually (gt_mem_nhds
      (by norm_num : |(0:ℝ)| < 1/2))).mono fun _ hs => axis_mean b hs
  rw [B_eq (by norm_num),he.iteratedDeriv_eq 2,iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field,radial_jet]
  norm_num
  field_simp
  ring

end SpatialKAM.RPS.Hierarchy
