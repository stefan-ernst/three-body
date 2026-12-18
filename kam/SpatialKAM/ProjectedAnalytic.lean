module

public import SpatialKAM.VerticalEntry
public import LeanPool.FixedSunPlanetaryKAM.Planetary.SecularForm.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! TB-73 / TB-79. Joint analytic dependence on the two actions and
four eccentricity coordinates, with the projection direction fixed.
We use LeanPool's actual complex Poincaré chart and separation radius. -/
@[expose] public noncomputable section
namespace SpatialKAM.RPS.Projected
open KAM.Planetary SecularForm Set Real MeasureTheory Filter Topology

abbrev Args := SecularForm.Slow 2

def point (x : Args) (t : Fast) (i : Fin 2) :=
  (poincare 1 1 (![t i,x.1 i],![x.2.1 i,x.2.2 i])).1

def kernel (u : Node) (x : Args) (t : Fast) :=
  project u (point x t 0) * project u (point x t 1) /
    planeLength (point x t 0 - point x t 1)^3

def mean (u : Node) (x : Args) := avg (kernel u x)

def projC (u : Node) (t : Fast) (x : CSlow 2) (i : Fin 2) :=
  (u.1 : ℂ) * (planetC unitData t x i).1 0 + (u.2 : ℂ) * (planetC unitData t x i).1 1

def kernelC (u : Node) (t : Fast) (x : CSlow 2) :=
  projC u t x 0 * projC u t x 1 * (separationC unitData t x 0 1 ^ (-1/2 : ℂ))^3

def meanC (u : Node) (x : CSlow 2) :=
  (2*π)^(-(2:ℤ)) • ∫ t in SecularForm.cell 2, kernelC u t x

variable {a : Fast} {r : ℝ} (ha : a ∈ axes 2) (hr : r < rho unitData a)
include ha hr

theorem restrict {x : Args} (hx : x ∈ realDisc unitData a r) (u : Node) (t : Fast) :
    kernelC u t (inclusion x) = (kernel u x t : ℂ) := by
  have h (i c : Fin 2) : (planetC unitData t (inclusion x) i).1 c = (point x t i c : ℂ) := by
    rw [planetC_inclusion unitData ha hr hx,planetBlock_assemble_slow]
    simp [KAM.Kepler.phaseToC,point,unitData]
  have hp (i) : projC u t (inclusion x) i = (project u (point x t i) : ℂ) := by
    simp only [projC,h,project,Complex.ofReal_add,Complex.ofReal_mul]
  have hs : separationC unitData t (inclusion x) 0 1 =
      (planeSq (point x t 0 - point x t 1) : ℂ) := by
    simp [separationC,planeSq,h]
  rw [kernelC,hp,hp,hs,cpow_planeSq,kernel,div_eq_mul_inv,← inv_pow]
  push_cast
  rfl

theorem restrict_mean {x : Args} (hx : x ∈ realDisc unitData a r) (u : Node) :
    meanC u (inclusion x) = (mean u x : ℂ) := by
  simp only [meanC,mean,avg,restrict ha hr hx,integral_complex_ofReal,Complex.real_smul,smul_eq_mul]
  push_cast
  rfl

theorem analytic_disc (hr0 : 0 < r)
    (sep : ∀ t x, x ∈ polydisc unitData a r → ∀ i j, i < j →
      ((a j-a i)^2 / 2) ≤ (separationC unitData t x i j).re) (u : Node) :
    AnalyticOnNhd ℝ (mean u) (realDisc unitData a r) := by
  have ho : IsOpen (polydisc unitData a r) := by
    rw [polydisc_eq_ball _ _ hr0]; exact Metric.isOpen_ball
  have hp (t i) : DifferentiableOn ℂ (fun x => projC u t x i) (polydisc unitData a r) :=
    ((differentiableOn_planetC_fst unitData ha hr hr0 t i 0).const_mul _).add
      ((differentiableOn_planetC_fst unitData ha hr hr0 t i 1).const_mul _)
  have hc (i) : ContinuousOn (fun z : Fast × CSlow 2 => projC u z.1 z.2 i)
      (univ ×ˢ polydisc unitData a r) :=
    (continuousOn_const.mul (continuousOn_planetC_fst unitData ha hr i 0)).add
      (continuousOn_const.mul (continuousOn_planetC_fst unitData ha hr i 1))
  have hd (t) : DifferentiableOn ℂ (kernelC u t) (polydisc unitData a r) :=
    ((hp t 0).mul (hp t 1)).mul
      (((differentiableOn_separationC unitData ha hr hr0 t 0 1).cpow_const
        fun _ hx => separationC_slit unitData ha sep hx (by decide : (0:Fin 2) < 1)).pow 3)
  have hj : ContinuousOn (fun z : Fast × CSlow 2 => kernelC u z.1 z.2)
      (univ ×ˢ polydisc unitData a r) :=
    ((hc 0).mul (hc 1)).mul (((continuousOn_separationC unitData ha hr 0 1).cpow_const
      fun _ hz => separationC_slit unitData ha sep hz.2 (by decide : (0:Fin 2) < 1)).pow 3)
  have hm : DifferentiableOn ℂ (meanC u) (polydisc unitData a r) :=
    (e_param_cslow ho (f := kernelC u)
      (hj.mono (prod_mono (subset_univ (SecularForm.cell 2)) subset_rfl)) fun t _ => hd t).const_smul
        ((2*π)^(-(2:ℤ)))
  intro x hx
  have h : AnalyticAt ℂ (meanC u) (inclusion x) := KAM.analyticOnNhd_of_differentiableOn ho hm _ hx
  have he : AnalyticAt ℝ (fun y => (meanC u (inclusion y)).re) x :=
    (Complex.reCLM.analyticAt _).comp
      ((h.restrictScalars (𝕜 := ℝ)).comp ((inclusionCLM 2).analyticAt x))
  apply he.congr
  filter_upwards [(isOpen_realDisc unitData a hr0).mem_nhds hx] with y hy
  rw [restrict_mean ha hr hy,Complex.ofReal_re]

omit ha hr

def origin (I : Fast) : Args := (0,I,0)
def direction (z : Phase 3) : Args := (Frame.firstTwo z.2,0,Frame.firstTwo z.1)

theorem analytic {I : Fast} (hi : ∀ i, 0 < I i) (gap : I 0^2 < I 1^2) (u : Node) :
    AnalyticAt ℝ (mean u) (origin I) := by
  let a := fun i => I i ^ 2
  have ha : a ∈ axes 2 := p11c_axes_mem ⟨pow_pos (hi 0) _,gap⟩
  obtain ⟨r,hr0,hr,sep⟩ := exists_radius unitData ha
  have he : SecularForm.action unitData a = I := by
    funext i; simp [SecularForm.action,unitData,a,sqrt_sq (hi i).le]
  apply analytic_disc ha hr hr0 sep
  rw [realDisc,mem_preimage,polydisc_eq_ball _ _ hr0,SecularForm.center,he]
  exact Metric.mem_ball_self hr0

theorem on_line (I : Fast) (z : Phase 3) (s : ℝ) :
    Ray.projectedMean I z s = mean (Ray.pole z) (origin I + s • direction z) := by
  unfold Ray.projectedMean mean
  apply congrArg avg
  funext t
  have h (i : Fin 2) : point (origin I + s • direction z) t i = Ray.pos I z i s t := by
    simp [point,origin,direction,Frame.firstTwo,Ray.pos,ellipse]
  rw [kernel,h,h]
  rfl

def Hessian (I : Fast) (u : Node) := fderiv ℝ (fderiv ℝ (mean u)) (origin I)

theorem projected_hessian {I : Fast} (hi : ∀ i, 0 < I i) (gap : I 0^2 < I 1^2)
    (z : Phase 3) : iteratedDeriv 2 (Ray.projectedMean I z) 0 =
      Hessian I (Ray.pole z) (direction z) (direction z) := by
  let g := fun s : ℝ => origin I + s • direction z
  have he : Ray.projectedMean I z = mean (Ray.pole z) ∘ g := funext (on_line I z)
  have hg : ContDiffAt ℝ 2 g 0 := by unfold g; fun_prop
  have hz : g 0 = origin I := by simp [g]
  have hd : deriv g = fun _ => direction z := by
    funext s
    exact (((hasDerivAt_id' s).smul_const (direction z)).const_add (origin I)).deriv.trans
      (one_smul _ _)
  have h2 : iteratedDeriv 2 g 0 = 0 := by
    rw [iteratedDeriv_succ,iteratedDeriv_one,hd,deriv_const]
  have hf : ContDiffAt ℝ 2 (mean (Ray.pole z)) (g 0) := by
    rw [hz]; exact (analytic hi gap _).contDiffAt
  rw [he,iteratedDeriv_vcomp_two hf hg,hz,h2,map_zero,add_zero,hd,iteratedFDeriv_two_apply]
  rfl

theorem analytic_hessian {I : Fast} (hi : ∀ i, 0 < I i) (gap : I 0^2 < I 1^2)
    (u : Node) : AnalyticAt ℝ (fun J => Hessian J u) I :=
  (analytic hi gap u).fderiv.fderiv.comp
    (show AnalyticAt ℝ origin I from analyticAt_const.prod (analyticAt_id.prod analyticAt_const))

end SpatialKAM.RPS.Projected
