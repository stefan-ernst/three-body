module

public import ThreeBody.CouplingTail
public import ThreeBody.EscapeLog
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Identify the holomorphic functions on the physical coupling interval. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape.Coupling
open Set Filter Topology Metric
variable {μ t : ℝ}

theorem physical (hm : 0 < μ) (hμ : μ ≤ 1) : (μ:ℂ) ∈ D := by
  rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm]
  linarith

private def liftV (f : Flight μ) (s : ℝ) : V := (f.u s,f.v s)

private theorem lift_cont (f : Flight μ) : ContinuousOn (liftV f) ray :=
  fun t ht => (HasDerivAt.prodMk (f.du t ht).ofReal_comp
    (f.dv t ht).ofReal_comp).continuousAt.continuousWithinAt

private theorem lift_pos (f : Flight μ) (ht : 0 ≤ t) :
    start + prim (liftV f) t = ((f.x t:ℂ),(f.y t:ℂ)) := by
  have d (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt (fun r => ((f.x r:ℂ),(f.y r:ℂ))) (liftV f s) s := by
    rw [uIcc_of_le ht] at hs
    exact (f.dx s hs.1).ofReal_comp.prodMk (f.dy s hs.1).ofReal_comp
  rw [prim,intervalIntegral.integral_eq_sub_of_hasDerivAt d (onArc (lift_cont f) le_rfl ht)]
  simp [start,f.x0,f.y0]

private theorem normalized (f : Flight μ) (ht : 0 ≤ t) :
    pos (liftV f) t = (↑(f.x t/(1+t)),↑(f.y t/(1+t))) := by
  rw [pos,lift_pos f ht]
  ext <;> simp [Complex.real_smul,div_eq_mul_inv,mul_comm]

private theorem regular (f : Flight μ) (hm : 0 < μ) (hμ : μ ≤ 1) : Regular (liftV f) := by
  have b (s : ℝ) (hs : 0 ≤ s) := force_bounds hm (by positivity : 0 < 1+s)
    (f.xb s hs).1 (by linarith [f.yb s hs] : 1+s ≤ f.y s)
  have v (s : ℝ) (hs : 0 ≤ s) : 4 ≤ f.v s ∧ f.v s ≤ 7 := by
    have a := velocity_bounds (b:=3*μ) (by positivity) f.dv
      (fun r hr => by simpa only [neg_mul] using (b r hr).2) hs
    constructor <;> linarith [f.v0]
  refine ⟨lift_cont f,fun s hs => ?_,fun s hs => ?_⟩
  · have y := compare f.dy (fun r _ => line_deriv 1 7 r) (by simp [f.y0])
      (fun r hr => (v r hr).2) hs
    have aux (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (ax : x ≤ 10) (ay : y ≤ 10) :
        Safe ((x:ℂ),(y:ℂ)) := by
      have px : 0 ≤ x := by linarith
      have py : 0 ≤ y := by linarith
      constructor
      · simpa [Complex.norm_real,abs_of_nonneg px]
      · simp [legSq,sq]; nlinarith
      · simp [Prod.norm_def,Complex.norm_real,abs_of_nonneg px,abs_of_nonneg py,ax,ay]
    rw [normalized f hs]
    apply aux <;> first | rw [le_div_iff₀ (by positivity)] | rw [div_le_iff₀ (by positivity)]
    all_goals linarith [f.xb s hs,f.yb s hs]
  · have a := compare f.du (fun r _ => hasDerivAt_const r (3:ℝ)) f.u0.le
      (fun r hr => (b r hr).1.2.trans (div_nonpos_of_nonpos_of_nonneg
        (by linarith) (by positivity))) hs
    simp only [liftV,Prod.norm_def,Complex.norm_real,Real.norm_eq_abs]
    apply max_le <;> apply abs_le.mpr <;> constructor <;> linarith [f.ub s hs,v s hs]

theorem real_force (μ x y : ℝ) :
    (μ:ℂ) • F ((x:ℂ),(y:ℂ)) = ((fx μ x y:ℂ),(fy μ x y:ℂ)) := by
  have e : L ((x:ℂ),(y:ℂ)) = (leg x y:ℂ) := by
    simp only [L,legSq,Complex.sqrt,leg,Real.sqrt_eq_rpow,
      Complex.ofReal_cpow (by positivity : 0 ≤ x^2+y^2)]
    push_cast
    simp
  apply Prod.ext <;> simp only [F,fx,fy,Prod.smul_fst,Prod.smul_snd,e,smul_eq_mul]
  all_goals push_cast; ring

theorem real_velocity (f : Flight μ) (hm : 0 < μ) (hμ : μ ≤ 1) (ht : 0 ≤ t) :
    velocity μ t = ((f.u t:ℂ),(f.v t:ℂ)) := by
  have h := regular f hm hμ
  apply identify (physical hm hμ) h _ ht
  intro s hs
  have d (r : ℝ) (hr : r ∈ uIcc 0 s) : HasDerivAt (liftV f) (acc μ (liftV f) r) r := by
    rw [uIcc_of_le hs] at hr
    have p : 0 < 1+r := by linarith [hr.1]
    have nz : 1+(r:ℂ) ≠ 0 := by exact_mod_cast p.ne'
    rw [acc,normalized f hr.1,real_force]
    apply (HasDerivAt.prodMk (f.du r hr.1).ofReal_comp (f.dv r hr.1).ofReal_comp).congr_deriv
    have l : leg (f.x r/(1+r)) (f.y r/(1+r)) = leg (f.x r) (f.y r)/(1+r) := by
      unfold leg
      rw [div_pow,div_pow,← add_div,Real.sqrt_div (by positivity),Real.sqrt_sq p.le]
    apply Prod.ext <;> simp only [fx,fy,l,Prod.smul_fst,Prod.smul_snd,Complex.real_smul]
    all_goals
      push_cast
      simp only [div_eq_mul_inv,mul_inv]
      field_simp
  rw [step,prim,intervalIntegral.integral_eq_sub_of_hasDerivAt d (onArc (h.cont_acc μ) le_rfl hs)]
  simp [free,liftV,f.u0,f.v0]

theorem real_position (f : Flight μ) (hm : 0 < μ) (hμ : μ ≤ 1) (ht : 0 ≤ t) :
    start + prim (velocity μ) t = ((f.x t:ℂ),(f.y t:ℂ)) := by
  rw [← lift_pos f ht]
  exact congrArg (start + ·) (intervalIntegral.integral_congr fun s hs =>
    real_velocity f hm hμ (by rw [uIcc_of_le ht] at hs; exact hs.1))

theorem scattering (f : Flight μ) (hm : 0 < μ) (hμ : μ ≤ 1) :
    ∃ c d A : ℝ, Tendsto f.u atTop (𝓝 c) ∧ Tendsto f.v atTop (𝓝 d) ∧
      speed μ = ((c:ℂ),(d:ℂ)) ∧ (pull μ).1 = (fx μ c d:ℂ) ∧
      2*(offset μ).1 = (A:ℂ) ∧
      ∀ t ≥ 0, |f.base t - (A+2*c*t-2*fx μ c d*Real.log (1+t))| ≤
        96*μ*((2+Real.log (1+t))/(1+t)) := by
  obtain ⟨c,d,A,hc,hd,lim,b⟩ := f.log_prediction hm hμ
  have hz := physical hm hμ
  have sp : speed μ = ((c:ℂ),(d:ℂ)) := by
    apply tendsto_nhds_unique (speed_limit.1.tendsto_at hz)
    apply (((Complex.continuous_ofReal.tendsto _).comp hc).prodMk_nhds
      ((Complex.continuous_ofReal.tendsto _).comp hd)).congr'
    exact (eventually_ge_atTop (0:ℝ)).mono fun _ ht => (real_velocity f hm hμ ht).symm
  have pu : (pull μ).1 = (fx μ c d:ℂ) := by rw [pull,sp,real_force]
  refine ⟨c,d,A,hc,hd,sp,pu,?_,b⟩
  have l := (offset_limit.1.tendsto_at hz).fst_nhds.const_mul 2
  have l' := (Complex.continuous_ofReal.tendsto _).comp (lim.add_const A)
  rw [zero_add] at l'
  apply tendsto_nhds_unique l (l'.congr' _)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  simp only [Function.comp_apply,bias,real_position f hm hμ hs,Prod.fst_add,Prod.fst_sub,
    Prod.smul_fst,Complex.real_smul,pu,sp,f.base_eq hs]
  push_cast
  ring

end ThreeBody.Escape.Coupling
