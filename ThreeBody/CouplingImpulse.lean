module

public import ThreeBody.CouplingSeries
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A closed-form check on the first variation of the outgoing velocity.
Use r=t/(1+t); the inverse-square factor cancels the Jacobian. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape.Coupling
open Filter Topology Set

private def ratio (a b r : ℝ) := (a+b*r)/leg (1+2*r) (1+6*r)

private theorem dratio (a b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (ratio a b)
      ((2*b-8*a+(8*b-40*a)*r)/leg (1+2*r) (1+6*r)^3) r := by
  have hp : 0 < (1+2*r)^2+(1+6*r)^2 := by positivity
  have d := (((line_deriv 1 2 r).fun_pow 2).fun_add ((line_deriv 1 6 r).fun_pow 2)).sqrt hp.ne'
  apply ((line_deriv a b r).fun_div d (Real.sqrt_pos.mpr hp).ne').congr_deriv
  unfold leg
  push_cast
  field_simp
  rw [mul_comm r 6,Real.sq_sqrt hp.le]
  ring

private def impulse (r : ℝ) : V :=
  (↑(0-(1/4:ℝ)*r/(1+2*r)-ratio (1/4) (3/2) r), ↑(-3*ratio (-1/4) (-1/2) r))

private theorem dimpulse {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt impulse (F (↑(1+2*r:ℝ),↑(1+6*r:ℝ))) r := by
  have x := (impulse_deriv 0 (1/4) 2 (by norm_num) hr).fun_sub (dratio (1/4) (3/2) hr)
  have y := (dratio (-1/4) (-1/2) hr).const_mul (-3)
  have e := real_force 1 (1+2*r) (1+6*r)
  rw [Complex.ofReal_one,one_smul] at e
  rw [e]
  apply (HasDerivAt.prodMk x.ofReal_comp y.ofReal_comp).congr_deriv
  apply Prod.ext <;> simp only [fx,fy,div_eq_mul_inv,mul_inv] <;> congr 1 <;> ring

private def ballistic (s : ℝ) := acc 1 (fun _ => free) s

private theorem integrate {t : ℝ} (ht : 0 ≤ t) :
    prim ballistic t = impulse (t/(1+t))-impulse 0 := by
  have d (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt (fun s => impulse (s/(1+s))) (ballistic s) s := by
    rw [uIcc_of_le ht] at hs
    have h := hs.1
    have dr : HasDerivAt (fun s : ℝ => s/(1+s)) (((1+s)^2)⁻¹) s := by
      have i := hasDerivAt_id' s
      apply (i.fun_div (i.const_add 1) (by positivity)).congr_deriv
      ring
    have p : pos (fun _ => free) s = (↑(1+2*(s/(1+s)):ℝ),↑(1+6*(s/(1+s)):ℝ)) := by
      have nz : 1+(s:ℂ) ≠ 0 := by exact_mod_cast (show (1:ℝ)+s ≠ 0 by positivity)
      rw [pos,prim,intervalIntegral.integral_const,sub_zero]
      apply Prod.ext <;> simp only [free,start,Prod.smul_fst,Prod.smul_snd,
        Prod.fst_add,Prod.snd_add,Complex.real_smul] <;> push_cast <;> field_simp <;> ring
    rw [ballistic,acc,p,one_smul]
    exact (dimpulse (frac h).1).scomp s dr
  have c : ContinuousOn ballistic ray :=
    (good 0 (physical one_pos le_rfl)).reg.cont_acc 1
  simpa [prim] using intervalIntegral.integral_eq_sub_of_hasDerivAt d (onArc c le_rfl ht)

private theorem one_step (t : ℝ) :
    coeff (fun z => iterate 1 z t) 1 = prim ballistic t := by
  have e : (fun z => iterate 1 z t) = fun z => free + z • prim ballistic t := by
    funext z
    rw [iterate,iterate,step,prim,prim,← intervalIntegral.integral_smul]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    change acc z (fun _ => free) s = z • ballistic s
    rw [ballistic,acc,acc,one_smul,smul_comm]
  rw [e,coeff,iteratedDeriv_one,(((hasDerivAt_id' (0:ℂ)).smul_const
    (prim ballistic t)).const_add free).deriv]
  simp

/-- The first nonconstant term is a straight-line impulse, from launch to
infinity, rather than an incoming-to-outgoing scattering angle. -/
theorem first_impulse : coeff speed 1 =
    (↑(-1/12-(7/4)/Real.sqrt 58+(1/4)/Real.sqrt 2 : ℝ),
     ↑((9/4)/Real.sqrt 58-(3/4)/Real.sqrt 2 : ℝ)) := by
  have top : Tendsto (fun t : ℝ => 1+t) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_id
  have r : Tendsto (fun t : ℝ => t/(1+t)) atTop (𝓝 1) := by
    have l := (top.const_div_atTop 1).const_sub 1
    rw [sub_zero] at l
    apply l.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    field_simp
    ring
  have lim : Tendsto (fun t : ℝ => prim ballistic t) atTop (𝓝 (coeff speed 1)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (top.const_div_atTop 8).div_const 2)
      (Eventually.of_forall fun _ => norm_nonneg _)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simpa only [one_step,pow_one] using (recover_speed 1 ht).1
  have eq := tendsto_nhds_unique lim
    ((((dimpulse zero_le_one).continuousAt.tendsto.comp r).sub_const (impulse 0)).congr'
      ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => (integrate ht).symm))
  rw [eq]
  apply Prod.ext <;> simp only [impulse,ratio,leg,Prod.fst_sub,Prod.snd_sub,← Complex.ofReal_sub]
  all_goals
    apply congrArg Complex.ofReal
    norm_num
  ring

end ThreeBody.Escape.Coupling
