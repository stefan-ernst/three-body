module

public import SpatialKAM.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! TB-73 / TB-79. Exact selection of the zeroth and second Fourier
modes in the pure mutual-inclination term of the Newtonian quartic. -/
@[expose] public noncomputable section
namespace SpatialKAM.RPS
open KAM.Planetary Real MeasureTheory
open SecularForm (cvec sep2 laplaceDef)

def fifthKernel (a b : ℝ) (u : Node) (s t : ℝ) :=
  (project u (cvec s) * project u (cvec t))^2 * ((√(sep2 a b (s-t)))^5)⁻¹

def fifthMode (a b : ℝ) :=
  (b^5)⁻¹ * (laplaceDef (5/2) 0 (a/b) + laplaceDef (5/2) 2 (a/b) / 2)

private theorem second_square (A B C : ℝ) :
    ∫ s in (0 : ℝ)..2*π, (A + (B*cos (2*s) + C*sin (2*s)))^2 =
      (2*π)*(A^2 + (B^2 + C^2)/2) := by
  let X := fun s => B*cos (2*s) + C*sin (2*s)
  let Y := fun s => B*sin (2*s) - C*cos (2*s)
  let K := A^2 + (B^2 + C^2)/2
  let f := fun s => K*s + A*Y s + (X s * Y s)/4
  have hd (s : ℝ) : HasDerivAt f ((A + X s)^2) s := by
    have h : HasDerivAt (fun t : ℝ => 2*t) 2 s := by
      simpa using (hasDerivAt_id' s).const_mul 2
    have hx := (h.cos.const_mul B).add (h.sin.const_mul C)
    have hy := (h.sin.const_mul B).sub (h.cos.const_mul C)
    refine ((((hasDerivAt_id' s).const_mul K).add (hy.const_mul A)).add
      ((hx.mul hy).div_const 4)).congr_deriv ?_
    simp only [K,X,Pi.add_apply,Pi.sub_apply]
    linear_combination -(B^2+C^2)/2 * sin_sq_add_cos_sq (2*s)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (fun s _ => hd s)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [f,K,X,Y,two_mul (2*π),cos_add,sin_add]
  ring

private theorem fifth_diagonal (a b : ℝ) (u : Node) (θ : ℝ) :
    ∫ s in (0 : ℝ)..2*π, fifthKernel a b u s (s-θ) =
      (2*π * action u ^ 2) * ((1 + cos (2*θ)/2) * ((√(sep2 a b θ))^5)⁻¹) := by
  let A := action u * cos θ
  let v := u.1 * cos θ - u.2 * sin θ
  let w := u.1 * sin θ + u.2 * cos θ
  let B := (u.1*v - u.2*w)/2
  let C := (u.1*w + u.2*v)/2
  have he (s : ℝ) : project u (cvec s) * project u (cvec (s-θ)) =
      A + (B*cos (2*s) + C*sin (2*s)) := by
    simp only [project,cvec,Matrix.cons_val_zero,Matrix.cons_val_one,cos_sub,sin_sub,
      A,B,C,v,w,action,sq,cos_two_mul,sin_two_mul]
    linear_combination u.2 * (u.1*sin θ + u.2*cos θ) * sin_sq_add_cos_sq s
  have hs : B^2 + C^2 = action u ^ 2 := by
    simp only [B,C,v,w,action,sq]
    linear_combination (u.1^2 + u.2^2)^2/4 * sin_sq_add_cos_sq θ
  simp only [fifthKernel,sub_sub_cancel,he]
  rw [intervalIntegral.integral_mul_const,second_square,hs,cos_two_mul]
  unfold A
  ring

variable {a b : ℝ} (ha : 0 < a) (hab : a < b)
include ha hab

private theorem fifth_integral (k : ℤ) :
    ∫ θ in (0 : ℝ)..2*π, cos (k*θ) * ((√(sep2 a b θ))^5)⁻¹ =
      (b^5)⁻¹ * ((2*π) * laplaceDef (5/2) k (a/b)) := by
  have hb := ha.trans hab
  unfold laplaceDef
  rw [mul_inv_cancel_left₀ (by positivity : (2*π) ≠ 0),← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have he := SecularForm.sep2_eq_mul (a := a) hb θ
  have hp : 0 < 1 + (a/b)^2 - 2*(a/b)*cos θ := by
    have h := SecularForm.sep2_pos ha hab θ
    rw [he] at h
    exact (mul_pos_iff_of_pos_left (pow_pos hb 2)).mp h
  have es : (√(1 + (a/b)^2 - 2*(a/b)*cos θ))^5 =
      (1 + (a/b)^2 - 2*(a/b)*cos θ)^(5/2 : ℝ) := by
    rw [sqrt_eq_rpow,← rpow_natCast,← rpow_mul hp.le]
    norm_num
  rw [he,sqrt_mul (sq_nonneg b),sqrt_sq hb.le,mul_pow,mul_inv,rpow_neg hp.le,← es]
  ring

theorem fifth_continuous (u : Node) : Continuous (Function.uncurry (fifthKernel a b u)) := by
  have hp : Continuous (fun s => project u (cvec s)) := by simp [project,cvec]; fun_prop
  exact (((hp.comp continuous_fst).mul (hp.comp continuous_snd)).pow 2).mul
    ((((SecularForm.continuous_sep2 a b).comp (continuous_fst.sub continuous_snd)).sqrt.pow 5).inv₀
      fun _ => pow_ne_zero _ (sqrt_pos.mpr (SecularForm.sep2_pos ha hab _)).ne')

theorem fifth_average (u : Node) :
    SecularForm.avg (fun t : Fast => fifthKernel a b u (t 0) (t 1)) =
      action u ^ 2 * fifthMode a b := by
  have hc := fifth_continuous ha hab u
  have hg : Continuous (fun t : Fast => fifthKernel a b u (t 0) (t 1)) :=
    hc.comp (f := fun t : Fast => (t 0,t 1)) ((continuous_apply 0).prodMk (continuous_apply 1))
  have hp (s : ℝ) : Function.Periodic (fifthKernel a b u s) (2*π) := by
    intro t
    simp [fifthKernel,cvec,sep2,← sub_sub]
  let f := fun θ => ((√(sep2 a b θ))^5)⁻¹
  have hf : Continuous f := ((SecularForm.continuous_sep2 a b).sqrt.pow 5).inv₀
    fun _ => pow_ne_zero _ (sqrt_pos.mpr (SecularForm.sep2_pos ha hab _)).ne'
  have hi := hf.intervalIntegrable (μ := volume) 0 (2*π)
  have hj : IntervalIntegrable (fun θ => cos (2*θ)*f θ) volume 0 (2*π) :=
    ((by fun_prop : Continuous fun θ : ℝ => cos (2*θ)).mul hf).intervalIntegrable _ _
  have hz := fifth_integral ha hab 0
  have ht := fifth_integral ha hab 2
  norm_num at hz ht
  have split (θ : ℝ) : (1 + cos (2*θ)/2) * f θ = f θ + (1/2)*(cos (2*θ)*f θ) := by ring
  unfold SecularForm.avg
  rw [SecularForm.integral_cell_two hg.continuousOn]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [SecularForm.torus_reduce hc hp]
  simp_rw [fifth_diagonal,intervalIntegral.integral_const_mul]
  unfold f at split
  simp_rw [split]
  rw [intervalIntegral.integral_add hi (hj.const_mul _),intervalIntegral.integral_const_mul]
  unfold f
  rw [hz,ht]
  norm_num [fifthMode]
  field_simp

end SpatialKAM.RPS
