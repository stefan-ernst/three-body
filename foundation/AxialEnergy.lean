module

public import AxialSystem
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A sum of nonnegative terms confines both the base and the sides for
all real time, independently of the finite prediction window. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.Axial.Reduced
variable {b : ℝ} {r v z w d : ℝ → ℝ} (h : Reduced b r v z w d)
include h

lemma side_rate (t : ℝ) : HasDerivAt d ((r t*v t+z t*w t)/d t) t := by
  have e (s) : Real.sqrt (r s^2+z s^2) = d s := by
    rw [← h.sq,Real.sqrt_sq (h.side s).le]
  have a := (((h.hr t).fun_pow 2).add ((h.hz t).fun_pow 2)).sqrt
    (by rw [Pi.add_apply,← h.sq]; exact (sq_pos_of_pos (h.side t)).ne')
  simp only [Pi.add_apply,e] at a
  convert! a using 1
  ring

theorem energy (t : ℝ) :
    v t^2 + 3/7*w t^2 + ((r t)⁻¹-1)^2 + 12/7*((r t)⁻¹-(d t)⁻¹) = 3/7*b^2 := by
  let E := fun s => v s^2 + 3/7*w s^2 + ((r s)⁻¹-1)^2 + 12/7*((r s)⁻¹-(d s)⁻¹)
  have rate (s : ℝ) : HasDerivAt E 0 s := by
    have pr := h.pos s
    have pd := h.side s
    have u := (h.hr s).fun_inv pr.ne'
    have a := ((h.hv s).fun_pow 2).add (((h.hw s).fun_pow 2).const_mul (3/7))
    have c := (a.add ((u.sub_const 1).fun_pow 2)).add
      ((u.sub ((h.side_rate s).fun_inv pd.ne')).const_mul (12/7))
    convert! c using 1
    norm_num
    field_simp
    ring
  have eq := is_const_of_deriv_eq_zero (f:=E) (fun s => (rate s).differentiableAt)
    (fun s => (rate s).deriv) t 0
  have d0 : d 0 = 1 := by
    apply (sq_eq_sq₀ (h.side 0).le zero_le_one).mp
    norm_num [h.sq,h.r0,h.z0]
  simpa [E,h.v0,h.w0,h.r0,d0] using eq

theorem bounds (hb : 0 < b) (small : b ≤ 1/256) (t : ℝ) :
    9/10 ≤ r t ∧ r t ≤ d t ∧ d t ≤ 11/10 ∧ |z t| ≤ b ∧ |w t| ≤ b := by
  have pr := h.pos t
  have pd := h.side t
  have rd : r t ≤ d t := le_of_sq_le_sq (by rw [h.sq]; linarith [sq_nonneg (z t)]) pd.le
  have gap := sub_nonneg.mpr (one_div_le_one_div_of_le pr rd)
  rw [one_div,one_div] at gap
  have E := h.energy t
  have a : ((r t)⁻¹-1)^2 ≤ b^2 := by linarith [sq_nonneg (v t),sq_nonneg (w t),sq_nonneg b]
  have c : (r t)⁻¹-(d t)⁻¹ ≤ b^2/4 := by
    linarith [sq_nonneg (v t),sq_nonneg (w t),sq_nonneg ((r t)⁻¹-1)]
  have u := abs_le.mp (abs_le_of_sq_le_sq a hb.le)
  have low : 9/10 ≤ r t := by
    have aux : (r t)⁻¹ ≤ 10/9 := by linarith
    rw [← one_div,div_le_iff₀ pr] at aux
    linarith
  have high : d t ≤ 11/10 := by
    have aux : 10/11 ≤ (d t)⁻¹ := by linarith [pow_le_pow_left₀ hb.le small 2]
    rw [← one_div,le_div_iff₀ pd] at aux
    linarith
  refine ⟨low,rd,high,abs_le_of_sq_le_sq ?_ hb.le,abs_le_of_sq_le_sq ?_ hb.le⟩
  · have i : z t^2 = ((r t)⁻¹-(d t)⁻¹)*(r t*d t*(r t+d t)) := by
      rw [show z t^2 = d t^2-r t^2 by linarith [h.sq t]]
      field_simp
      ring
    have m : r t*d t*(r t+d t) ≤ 4 := by
      have p := rd.trans high
      have l := mul_le_mul p high pd.le (by norm_num)
      linarith only [mul_le_mul l (add_le_add p high) (by positivity) (by norm_num)]
    rw [i]
    linarith only [mul_le_mul_of_nonneg_left m gap,c]
  · linarith [sq_nonneg (v t),sq_nonneg ((r t)⁻¹-1)]

end ThreeBody.Foundation.Axial.Reduced
