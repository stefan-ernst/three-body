module

public import ThreeBody.ChartDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-73. At the fifth-root horizon the quadratic Cauchy remainder
fits the tracking allowance. Only the tangent part of the launch
displacement needs a linear-in-time derivative bound. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open PlanetaryBlocks Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {f : E → E} {x v w : E} {R M : ℝ}

omit [CompleteSpace E] in
theorem quadratic_tail {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} (hr : 0 < R) (hm : 0 ≤ M)
    (hol : AnalyticOnNhd ℂ f (closedBall x R))
    (bound : ∀ z ∈ closedBall x R, ‖f z‖ ≤ M)
    {q : ℝ} (hq : 0 < q) (half : q ≤ 1/2) (small : ‖v‖ ≤ q*R) :
    ‖f (x+v) - f x - fderiv ℂ f x v‖ ≤ 2*M*q^2 := by
  let g := fun t : ℂ => f (x+t • v)
  have room : q⁻¹ * ‖v‖ ≤ R := (inv_mul_le_iff₀ hq).mpr small
  have line := Chart.line_hol hol room
  have one : (1:ℂ) ∈ ball 0 q⁻¹ := by
    rw [mem_ball_zero_iff,norm_one,one_lt_inv₀ hq]
    linarith
  have sum : HasSum (coeff g) (g 1) := by
    simpa [g,coeff] using! Complex.hasSum_taylorSeries_on_ball line.differentiableOn one
  have est (j) : ‖coeff g j‖ ≤ M*q^j := by
    rw [← inv_inv q,inv_pow,← div_eq_mul_inv]
    apply coefficient (by positivity) line
    intro z hz
    have e : ‖z‖ = q⁻¹ := by simpa [mem_sphere_iff_norm] using hz
    exact bound _ (by simpa [mem_closedBall_iff_norm,norm_smul,e] using room)
  have dx := (hol x (mem_closedBall_self hr.le)).differentiableAt.hasFDerivAt
  have dg : HasDerivAt g (fderiv ℂ f x v) 0 := by
    have d : HasDerivAt (fun t : ℂ => x + t • v) v 0 := by
      simpa using (((hasDerivAt_id' (0:ℂ)).smul_const v).const_add x)
    exact HasFDerivAt.comp_hasDerivAt _ (by simpa using dx) d
  have first : (∑ j ∈ Finset.range 2, coeff g j) = f x + fderiv ℂ f x v := by
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,coeff,
      iteratedDeriv_zero,iteratedDeriv_one,dg.deriv]
    simp [g]
  rw [sub_sub, norm_sub_rev,← first]
  have e := norm_sub_le_of_geometric_bound_of_hasSum (by linarith : q < 1) est sum 2
  rw [show g 1 = f (x+v) by simp [g]] at e
  apply e.trans
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left half (by positivity : 0 ≤ M*q^2)]

def driftCost (M A L K : ℝ) := 2*M*(A*L)^2 + M*A*K + K

/-- `S` is the grid denominator and `H` is physical duration.
`v` is the true chord, `w` its first-order approximation. -/
theorem chord_bound {H S A L K : ℝ} (hH : 1 ≤ H) (h5 : H^5 ≤ S)
    (hm : 0 ≤ M) (ha : 0 < A) (hl : 0 < L) (hk : 0 ≤ K)
    (room : 2*A*L ≤ H^2)
    (hol : AnalyticOnNhd ℂ f (closedBall x ((1/A)/H^3)))
    (bound : ∀ z ∈ closedBall x ((1/A)/H^3), ‖f z‖ ≤ M)
    (start : ‖v‖ ≤ L/S) (bend : ‖v-w‖ ≤ K/S^2)
    (tangent : ‖fderiv ℂ f x w‖ ≤ K*H/S) :
    ‖f (x+v) - f x‖ ≤ driftCost M A L K * H/S := by
  have hp := zero_lt_one.trans_le hH
  have hs := (pow_pos hp 5).trans_le h5
  let q := A*L*H^3/S
  have qp : 0 < q := by unfold q; positivity
  have half : q ≤ 1/2 := by
    unfold q
    rw [div_le_div_iff₀ hs (by norm_num),one_mul]
    exact le_trans (le_of_eq (by ring) : A*L*H^3*2 ≤ 2*A*L*H^3)
      ((mul_le_mul_of_nonneg_right room (by positivity : 0 ≤ H^3)).trans (by
        rw [← pow_add]; exact h5))
  have tail := quadratic_tail (by positivity) hm hol bound qp half
    (start.trans_eq (by unfold q; field_simp))
  have err : 2*M*q^2 ≤ 2*M*(A*L)^2*H/S := by
    unfold q
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ M*A^2*L^2)]
  have df : ‖fderiv ℂ f x‖ ≤ M*A*H^3 := by
    have e := Chart.derivative_bound hm (by positivity : 0 < (1/A)/H^3) 1
      (by simp) hol bound
    rw [norm_iteratedFDeriv_one,pow_one] at e
    exact e.trans_eq (by field_simp)
  have off : ‖fderiv ℂ f x (v-w)‖ ≤ M*A*K*H/S := by
    apply ((fderiv ℂ f x).le_opNorm _).trans
    apply (mul_le_mul df bend (norm_nonneg _) (by positivity)).trans
    have h2 := (pow_le_pow_right₀ hH (show 2 ≤ 5 by decide)).trans h5
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ M*K)]
  rw [map_sub] at off
  exact (norm_le_norm_sub_add _ (fderiv ℂ f x v)).trans
    ((add_le_add (tail.trans err) ((norm_le_norm_sub_add _ _).trans (add_le_add off tangent))).trans_eq
      (by unfold driftCost; ring))

end ThreeBody.PredictionTarget
