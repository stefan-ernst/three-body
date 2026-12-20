module

public import ThreeBody.KickWindow
public import ThreeBody.TriangleSpectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-163 / R17f. Retain the slow module at a vanishing quartic split. -/
@[expose] public noncomputable section
namespace ThreeBody.ResonanceLayer
open Set

/-- Independent check on the restricted mixed coefficient. Combine
the constant vertical correction and the two first sidebands, before
converting horizontal cosine amplitude to canonical action. -/
theorem sidebands {u b : ℝ} (hu : 0 < u) (lt : u < 1)
    (mass : 27*b = 4*u*(1-u)) :
    let m := (2*u+6*b)/(4*u+3)
    let n := 3*m^2+16*u*(1-4*b)/(4*u+3)^2;
    -3*m+9*n/(2*(4-u)) = -32*u*(1-u)/(3*(4-u)*(4*u+3)) := by
  intro m n
  unfold n m
  have a : 0 < 4-u := by linarith
  rw [show b = 4*u*(1-u)/27 by linarith]
  field_simp
  ring

/-- In the restricted limit `x` is the larger positive shape frequency
and `y` the smaller. Compare the two mixed derivatives with the vertical
second derivative, not with the coefficient of the action squared. -/
theorem signs {x y : ℝ} (px : 0 < x) (py : 0 < y)
    (hx : 44*x^2 = 39) (hy : 44*y^2 = 5) :
    let v := -2*x^2*y^2/(3*(4-x^2)*(4-y^2))
    let r := -8*x*y^2/(3*(1-2*x^2)*(4-x^2))
    let s := 8*y*x^2/(3*(1-2*y^2)*(4-y^2))
    v < 0 ∧ -2*v < r ∧ -2*v < s := by
  intro v r s
  have a : 0 < 4-x^2 := by linarith
  have b : 0 < 4-y^2 := by linarith
  have c : 0 < 2*x^2-1 := by linarith
  have d : 0 < 1-2*y^2 := by linarith
  have vx : r = 8*x*y^2/(3*(2*x^2-1)*(4-x^2)) := by
    unfold r
    rw [show 1-2*x^2 = -(2*x^2-1) by ring, mul_neg, neg_mul,
      neg_mul, neg_mul, neg_div_neg_eq]
  rw [vx]
  unfold v s
  refine ⟨div_neg_of_neg_of_pos (by nlinarith [show 0 < x^2*y^2 by positivity])
    (by positivity), ?_, ?_⟩
  · field_simp
    nlinarith [show x < 1 by nlinarith, mul_lt_mul_of_pos_right
      (show 2*x^2-1 < 1 by linarith) px]
  · field_simp
    nlinarith [show y < 1 by nlinarith, mul_lt_mul_of_pos_right
      (show 1-2*y^2 < 1 by linarith) py]

/-- A positive interior zero with the two shape actions both equal
to the radial action. -/
theorem interior {v r s : ℝ} (hv : v < 0) (hr : 0 < r) (hs : 0 < s) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+3*b = 1/2 ∧ v*a + r*b + s*b = 0 := by
  let d := r+s-3*v
  have hd : 0 < d := by unfold d; linarith
  refine ⟨(r+s)/(2*d), -v/(2*d), by positivity,
    div_pos (neg_pos.mpr hv) (by positivity), ?_, ?_⟩
  · field_simp
    unfold d
    ring
  · field_simp
    ring

/-- On a short block adjoin the scaled product as an independent
coordinate. Its defining constraint is preserved even on a zero axis. -/
theorem lifted {T : ℝ} {x y a b c w : ℝ → ℂ} (e : ℂ)
    (dx : ∀ t ∈ Icc 0 T, HasDerivAt x (a t*x t+e*b t) t)
    (dy : ∀ t ∈ Icc 0 T, HasDerivAt y (-a t*y t+e*c t) t)
    (dw : ∀ t ∈ Icc 0 T, HasDerivAt w (b t*y t+x t*c t) t)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    x t*y t - x 0*y 0 = e*(w t-w 0) := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t => x t*y t-e*w t) (f' := fun _ => (0:ℂ))
    (fun s hs => (show HasDerivAt (fun t => x t*y t-e*w t) 0 s from
      (((dx s hs).fun_mul (dy s hs)).sub ((dw s hs).const_mul e)).congr_deriv
        (by ring)).hasDerivWithinAt)
    (C := 0) (by simp) t ht
  have eq : x t*y t-e*w t-(x 0*y 0-e*w 0) = 0 := by simpa using h
  linear_combination eq

/-- Exact slow rescaling of the resonant Hamiltonian. The order-one
term in scaled time is the sextic potential, not a constant drift. -/
theorem layer (e k p d z : ℝ) (he : e ≠ 0) :
    (e^2*(e*d*(e*p)+k/2*(e*p)^2)+e^4*z)/e^4 =
      d*p+k/2*p^2+z := by field_simp

/-- A finite regularity check for the leading mechanical problem
after completing the square. It also covers constant potentials. -/
theorem margin {a p V U W E δ : ℝ} (ha : 0 < a) (hd : 0 < δ)
    (energy : E = a*p^2+V) (circle : V^2+U^2 = W^2)
    (gap : δ ≤ |E-W|) (other : δ ≤ |E+W|) :
    δ^2 ≤ a*p^2*|E+V| + U^2 := by
  have h := mul_le_mul gap other hd.le (abs_nonneg _)
  rw [← abs_mul, show (E-W)*(E+W) = a*p^2*(E+V)-U^2 by
    linear_combination (E+V)*energy + circle] at h
  have b := h.trans (abs_sub ..)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a*p^2),
    abs_of_nonneg (sq_nonneg U)] at b
  simpa [sq] using b

/-- After dividing by the perturbation size, cost the quadratic
substitution and the angle-shifted resonant polynomial separately. -/
theorem budget {C a b : ℝ} (hc : 1 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (small : 4*C*a+2*b ≤ 1) (u : ℕ → ℝ) (start : u 0 = 0)
    (step : ∀ j, 0 ≤ u j → u j ≤ 2*C →
      0 ≤ u (j+1) ∧ u (j+1) ≤ C + a*u j^2 + b*u j) (n : ℕ) :
    0 ≤ u n ∧ u n ≤ 2*C := by
  induction n with
  | zero => rw [start]; exact ⟨le_rfl,by linarith⟩
  | succ n ih =>
    obtain ⟨lo,hi⟩ := step n ih.1 ih.2
    refine ⟨lo,hi.trans ?_⟩
    linarith [mul_le_mul_of_nonneg_left small (show 0 ≤ C by linarith),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ih.1 ih.2 2) ha,
      mul_le_mul_of_nonneg_left ih.2 hb]

/-- Differentiate a family of lifted one-cycle identities, in one
launch direction. The recurrence includes the period sensitivity. -/
theorem shear {T dT d : ℝ} (ht : 0 < T) (v w : ℝ → ℝ)
    (per : Function.Periodic v T)
    (cycle : ∀ t, w (t+T)+v (t+T)*dT = w t+d) :
    ∃ a b : ℝ → ℝ, Function.Periodic a T ∧ Function.Periodic b T ∧
      ∀ t, w t = a t + t*b t := by
  let b := fun t => (d - v t*dT)/T
  have h : Function.Periodic b T := fun t => by simp only [b, per t]
  refine ⟨fun t => w t-t*b t,b,?_,h,fun t => by ring⟩
  intro t
  dsimp only
  rw [h t, add_mul, show T*b t = d-v t*dT by unfold b; field_simp]
  have eq := cycle t
  rw [per t] at eq
  linarith

end ThreeBody.ResonanceLayer
