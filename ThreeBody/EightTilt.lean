module

public import ThreeBody.EightSuspension
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-171. Finite tests for the weighted spatial return. The input
slopes are angular momentum per radian, not frequencies. -/
@[expose] public noncomputable section
namespace ThreeBody.EightTilt

/-- Signs of the linearized top determinants in axis order (1,2,3).
The scaling of the orbit contributes the same positive factor. -/
theorem axes {x y z s : ℝ} (hx : x < z) (hz : z < 0) (hy : 0 < y) (hs : 0 < s) :
    let a := s*x⁻¹
    let b := s*y⁻¹
    let c := s*z⁻¹
    (b-a)*(c-a) < 0 ∧ 0 < (a-b)*(c-b) ∧ 0 < (a-c)*(b-c) ∧
      0 < -((a-b)+(c-b))/2 ∧ -((a-c)+(b-c))/2 < 0 := by
  have ca := mul_lt_mul_of_pos_left ((inv_lt_inv_of_neg hz (hx.trans hz)).mpr hx) hs
  have ab := mul_lt_mul_of_pos_left
    ((inv_lt_zero.mpr (hx.trans hz)).trans (inv_pos.mpr hy)) hs
  have cb := ca.trans ab
  exact ⟨mul_neg_of_pos_of_neg (sub_pos.mpr ab) (sub_neg.mpr ca),
    mul_pos_of_neg_of_neg (sub_neg.mpr ab) (sub_neg.mpr cb),
    mul_pos (sub_pos.mpr ca) (sub_pos.mpr cb), by linarith, by linarith⟩

/-- For either fast action, the linear form in body momentum is invariant
under both axial sign changes. No time reversal is needed. -/
theorem mixed {a b c : ℝ}
    (plane : ∀ x y z : ℝ, a*x + b*y + c*z = a*(-x) + b*(-y) + c*z)
    (shift : ∀ x y z : ℝ, a*x + b*y + c*z = a*x + b*(-y) + c*(-z)) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  exact ⟨by linarith [plane 1 0 0], by linarith [plane 0 1 0], by linarith [shift 0 0 1]⟩

/-- Unit-sphere chart. `a,b` are the transverse diagonal entries and
`c` the entry at the chosen pole. -/
theorem polar (a b c x y : ℝ) :
    let r := x^2+y^2
    ((a*x^2+b*y^2)*(1-r/4) + c*(1-r/2)^2)/2 =
      c/2 + ((a-c)*x^2+(b-c)*y^2)/2*(1-r/4) := by
  dsimp
  ring

/-- After symplectic balancing, subtracting a full derivative along
the unit oscillator leaves exactly half the tilt twist times action².
Here `ν u = b`, `ν v = a` for the two squared scaling factors. -/
theorem quartic {X Y : ℝ → ℝ} {t a b ν u v : ℝ}
    (hu : ν*u = b) (hv : ν*v = a)
    (dx : HasDerivAt X (Y t) t) (dy : HasDerivAt Y (-X t) t) :
    HasDerivAt (fun s => (b-a)/16 * (X s^2 + Y s^2) * (X s * Y s))
      (-ν/8 * (X t^2 + Y t^2) * (u*X t^2 + v*Y t^2) -
        (-((a+b)/2)/2) * ((X t^2 + Y t^2)/2)^2) t := by
  subst a b
  apply ((((dx.fun_pow 2).add (dy.fun_pow 2)).const_mul
    ((ν*u-ν*v)/16)).fun_mul (dx.fun_mul dy)).congr_deriv
  norm_num
  ring

/-- Schur test for the three-action return. The first two entries
need not have the same sign. -/
theorem twist {p q r a b : ℝ} (fast : p*r - q^2 ≠ 0) (tilt : 0 < a*b) :
    Matrix.det !![p,q,0; q,r,0; 0,0,-(a+b)/2] ≠ 0 := by
  have h : -(a+b)/2 ≠ 0 := by
    intro h
    have e : b = -a := by linarith
    rw [e, mul_neg] at tilt
    nlinarith [sq_nonneg a]
  rw [Matrix.det_fin_three]
  convert mul_ne_zero fast h using 1
  simp
  ring

end ThreeBody.EightTilt
