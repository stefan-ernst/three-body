module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! TB-52: remove the quadratic axial forcing from the radial oscillator.
Here `r` is the half-base, `z` the signed height, `v = ṙ` and `w = ż`.
The reduced equations are inputs, not a claim of confinement. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.Axial

def Y (r z w : ℝ) := r - 1 - (27*z^2 + 18*w^2)/49
def V (v z w : ℝ) := v + 18*z*w/49

/-- Raw remainders for masses `(6,4,4)/7` and `r²φ' = 1`.
The side `d` satisfies `d² = r² + z²`, a relation only needed to bound them. -/
def radialRem (r z d : ℝ) :=
  1/r^3 - 1/(7*r^2) - 6*r/(7*d^3) + (r-1) - 9*z^2/7

def axialRem (z d : ℝ) := -2*z/d^3 + 2*z

def defectY (w g : ℝ) := -(36/49)*w*g
def defectV (z f g : ℝ) := f + (18/49)*z*g

/-- Product-rule identities with arbitrary radial and axial remainders `f,g`. -/
theorem cancellation (r v z w f g : ℝ) :
    v - (54*z*w + 36*w*(-2*z + g))/49 = V v z w + defectY w g ∧
    -(r-1) + 9*z^2/7 + f + 18*(w^2 + z*(-2*z + g))/49 =
      -Y r z w + defectV z f g := by
  unfold Y V defectY defectV
  constructor <;> ring

/-- The corrected pair rotates at unit speed up to the two explicit defects.
Only the acceleration laws at the observation point are used. -/
theorem corrected_rates {r v z w : ℝ → ℝ} {t d : ℝ}
    (hr : HasDerivAt r (v t) t) (hz : HasDerivAt z (w t) t)
    (hv : HasDerivAt v (1/(r t)^3 - 1/(7*(r t)^2) - 6*r t/(7*d^3)) t)
    (hw : HasDerivAt w (-2*z t/d^3) t) :
    HasDerivAt (fun s => Y (r s) (z s) (w s))
      (V (v t) (z t) (w t) + defectY (w t) (axialRem (z t) d)) t ∧
    HasDerivAt (fun s => V (v s) (z s) (w s))
      (-Y (r t) (z t) (w t) + defectV (z t) (radialRem (r t) (z t) d)
        (axialRem (z t) d)) t := by
  obtain ⟨hY,hV⟩ := cancellation (r t) (v t) (z t) (w t)
    (radialRem (r t) (z t) d) (axialRem (z t) d)
  rw [← hY, ← hV]
  constructor
  · convert (hr.sub_const 1).sub ((((hz.pow 2).const_mul 27).add
      ((hw.pow 2).const_mul 18)).div_const 49) using 1
    · rfl
    unfold axialRem
    ring
  · convert hv.add (((hz.const_mul 18).mul hw).div_const 49) using 1
    · rfl
    unfold radialRem axialRem
    ring

theorem defect_bound (z w f g : ℝ) :
    |defectY w g| + |defectV z f g| ≤
      |f| + ((36/49)*|w| + (18/49)*|z|)*|g| := by
  unfold defectY defectV
  refine (add_le_add le_rfl (abs_add_le ..)).trans ?_
  simp only [abs_mul, abs_neg, abs_of_pos (show (0:ℝ) < 36/49 by norm_num),
    abs_of_pos (show (0:ℝ) < 18/49 by norm_num)]
  exact le_of_eq (by ring)

/-- A cubic axial error costs one more factor of the launch speed. -/
theorem quartic_defect {z w f g b A B : ℝ}
    (hz : |z| ≤ b) (hw : |w| ≤ b) (hf : |f| ≤ A*b^4) (hg : |g| ≤ B*b^3) :
    |defectY w g| + |defectV z f g| ≤ (A + (54/49)*B)*b^4 := by
  have hb := (abs_nonneg z).trans hz
  have h := add_le_add (mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ 36/49 by norm_num))
    (mul_le_mul_of_nonneg_left hz (show (0:ℝ) ≤ 18/49 by norm_num))
  refine (defect_bound z w f g).trans ((add_le_add hf
    (mul_le_mul h hg (abs_nonneg g) (by positivity))).trans ?_)
  exact le_of_eq (by ring)

theorem corrected_launch (b : ℝ) :
    Y 1 0 b = -18*b^2/49 ∧ V 0 0 b = 0 ∧ radialRem 1 0 1 = 0 ∧ axialRem 0 1 = 0 := by
  norm_num [Y,V,radialRem,axialRem]
  ring

end ThreeBody.Foundation.Axial
