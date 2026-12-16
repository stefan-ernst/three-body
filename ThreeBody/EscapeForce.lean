module

public import ThreeBody.Escape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An explicit continuity estimate for the scaled half-base acceleration. -/
@[expose] public section
namespace ThreeBody.Escape

private theorem leg_change {x y z w r : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hw : 1 ≤ w) (h : |x-z| ≤ r) (k : |y-w| ≤ r) :
    |leg x y - leg z w| ≤ 2*r := by
  have a : x ≤ leg x y := Real.le_sqrt_of_sq_le (by nlinarith)
  have b : y ≤ leg x y := Real.le_sqrt_of_sq_le (by nlinarith)
  have c : z ≤ leg z w := Real.le_sqrt_of_sq_le (by nlinarith)
  have d : w ≤ leg z w := Real.le_sqrt_of_sq_le (by nlinarith)
  have hr := (abs_nonneg _).trans h
  apply le_of_mul_le_mul_right _ (by linarith : 0 < leg x y + leg z w)
  rw [← abs_of_pos (by linarith : 0 < leg x y + leg z w), ← abs_mul]
  have e : (leg x y - leg z w)*(leg x y + leg z w) = (x-z)*(x+z) + (y-w)*(y+w) := by
    rw [mul_comm, ← sq_sub_sq, leg, leg, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  rw [e, abs_of_pos (by linarith : 0 < leg x y + leg z w)]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < x+z), abs_of_pos (by linarith : 0 < y+w)]
  nlinarith

private theorem reciprocal {x z p : ℝ} (hx : 1 ≤ x) (hz : 1 ≤ z) (h : p ≤ x*z) :
    p * |x⁻¹-z⁻¹| ≤ |x-z| := by
  have px : 0 < x := by linarith
  have pz : 0 < z := by linarith
  rw [inv_sub_inv px.ne' pz.ne', abs_div, abs_of_pos (by positivity : 0 < x*z), abs_sub_comm z x]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg (x-z))]

theorem force_changes {μ x y z w r : ℝ} (hm : 0 < μ) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hw : 1 ≤ w) (h : |x-z| ≤ r) (k : |y-w| ≤ r) :
    |fx μ x y - fx μ z w| ≤ 8*μ*r ∧ |fy μ y x - fy μ w z| ≤ 21*μ*r := by
  let a := leg x y
  let b := leg z w
  have xa : x ≤ a := Real.le_sqrt_of_sq_le (by nlinarith)
  have zb : z ≤ b := Real.le_sqrt_of_sq_le (by nlinarith)
  have ha := hx.trans xa
  have hb := hz.trans zb
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith
  have px : 0 < x := by linarith
  have pz : 0 < z := by linarith
  have hr := (abs_nonneg _).trans h
  have square : |x⁻¹^2-z⁻¹^2| ≤ 2*r := by
    have aux := reciprocal hx hz (p := 1) (by nlinarith)
    rw [one_mul] at aux
    rw [sq_sub_sq, abs_mul, abs_of_pos (by positivity : 0 < x⁻¹+z⁻¹)]
    have h2 : x⁻¹+z⁻¹ ≤ 2 := by linarith [inv_le_one_of_one_le₀ hx, inv_le_one_of_one_le₀ hz]
    exact mul_le_mul h2 (aux.trans h) (abs_nonneg _) (by norm_num)
  have cube : |x*(a⁻¹^3-b⁻¹^3)| ≤ 6*r := by
    have aux := reciprocal ha hb (p := x) (by nlinarith)
    have h1 := inv_le_one_of_one_le₀ ha
    have h2 := inv_le_one_of_one_le₀ hb
    have h3 : a⁻¹^2 + a⁻¹*b⁻¹ + b⁻¹^2 ≤ 3 := by
      nlinarith [inv_pos.mpr pa, inv_pos.mpr pb]
    rw [show a⁻¹^3-b⁻¹^3 = (a⁻¹-b⁻¹)*(a⁻¹^2+a⁻¹*b⁻¹+b⁻¹^2) by ring,
      ← mul_assoc, abs_mul, abs_mul, abs_of_pos px, abs_of_pos (by positivity :
        0 < a⁻¹^2+a⁻¹*b⁻¹+b⁻¹^2)]
    exact (mul_le_mul (aux.trans (leg_change hx hy hz hw h k)) h3
      (by positivity) (by positivity)).trans_eq (by ring)
  have rest : |(x-z)*b⁻¹^3| ≤ r := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < b⁻¹^3)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ hb))).trans h
  have eq : fx μ x y - fx μ z w =
      -μ*((x⁻¹^2-z⁻¹^2)/4 + x*(a⁻¹^3-b⁻¹^3) + (x-z)*b⁻¹^3) := by
    unfold fx a b
    simp only [div_eq_mul_inv, mul_inv, inv_pow]
    ring
  have s := abs_le.mp square
  have c := abs_le.mp cube
  have d := abs_le.mp rest
  constructor
  · rw [eq, abs_mul, abs_neg, abs_of_pos hm, show 8*μ*r = μ*(8*r) by ring]
    apply mul_le_mul_of_nonneg_left _ hm.le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have e : fy μ y x - fy μ w z = μ*(-3*(x*(a⁻¹^3-b⁻¹^3) + (x-z)*b⁻¹^3)) := by
      unfold fy a b leg
      rw [add_comm (y^2), add_comm (w^2)]
      simp only [div_eq_mul_inv, inv_pow]
      ring
    rw [e, abs_mul, abs_of_pos hm, show 21*μ*r = μ*(21*r) by ring]
    apply mul_le_mul_of_nonneg_left _ hm.le
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem force_change {μ x y z w r : ℝ} (hm : 0 < μ) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hw : 1 ≤ w) (h : |x-z| ≤ r) (k : |y-w| ≤ r) :
    |fx μ x y - fx μ z w| ≤ 8*μ*r :=
  (force_changes hm hx hy hz hw h k).1

end ThreeBody.Escape
