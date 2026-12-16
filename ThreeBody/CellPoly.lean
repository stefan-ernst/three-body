module

public import ThreeBody
public import ThreeBody.FlightCheck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integer coefficient polynomials, low degree first. The complete
convolution matters: dropping the high coefficients loses the defect. -/
@[expose] public section
namespace ThreeBody.Escape.Cells

noncomputable section
def val : Poly → ℝ → ℝ
  | [], _ => 0
  | a::p, t => a + t*val p t

variable (p q : Poly) (t : ℝ)

@[simp] theorem val_plus : val (plus p q) t = val p t + val q t := by
  induction p generalizing q with
  | nil => simp [plus, val]
  | cons a p ih =>
    cases q <;> simp [plus, val, ih]; ring

@[simp] theorem val_mulC (a : ℤ) : val (mulC a p) t = a * val p t := by
  induction p with
  | nil => simp [mulC, val]
  | cons b p ih => simp [mulC, val] at ih ⊢; rw [ih]; ring

@[simp] theorem val_times : val (times p q) t = val p t * val q t := by
  induction p with
  | nil => simp [times, val]
  | cons a p ih => rw [times, val_plus, val_mulC, val, ih, val]; push_cast; ring

@[simp] theorem val_single (a : ℤ) : val [a] t = a := by simp [val]

theorem val_zero : val p 0 = first p := by cases p <;> simp [val, first]

theorem val_one : val p 1 = p.sum := by
  induction p <;> simp_all [val]

theorem val_deriv : HasDerivAt (val p) (val (diff p) t) t := by
  have aux (r : Poly) (n : ℤ) :
      val (derivFrom (n+1) r) t = val (derivFrom n r) t + val r t := by
    induction r generalizing n with
    | nil => simp [derivFrom, val]
    | cons a l ih => rw [derivFrom, derivFrom, val, val, val, ih (n+1)]; push_cast; ring
  have shift (r : Poly) : val (derivFrom 0 r) t = t * val (diff r) t := by
    cases r <;> simp [derivFrom, val, diff]
  induction p with
  | nil => exact hasDerivAt_const _ _
  | cons a p ih =>
    apply (((hasDerivAt_id' t).fun_mul ih).const_add (a : ℝ)).congr_deriv
    change _ = val (derivFrom (0+1) p) t
    rw [aux, shift]; ring

theorem val_bound (ht : t ∈ Set.Icc (0 : ℝ) 1) : |val p t| ≤ (size p : ℝ) := by
  induction p with
  | nil => simp [val, size]
  | cons a p ih =>
    rw [val, size, Int.natCast_natAbs, Int.cast_add, Int.cast_abs]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg ht.1]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (abs_nonneg _) ht.2).trans ih)

theorem val_lower (ht : t ∈ Set.Icc (0 : ℝ) 1) : (lower p : ℝ) ≤ val p t := by
  have split (r : Poly) : val r t = first r + t * val r.tail t := by
    cases r <;> simp [first, val]
  have h := (abs_le.mp (val_bound p.tail.tail t ht)).1
  have h' := mul_le_of_le_one_left (abs_nonneg (val p.tail.tail t)) ht.2
  have h0 : (first p.tail : ℝ) - size p.tail.tail ≤ val p.tail t := by
    rw [split p.tail]
    nlinarith [val_bound p.tail.tail t ht, neg_le_abs (val p.tail.tail t), ht.1]
  rw [lower, Int.cast_add, Int.cast_min, Int.cast_zero, Int.cast_sub, split p]
  apply add_le_add le_rfl
  rcases le_total 0 (val p.tail t) with hpos | hneg
  · exact (min_le_left _ _).trans (mul_nonneg ht.1 hpos)
  · exact (min_le_right _ _).trans (h0.trans (by nlinarith [ht.2]))

end
end ThreeBody.Escape.Cells
