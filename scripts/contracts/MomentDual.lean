import ThreeBody.MomentDual
import Mathlib.Basic.Real.Basic

noncomputable section
namespace Review.MomentDual
open ThreeBody Finset Matrix

/-- Test a shifted top by first transferring the unit shift to
the given coefficients and then checking a backward row. -/
theorem shifted (H m : ℕ) (a u : ℕ → ℚ) (y : ℚ)
    (tail : a (m+1) = 0) (stop : u (m+1) = 0)
    (test : ∀ j ≤ m, a j + a (j+1) =
      (if j = 0 then y else 0) + j * u j - ((H:ℚ)-j) * u (j+1)) :
    ∑ j ∈ range (m+1), a j * (H+1).choose j = y := by
  have h := MomentDual.contract H (m+1) (fun j => a j + a (j+1)) u y stop
    (fun j hj => test j (by omega)) (Nat.succ_pos _)
  rw [MomentDual.vertical]
  rw [sum_range_succ] at h
  simpa [tail] using h

/-- Independent check on a product of two binomial factors. The
matrix can have more equations than unknowns. -/
theorem paired {m n : ℕ} (H L t s r k : Fin n → ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin n → ℝ) (e y : Fin m → ℝ)
    (R T : ℝ)
    (primal : ∀ i, ∑ j, A i j *
      (((H j + t j).choose (r j) : ℝ) * (L j + s j).choose (k j)) = e i)
    (bound : ∑ j, (((H j + t j).choose (r j) : ℝ) * (L j + s j).choose (k j))^2 ≤ R)
    (room : ∑ i, y i * e i ≤ T)
    (test : (∑ j, (b j - ∑ i, y i * A i j)^2) * R ≤ (T - ∑ i, y i * e i)^2) :
    ∑ j, b j * (((H j + t j).choose (r j) : ℝ) * (L j + s j).choose (k j)) ≤ T :=
  MomentDual.budget A (fun j => ((H j + t j).choose (r j) : ℝ) *
    (L j + s j).choose (k j)) b e y R T (funext primal) bound room test

end Review.MomentDual
