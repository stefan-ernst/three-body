import ThreeBody.RowLabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace Review.RowLabel
open ThreeBody
open scoped ComplexConjugate

def wave (x : ℝ) := Complex.exp (↑(2 * Real.pi * x) * Complex.I)

-- The procedure sees only the two measured factors and an approximate
-- rotation indexed by the prefix. It receives neither j nor z.
def read (b : ℂ) (w : ℕ → ℂ) (r : ℕ → ℕ → ℂ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let u := read b w r i
    if (w i * r i u * conj b).re < 0 then u + 2^i else u

theorem digits (n j : ℕ) (range : j < (2^n)^2) (b z : ℂ) (w : ℕ → ℂ)
    (r : ℕ → ℕ → ℂ) (hz : 0 < ‖z‖) (base : ‖b-z‖ ≤ ‖z‖/8)
    (data : ∀ i < 2*n, ‖w i - z * wave (j / (2:ℝ)^(i+1))‖ ≤ ‖z‖/8)
    (rotation : ∀ i < 2*n, ∀ u < 2^i, ‖r i u - wave (-(u:ℝ) / 2^(i+1))‖ ≤ 1/16) :
    read b w r (2*n) = j := by
  let score := fun i u => (w i * r i u * conj b).re
  have eq (k : ℕ) : read b w r k = ThreeBody.RowLabel.decode score k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [read, ih, ThreeBody.RowLabel.decode, score]
  have small : j < 2^(2*n) := by rwa [Nat.mul_comm, pow_mul]
  rw [eq, ThreeBody.RowLabel.recover score j (2*n) z b w hz base, Nat.mod_eq_of_lt small]
  · intro i hi
    simpa only [wave, MatchedRates.phase, Nat.cast_pow, Nat.cast_ofNat, pow_succ] using data i hi
  · intro i hi u hu
    have h := ThreeBody.RowLabel.rotate (data i hi) (Complex.norm_exp_ofReal_mul_I _)
      base (rotation i hi u hu)
    simpa only [score, wave, MatchedRates.phase, Nat.cast_pow, Nat.cast_ofNat, pow_succ] using h

-- `t` is the further similarity parameter. Check both position and
-- velocity without assuming a common scaling of the twelve coordinates.
theorem inverse (k : ℤ) (q v t : ℝ) (lo : 1/2 ≤ t) (hi : t ≤ 1)
    (hq : |q - t^2*(32*k)| ≤ 1) (hv : |v - t⁻¹*(32*k)| ≤ 1) :
    round ((t^2)⁻¹*q/32) = k ∧ round (t*v/32) = k := by
  have pos : 0 < t := by linarith
  constructor
  · apply ThreeBody.RowLabel.tag k q _ _ _ (inv_mul_cancel₀ (by positivity)) _ hq
    · norm_num
    · rw [abs_of_pos (by positivity), inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith
  · apply ThreeBody.RowLabel.tag k v _ _ _ (mul_inv_cancel₀ pos.ne') _ hv
    · norm_num
    · rw [abs_of_pos pos]; linarith

theorem marked (B : ℕ) (m : ℤ) : (((2*m+1:ℤ):ℚ) / 2^B).den = 2^B :=
  ThreeBody.RowLabel.depth _ _ ⟨m,rfl⟩

end Review.RowLabel
