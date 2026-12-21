import ThreeBody.HistoryFit
import Mathlib.Tactic.Linarith

namespace Review.HistoryFit
open ThreeBody Matrix

-- TB-205. A padded fixed ambient block space and a growing set of
-- columns. The tail estimate on this determinant is on paper.
theorem misses {n m : ℕ} (X : ℕ → Matrix (Fin n) (Fin m) ℝ)
    (y : ℕ → Fin n → ℝ) (k : ℕ)
    (empty : X 0 = 0)
    (update : ∀ i < k, X (i+1) * (X (i+1))ᵀ =
      X i * (X i)ᵀ + vecMulVec (y i) (y i))
    (miss : ∀ i < k, ∀ c : Fin m → ℝ,
      1 < (∑ j, (y i j - (X i *ᵥ c) j)^2) + ∑ j, (c j)^2) :
    2^k ≤ (1 + X k * (X k)ᵀ).det := by
  apply ThreeBody.HistoryFit.growth X y k empty update
  intro i h c
  simpa only [dotProduct,Pi.sub_apply,sq] using miss i h c

theorem split {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (A : F → E) (u join : E) (d : ℝ) (pos : 0 < d)
    (failed : ∀ c, ‖c‖ ≤ 1 → 2*d < ‖u-A c‖) (accurate : ‖u-join‖ ≤ d) :
    ∀ c, d^2 < ‖join-A c‖^2 + d^2 * ‖c‖^2 := by
  simpa only [mul_div_cancel_left₀ d (by norm_num : (2:ℝ) ≠ 0)] using
    ThreeBody.HistoryFit.novel A (by linarith : 0 < 2*d) failed
      (show ‖u-join‖ ≤ 2*d/2 by linarith)

-- A competitor need not be known. At each prefix the solver minimizes
-- a fresh affine residual, not the distance to the preceding fit.
theorem refit {E F G : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup G]
    (A : G → E) (L : E → F) (u : E) (b : G) (K d : ℝ)
    (hk : 4 ≤ K) (hd : 0 < d)
    (witness : ∃ a, ‖a‖ ≤ 1 ∧ ‖A a-u‖ ≤ d)
    (defect : ‖L u‖ ≤ d)
    (forward : ∀ a, ‖L (A a)-L u‖ ≤ K*‖A a-u‖)
    (inverse : ∀ a, ‖A a-u‖ ≤ K*‖L (A a)-L u‖)
    (fit : ∀ a, ‖L (A b)‖^2 + d^2*‖b‖^2 ≤ ‖L (A a)‖^2 + d^2*‖a‖^2) :
    ‖A b-u‖ ≤ 4*K^2*d ∧ ‖b‖ ≤ 3*K := by
  obtain ⟨a,sz,err⟩ := witness
  exact ThreeBody.HistoryFit.reset A L u a b hk hd err sz defect
    (forward a) (inverse b) (fit a)

theorem pulses {n r : ℕ} (w : ℝ → ℝ) (t u : Fin n → ℝ) (d e : ℝ)
    (A : Matrix (Fin n) (Fin r) ℝ) (B : Matrix (Fin r) (Fin n) ℝ)
    (he : 0 ≤ e) (gap : ((n:ℝ)+1)*(2*e) < d)
    (diag : ∀ i, |w (t i+u i)-d| ≤ e) (rest : ∀ i j, i ≠ j → |w (t i+u j)| ≤ e)
    (fit : ∀ i j, |(A*B) i j-w (t i+u j)| ≤ e) : n ≤ r :=
  ThreeBody.HistoryFit.peaks (fun i j => w (t i+u j)) A B he gap diag rest fit

end Review.HistoryFit
