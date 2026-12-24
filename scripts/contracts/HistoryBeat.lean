import ThreeBody.HistoryBeat
import Mathlib.Tactic.Linarith

namespace Review.HistoryBeat
open Real

-- Distance 1/4 from an active center already gives 64m bits of suppression.
theorem separated (m : ℕ) (x c : ℝ) (near : |x-c| ≤ 2) (far : 1/4 ≤ |x-c|) :
    (1 - (x-c)^2/4)^(4096*m) ≤ ((1/2 : ℝ)^64)^m := by
  apply ThreeBody.HistoryBeat.tail
  · nlinarith [sq_abs (x-c), abs_nonneg (x-c)]
  · nlinarith [sq_abs (x-c)]

-- A fitted tone can come from a different local basis on each row.
-- Orthogonality is a conclusion of the development, not an input.
theorem localRank {B h r : ℕ} (pos : 0 < B) (piece : Fin B → Fin h)
    (coeff : Fin B → Fin r → ℝ) (lag : Fin h → Fin r → Fin (4*B) → ℝ)
    (δ : ℝ) (hd : 0 ≤ δ) (small : ((B:ℝ)+1)*δ < 1/2)
    (approx : ∀ i k, |(∑ a, coeff i a * lag (piece i) a k) -
      cos (2 * π * (B+i.val) / (4*B) * k.val)| ≤ δ) :
    B ≤ h*r :=
  ThreeBody.HistoryBeat.cover pos piece coeff lag hd small approx

-- Endpoint energies may reset independently. Each peak costs at most
-- its initial energy plus half the peak, from the integrated defect.
theorem trial {N b h : ℕ} (date : 0 < N) (G : ℝ) (pos : 0 ≤ G)
    (pay : (2*G^2)^h ≤ (2:ℝ)^(b^2)) (x start peak : ℕ → ℝ)
    (unit : x 0 = 1) (mode : x h = exp (2 * √(2 + √69) * N))
    (initial : ∀ i < h, start i ≤ G*x i)
    (loss : ∀ i < h, peak i ≤ start i + peak i/2)
    (final : ∀ i < h, x (i+1) ≤ G*peak i) :
    8*N < b^2 := by
  have bound := ThreeBody.HistoryBeat.gain h x start peak pos initial loss final
  rw [unit, mul_one, mode] at bound
  apply ThreeBody.HistoryBeat.scale date _ (bound.trans pay)
  have a : 7 < √(69:ℝ) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  exact ((Real.lt_sqrt (by norm_num)).mpr (by linarith)).le

end Review.HistoryBeat
