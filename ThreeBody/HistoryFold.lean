module

public import ThreeBody.HistoryMetric
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-226. Pair opposite halves of a panel and compare energies
only at the boundaries. The two transports below need not commute. -/
@[expose] public section
namespace ThreeBody.HistoryFold

theorem sandwich {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (L Z W : ℝ → R) (t : ℝ) (A B D : R)
    (left : HasDerivAt L (-(L t * A)) t)
    (trial : HasDerivAt Z (A * Z t + Z t * B + D) t)
    (right : HasDerivAt W (-(B * W t)) t) :
    HasDerivAt (fun s => L s * Z s * W s) (L t * D * W t) t := by
  apply ((left.mul trial).mul right).congr_deriv
  simp only [Pi.mul_apply]
  noncomm_ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- The estimate from a descendant goes back to the start of its own
panel, not through any intervening resets. The shared start constraint
in the reference problem then supplies the last comparison. -/
theorem restart (x a y z w : E) {C δ e : ℝ} (he : 0 ≤ e)
    (start : ‖y-a‖ ≤ δ)
    (back : ‖x-y‖ ≤ C * (‖z-w‖ + δ + e)) :
    ‖x-a‖ ≤ (C+1) * (‖z-w‖ + δ + e) := by
  have tri := norm_sub_le_norm_sub_add_norm_sub x y a
  linarith [norm_nonneg (z-w)]

/-- Charge both slots of the sampled form when the panel map W
is replaced by the true map F at the same input. -/
theorem bridge (P : E →L[ℝ] E →L[ℝ] ℝ) (F W : E →L[ℝ] E) (x : E) :
    |P (F x) (F x) - P (W x) (W x)| ≤
      ‖P‖ * (‖F‖ + ‖W‖) * ‖F-W‖ * ‖x‖^2 := by
  have one (A B : E →L[ℝ] E) : |P (A x) (B x)| ≤
      ‖P‖ * (‖A‖ * ‖x‖) * (‖B‖ * ‖x‖) := by
    rw [← Real.norm_eq_abs]
    exact ((P (A x)).le_opNorm _).trans (mul_le_mul
      ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)))
      (B.le_opNorm _) (norm_nonneg _) (by positivity))
  rw [show P (F x) (F x) - P (W x) (W x) =
      P ((F-W) x) (F x) + P (W x) ((F-W) x) by simp]
  exact (abs_add_le _ _).trans ((add_le_add (one (F-W) F) (one W (F-W))).trans_eq
    (by ring))

/-- A total defect budget rather than a fixed loss per panel.
`E i` is the energy on the transported vector, `v i` its norm. -/
theorem sampled (n : ℕ) (E v δ : ℕ → ℝ) {c : ℝ}
    (hc : 0 < c) (lower : ∀ i ≤ n, c * v i ^ 2 ≤ E i)
    (nonneg : ∀ i < n, 0 ≤ δ i)
    (step : ∀ i < n, E (i+1) - E i ≤ δ i * v i ^ 2)
    (budget : ∑ i ∈ Finset.range n, δ i ≤ c/2) :
    ∀ k ≤ n, c * v k ^ 2 ≤ 2 * E 0 := by
  have init : 0 ≤ E 0 := (mul_nonneg hc.le (sq_nonneg _)).trans (lower 0 (by omega))
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have cost : ∑ i ∈ Finset.range k, δ i ≤ c/2 := by
      apply le_trans _ budget
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
        (fun i hi _ => nonneg i (Finset.mem_range.mp hi))
    have h := Finset.sum_le_sum (s := Finset.range k) (fun i hi => show
        c * (E (i+1) - E i) ≤ δ i * (2 * E 0) from by
      have lt := Finset.mem_range.mp hi
      have hn := lt.trans_le hk
      nlinarith only [mul_le_mul_of_nonneg_left (step i hn) hc.le,
        mul_le_mul_of_nonneg_left (ih i lt hn.le) (nonneg i hn)])
    rw [← Finset.mul_sum, Finset.sum_range_sub, ← Finset.sum_mul] at h
    have bound : E k ≤ 2 * E 0 := by
      apply le_of_mul_le_mul_left _ hc
      nlinarith only [h, mul_le_mul_of_nonneg_right cost (show 0 ≤ 2 * E 0 by positivity)]
    exact (lower k hk).trans bound

end ThreeBody.HistoryFold
