module
public import ThreeBody.BoxInterpolation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-156. Sum over the time powers before taking the worst node.
The loss of a further copy of the grid size avoids any common time
cutoff for the exact cofactor and the repaired polynomial. -/
@[expose] public noncomputable section
namespace ThreeBody.BoxInterpolation
open Finset

private theorem count {L : ℕ} (large : 16 ≤ L) : ((grid L).card:ℝ) ≤ 2^(4*L) := by
  have cube : (L+1)^3 ≤ 2^L := by
    induction L, large using Nat.le_induction with
    | base => decide
    | succ k h ih =>
      rw [pow_succ 2 k]
      have a : 8*(k+1+1) ≤ 9*(k+1) := by omega
      have b := Nat.pow_le_pow_left a 3
      rw [mul_pow,mul_pow] at b
      omega
  simp only [grid,Fintype.card_piFinset,card_range,prod_const,card_univ,Fintype.card_fin]
  rw [mul_comm 4,pow_mul,show 12 = 3*4 by decide,pow_mul]
  exact_mod_cast Nat.pow_le_pow_left cube 4

/-- `a` is the exact launch rectangle, `f` the actual time
coefficients at all nodes (zero off support). `tail` pays for the
omitted launch keys. The second power is the source power. The bound
holds on arbitrary finite time sets, hence also for absolute sums. -/
theorem mixed {L : ℕ} (large : 16 ≤ L) (s : Finset (ℕ × ℕ))
    (a f : ℕ × ℕ → Multi → ℝ) (tail : ℕ × ℕ → ℝ)
    (nodes : ∀ i ∈ grid L,
      ∑ t ∈ s, (1+(t.2:ℝ)) * |f t i - samples L (a t) i| ≤ 1/2^(120*L))
    (omitted : ∑ t ∈ s, (1+(t.2:ℝ)) * tail t ≤ 1/2^(120*L)) :
    ∑ t ∈ s, (1+(t.2:ℝ)) *
      ((∑ k ∈ grid L, |transform L (f t) k - a t k|) + tail t) ≤ 1/2^(40*L) := by
  let e := fun t i => |f t i - samples L (a t) i|
  have total : (∑ t ∈ s, (1+(t.2:ℝ)) * ∑ i ∈ grid L, e t i) ≤
      2^(4*L) * (1/2^(120*L)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply (Finset.sum_le_card_nsmul _ _ _ nodes).trans
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (count large) (by positivity)
  simp only [mul_add,Finset.sum_add_distrib]
  have paid := mul_le_mul_of_nonneg_left total (by positivity : (0:ℝ) ≤ 2^(72*L))
  refine le_trans (add_le_add (le_trans ?_ paid) omitted) ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [mul_left_comm ((2:ℝ)^(72*L))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact stability (by omega) _ _ (fun i hi =>
      Finset.single_le_sum (f := e t) (fun _ _ => abs_nonneg _) hi)
  · rw [← mul_assoc,← pow_add,← add_one_mul,mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have one := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := 72*L+4*L)
    apply (mul_le_mul_of_nonneg_right (show (2:ℝ)^(72*L+4*L)+1 ≤ 2^(72*L+4*L+1)
      by rw [pow_succ]; linarith) (by positivity : 0 ≤ (2:ℝ)^(40*L))).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

end ThreeBody.BoxInterpolation
