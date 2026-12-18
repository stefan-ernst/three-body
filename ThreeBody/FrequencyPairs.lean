module

public import ThreeBody.SharedCurves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-134 / R22b. The bins need not be distinct. Charge ordered pairs
of rows rather than the largest fibre of the frequency map. -/
@[expose] public section
noncomputable section
namespace ThreeBody.FrequencyPairs
open Finset Module Submodule SharedCurves
open scoped ComplexInnerProductSpace

variable {G J E : Type*} [Fintype G] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def pairs (k : G → J) : ℝ :=
  ∑ j, ((univ.filter fun g => k g = j).card : ℝ)^2

/-- A unit of projection budget can pay for many hits on the same bin.
The square sum of multiplicities pays for this reuse. -/
theorem reuse (k : G → J) (p : J → ℝ) (cap : ∀ j, p j ≤ 1) (pos : ∀ j, 0 ≤ p j) :
    (∑ g, p (k g))^2 ≤ pairs k * ∑ j, p j := by
  let c (j : J) := ((univ.filter fun g => k g = j).card : ℝ)
  have eq : ∑ g, p (k g) = ∑ j, c j * p j := by
    rw [← sum_fiberwise' univ k p]
    simp [c]
  rw [eq]
  apply (sum_mul_sq_le_sq_mul_sq univ c p).trans
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
  apply sum_le_sum
  intro j _
  rw [sq]
  exact mul_le_of_le_one_right (pos j) (cap j)

theorem obstruction (W : Submodule ℂ E) [FiniteDimensional ℂ W]
    {v : J → E} (orth : Orthonormal ℂ v) (k : G → J)
    (z y : G → E) (fit : ∀ g, y g ∈ W) {M a : ℝ}
    (ha : 0 ≤ a) (size : ∀ g, ‖z g‖ ≤ M)
    (hit : ∀ g, a ≤ ‖⟪v (k g), z g⟫‖)
    (err : 4 * (∑ g, ‖z g-y g‖^2) ≤ Fintype.card G * a^2) :
    ((Fintype.card G : ℝ) * a^2)^2 ≤ (4*M^2)^2 * (pairs k * finrank ℂ W) := by
  let p (j : J) := ‖W.orthogonalProjectionOnto (v j)‖^2
  have cap (j : J) : p j ≤ 1 := by
    have h : ‖W.orthogonalProjectionOnto (v j)‖ ≤ 1 := by
      rw [← orth.norm_eq_one j]
      exact W.norm_orthogonalProjectionOnto_apply_le _
    exact pow_le_one₀ (norm_nonneg _) h
  have cost := (reuse k p cap fun _ => sq_nonneg _).trans
    (mul_le_mul_of_nonneg_left (budget W orth) (by unfold pairs; positivity))
  have each (g : G) : a^2 ≤ 2*‖z g-y g‖^2 + 2*M^2*p (k g) :=
    visible W (fit g) (orth.norm_eq_one _) (size g) ha (hit g)
  have total := sum_le_sum (s := univ) fun g _ => each g
  rw [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum] at total
  have bound : (Fintype.card G : ℝ) * a^2 ≤ 4*M^2 * ∑ g, p (k g) := by linarith
  refine (pow_le_pow_left₀ (by positivity) bound 2).trans ?_
  rw [mul_pow (4*M^2)]
  exact mul_le_mul_of_nonneg_left cost (sq_nonneg _)

/-- Original, unpadded samples. The curve weights can depend arbitrarily
on the launch and the entire sample table. -/
theorem samples {n N r : ℕ} [NeZero n] [NeZero N] (h : n ≤ N)
    (k : G → ZMod N) (z y : G → Fin n → ℂ)
    (curves : Fin r → Fin n → ℂ) (weights : G → Fin r → ℂ)
    (fit : ∀ g t, y g t = ∑ i, weights g i * curves i t)
    {M a : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ M) (size : ∀ g t, ‖z g t‖ ≤ M)
    (hit : ∀ g, a * (Real.sqrt N * Real.sqrt n) ≤ ‖raw (z g) (k g)‖)
    (err : 4 * (∑ g, (∑ t, ‖z g t-y g t‖^2) / n) ≤ Fintype.card G * a^2) :
    ((Fintype.card G : ℝ) * a^2)^2 ≤ (4*M^2)^2 * (pairs k * r) := by
  classical
  let b i := pad n N (curves i)
  let W := span ℂ (Set.range b)
  have dim : finrank ℂ W ≤ r := by
    refine (finrank_span_le_card (Set.range b)).trans ?_
    rw [Set.toFinset_card]
    simpa using Fintype.card_range_le b
  have mem (g : G) : pad n N (y g) ∈ W := by
    have eq : y g = ∑ i, weights g i • curves i := by ext t; simp [fit]
    rw [eq, map_sum]
    exact W.sum_mem fun i _ => by
      rw [_root_.map_smul]
      exact W.smul_mem _ (subset_span (Set.mem_range_self i))
  have norm (g : G) : ‖pad n N (z g)‖ ≤ M := by
    have s : ‖pad n N (z g)‖^2 ≤ M^2 := by
      rw [pad_norm h, div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos n))]
      calc
        _ ≤ ∑ _ : Fin n, M^2 := sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (size g i) _
        _ = _ := by simp [mul_comm]
    nlinarith
  refine (obstruction W (bins N) k (fun g => pad n N (z g)) _ mem ha norm ?_ ?_).trans ?_
  · intro g
    rw [pad_bin, le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N)))
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))))]
    exact hit g
  · simpa only [← map_sub, pad_norm h, Pi.sub_apply] using err
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr dim) (sum_nonneg fun _ _ => sq_nonneg _))
      (sq_nonneg _)

end ThreeBody.FrequencyPairs
