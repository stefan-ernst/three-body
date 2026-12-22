module

public import ThreeBody.HistoryFit
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-226. Search a failed partition with unknown boundary states.
The residual map below acts on the augmented initial data after a
linear least-squares solve. No matrix of true transports is supplied. -/
@[expose] public section
namespace ThreeBody.HistoryBranch
open Module Submodule

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem coefficient (U : Submodule ℝ E) {x : E} {d : ℝ}
    (sep : ∀ y ∈ U, d ≤ ‖x-y‖) {y : E} (hy : y ∈ U) (c : ℝ) :
    |c| * d ≤ ‖y + c • x‖ := by
  by_cases zero : c = 0
  · simp [zero]
  have h := mul_le_mul_of_nonneg_left (sep _ (U.smul_mem (-c⁻¹) hy)) (abs_nonneg c)
  rw [← Real.norm_eq_abs, ← norm_smul, smul_sub, smul_smul, mul_neg,
    mul_inv_cancel₀ zero, neg_smul, one_smul, sub_neg_eq_add, add_comm] at h
  exact h

/-- If the child cannot accommodate one more low-residual direction,
its residual on the separated actual start cannot be small. -/
theorem forced [FiniteDimensional ℝ E] (U : Submodule ℝ E) (R : E →ₗ[ℝ] F)
    (x : E) {d a b ρ : ℝ} (hd : 0 < d) (ha : 0 ≤ a)
    (sep : ∀ y ∈ U, d ≤ ‖x-y‖)
    (old : ∀ y ∈ U, ‖R y‖ ≤ a * ‖y‖)
    (margin : a * (d + ‖x‖) + b ≤ ρ*d)
    (noRoom : ∀ V : Submodule ℝ E, (∀ z ∈ V, ‖R z‖ ≤ ρ * ‖z‖) →
      finrank ℝ V ≤ finrank ℝ U) : b < ‖R x‖ := by
  by_contra! small
  have out : x ∉ U := by
    intro hx
    have h := sep x hx
    rw [sub_self, norm_zero] at h
    exact hd.not_ge h
  apply (Nat.not_succ_le_self (finrank ℝ U))
  rw [Nat.succ_eq_add_one, ← Submodule.finrank_sup_span_singleton out]
  apply noRoom
  intro z hz
  obtain ⟨y,hy,w,hw,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [map_add, map_smul]
  have bound := (norm_add_le (R y) (c • R x)).trans
    (add_le_add (old y hy) (le_of_eq (norm_smul c (R x))))
  rw [Real.norm_eq_abs] at bound
  have tri := norm_sub_le (y + c • x) (c • x)
  rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs] at tri
  have hcoef := coefficient U sep hy c
  apply le_of_mul_le_mul_left _ hd
  calc
    _ ≤ d * (a * (‖y + c • x‖ + |c| * ‖x‖) + |c| * ‖R x‖) :=
      mul_le_mul_of_nonneg_left
        (bound.trans (add_le_add (mul_le_mul_of_nonneg_left tri ha) le_rfl)) hd.le
    _ ≤ (a * (d + ‖x‖) + ‖R x‖) * ‖y + c • x‖ := by
      nlinarith only [mul_le_mul_of_nonneg_right hcoef
        (show 0 ≤ a * ‖x‖ + ‖R x‖ by positivity)]
    _ ≤ ρ*d * ‖y + c • x‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ = _ := by ring

/-- After a batch, earlier charged rows have accurate representatives
in a single space, regardless of other insertions. -/
theorem hidden {n : ℕ} (u : Fin n → E) (S : Submodule ℝ E)
    (x : E) (δ : ℝ) (pos : 0 < δ) (miss : ∀ z ∈ S, δ < ‖x-z‖)
    (v : Fin n → E) (mem : ∀ i, v i ∈ S)
    (err : ∀ i, (n:ℝ) * ‖u i-v i‖ ≤ δ/2)
    (c : Fin n → ℝ) (small : ∀ i, |c i| ≤ 1) :
    δ/2 < ‖x - ∑ i, c i • u i‖ := by
  have far := miss (∑ i, c i • v i) (S.sum_mem (fun i _ => S.smul_mem (c i) (mem i)))
  have near : ‖(∑ i, c i • u i) - ∑ i, c i • v i‖ ≤ δ/2 := by
    by_cases hn : n = 0
    · subst n; simp; linarith
    have np : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i : Fin n, δ/2/n := by
        apply Finset.sum_le_sum
        intro i _
        rw [← smul_sub, norm_smul, Real.norm_eq_abs]
        apply (mul_le_of_le_one_left (norm_nonneg _) (small i)).trans
        exact (le_div_iff₀ np).mpr (by linarith [err i])
      _ = _ := by simp [mul_div_cancel₀ _ np.ne']
  linarith [norm_sub_le_norm_sub_add_norm_sub x (∑ i, c i • u i) (∑ i, c i • v i)]

/-- The bit multiplier for height `h` with `k` possible dimension increases. -/
def budget (k h : ℕ) := 128 ^ ((h+1)^k - 1)

theorem reserve (k h : ℕ) :
    128 * budget k h * budget (k+1) h ≤ budget (k+1) (h+1) := by
  have h₁ : 1 ≤ (h+1)^k := Nat.one_le_pow _ _ (by omega)
  have h₂ : 1 ≤ (h+1)^(k+1) := Nat.one_le_pow _ _ (by omega)
  have hp : (h+1)^k ≤ (h+1+1)^k := Nat.pow_le_pow_left (by omega) _
  have add : (h+1)^k + (h+1)^(k+1) ≤ (h+1+1)^(k+1) := by
    rw [pow_succ, pow_succ]
    nlinarith
  unfold budget
  rw [← pow_succ', ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end ThreeBody.HistoryBranch
