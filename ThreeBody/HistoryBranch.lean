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

/-- Apply the dimension test to the difference from a represented
start. Only the residual at that start is charged in absolute units. -/
theorem relative [FiniteDimensional ℝ E] (U : Submodule ℝ E) (R : E →ₗ[ℝ] F)
    (x y : E) (hy : y ∈ U) {d a b ρ : ℝ} (hd : 0 < d) (ha : 0 ≤ a)
    (sep : ∀ z ∈ U, d ≤ ‖x-z‖)
    (old : ∀ z ∈ U, ‖R z‖ ≤ a * ‖z‖)
    (margin : a * (d + ‖x-y‖) + (b + ‖R y‖) ≤ ρ*d)
    (noRoom : ∀ V : Submodule ℝ E, (∀ z ∈ V, ‖R z‖ ≤ ρ * ‖z‖) →
      finrank ℝ V ≤ finrank ℝ U) : b < ‖R x‖ := by
  have far : ∀ z ∈ U, d ≤ ‖x-y-z‖ := by
    intro z hz
    rw [sub_sub]
    exact sep _ (U.add_mem hy hz)
  have h := forced U R (x-y) hd ha far old margin noRoom
  rw [map_sub] at h
  exact (add_lt_add_iff_right _).mp (h.trans_le (norm_sub_le _ _))

/-- A single reference block supplies separation at any descendant.
`back` includes the linearization defect `e`. The operator error is
paid on a difference from `y`, even for a very small separation. -/
theorem transfer (U : Submodule ℝ E) (R : E →ₗ[ℝ] F)
    (T : E →ₗ[ℝ] E) (x y x' : E) (hy : y ∈ U)
    (nearest : ∀ z ∈ U, ‖x-y‖ ≤ ‖x-z‖)
    {C a e : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ a)
    (old : ∀ z ∈ U, ‖R z‖ ≤ a * ‖z‖)
    (back : ∀ z ∈ U, ‖x-z‖ ≤ C * (‖x'-T z‖ + ‖R z‖ + e))
    (slope : 8*C*a ≤ 1) (base : 4*C*(‖R y‖ + e) ≤ ‖x-y‖)
    (z : E) (hz : z ∈ U) : ‖x-y‖ ≤ 2*C*‖x'-T z‖ := by
  have tri := norm_sub_le_norm_sub_add_norm_sub z x y
  rw [norm_sub_rev z x] at tri
  have h := old _ (U.sub_mem hz hy)
  rw [map_sub] at h
  have small : ‖R z‖ ≤ ‖R y‖ + a * (2 * ‖x-z‖) := by
    have add := norm_add_le (R z - R y) (R y)
    rw [sub_add_cancel] at add
    linarith only [add, h, mul_le_mul_of_nonneg_left
      (show ‖z-y‖ ≤ 2 * ‖x-z‖ by linarith [nearest z hz]) ha]
  nlinarith only [base, nearest z hz, back z hz,
    mul_le_mul_of_nonneg_left small hc, mul_le_mul_of_nonneg_right slope (norm_nonneg (x-z))]

/-- On gaining a dimension, the best new start moves by at most
twice the old error. The new operator bound is paid only on this move. -/
theorem projected (V : Submodule ℝ E) (R : E →ₗ[ℝ] F) (x y z : E)
    (hy : y ∈ V) (hz : z ∈ V) (best : ∀ w ∈ V, ‖x-z‖ ≤ ‖x-w‖)
    {a : ℝ} (ha : 0 ≤ a) (op : ∀ w ∈ V, ‖R w‖ ≤ a * ‖w‖) :
    ‖R z‖ ≤ ‖R y‖ + 2*a*‖x-y‖ := by
  have tri := norm_sub_le_norm_sub_add_norm_sub z x y
  rw [norm_sub_rev z x] at tri
  have h := op _ (V.sub_mem hz hy)
  rw [map_sub] at h
  have add := norm_add_le (R z - R y) (R y)
  rw [sub_add_cancel] at add
  linarith only [add, h, mul_le_mul_of_nonneg_left
    (show ‖z-y‖ ≤ 2 * ‖x-y‖ by linarith [best y hy]) ha]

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

/-- The original unscaled bit multiplier, for comparison. -/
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

/-- With the relative test, each forced edge consumes the same
additive allowance until the dimension changes. -/
theorem scaledReserve (b k i : ℕ) (hi : i ≤ b) :
    i * ((b+2)^(k+1) * 200 + 130) + (b+2)^(k+1) * 200 + 200 ≤
      (b+2)^(k+2) * 200 := by
  have large : b + 2 ≤ (b+2)^(k+1) := by
    exact Nat.le_self_pow (by omega) _
  rw [pow_succ _ (k+1)]
  nlinarith [Nat.mul_le_mul_right ((b+2)^(k+1) * 200 + 130) hi]

end ThreeBody.HistoryBranch
