module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-221. One continuous majorant from a finite family of clocks.
The lag type carries no topology and the fit need not be measurable. -/
@[expose] public noncomputable section
namespace ThreeBody.ClockEnvelope
open Matrix

variable {ι τ : Type*} [Fintype ι] {n : ℕ}

def rows (u : ι → Fin n → ℝ) (s : Fin n → ι) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j => u (s j)

/-- Maximum-volume exchange on the row coordinates of the fit. -/
theorem select (u : ι → Fin n → ℝ) (full : ∃ s, (rows u s).det ≠ 0) :
    ∃ s : Fin n → ι, ∀ i, ∃ a : Fin n → ℝ, (∀ j, |a j| ≤ 1) ∧
      ∀ v : Fin n → ℝ, u i ⬝ᵥ v = ∑ j, a j * (u (s j) ⬝ᵥ v) := by
  classical
  obtain ⟨b,hb⟩ := full
  obtain ⟨s,_,top⟩ := Finset.exists_max_image Finset.univ (fun s => |(rows u s).det|)
    ⟨b, Finset.mem_univ _⟩
  let A := rows u s
  have pos : 0 < |A.det| := (abs_pos.mpr hb).trans_le (top b (Finset.mem_univ _))
  refine ⟨s, fun i => ?_⟩
  let a := u i ᵥ* A⁻¹
  have rep : a ᵥ* A = u i := by
    rw [show a = u i ᵥ* A⁻¹ from rfl, vecMul_vecMul,
      A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr (abs_pos.mp pos)), vecMul_one]
  refine ⟨a, fun j => ?_, fun v => ?_⟩
  · have swap : rows u (Function.update s j i) = A.updateRow j (u i) := by
      ext k l
      by_cases h : k = j
      · subst k; simp [rows]
      · simp [rows,A,h,Function.update_of_ne]
    have h := top (Function.update s j i) (Finset.mem_univ _)
    change |(rows u (Function.update s j i)).det| ≤ |A.det| at h
    rw [swap, ← rep, vecMul_eq_sum, det_updateRow_sum, smul_eq_mul, abs_mul] at h
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using h) pos
  · rw [← rep, ← dotProduct_mulVec]
    rfl

/-- The same selected true rows pay for every lag, uniformly in the
number of unselected blocks. `n` is the dimension after removing
redundant row coordinates, possibly zero. -/
theorem envelope (f : ι → τ → ℝ) (hf : ∀ i t, 0 ≤ f i t) {ε : ℝ} (he : 0 ≤ ε)
    (u : ι → Fin n → ℝ) (v : τ → Fin n → ℝ) (full : ∃ s, (rows u s).det ≠ 0)
    (fit : ∀ i t, |f i t ^ 2 - u i ⬝ᵥ v t| ≤ ε^2) :
    ∃ s : Fin n → ι, ∀ i t, f i t ≤ ε + ∑ j, (f (s j) t + ε) := by
  obtain ⟨s,span⟩ := select u full
  refine ⟨s, fun i t => ?_⟩
  obtain ⟨a,ha,rep⟩ := span i
  have paid : u i ⬝ᵥ v t ≤ ∑ j, (f (s j) t + ε)^2 := by
    rw [rep]
    apply Finset.sum_le_sum
    intro j _
    apply (le_abs_self _).trans
    rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (ha j)).trans
    obtain ⟨lo,hi⟩ := abs_le.mp (fit (s j) t)
    apply abs_le.mpr
    constructor <;> nlinarith [hf (s j) t]
  have nn (j : Fin n) (_ : j ∈ Finset.univ) : 0 ≤ f (s j) t + ε := add_nonneg (hf _ _) he
  have total := Finset.sum_nonneg nn
  apply le_of_sq_le_sq _ (add_nonneg he total)
  linarith only [paid, (abs_le.mp (fit i t)).2, Finset.sum_sq_le_sq_sum_of_nonneg nn,
    mul_nonneg he total]

end ThreeBody.ClockEnvelope
