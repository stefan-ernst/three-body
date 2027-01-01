import ThreeBody.ColumnSign
import ThreeBody.WordCarry
import Mathlib.Basic.Real.Basic

noncomputable section
namespace Review.ColumnSign
open ThreeBody Module Submodule Finset

theorem skipped (x : ℕ → ℤ) (g : ℕ → ℚ) {B : ℤ} {m k : ℕ}
    (hb : 0 ≤ B) (bound : ∀ j < m, -B ≤ x j ∧ x j ≤ B)
    (hk : k < m) (start : g 0 = 0)
    (ok : ∀ j < k, g (j+1) = 2*g j + x j)
    (bad : g (k+1) ≠ 2*g k + x k) :
    let Y := fun t => ∑ j ∈ range t, (2:ℤ)^(t-1-j) * x j
    g (k+1) ≠ (Y (k+1) : ℚ) ∧ 2*g k + x k = (Y (k+1) : ℚ) ∧
    ((∀ i ≤ k+1, -B ≤ Y i ∧ Y i ≤ B) ∨
      (B < Y (k+1) ∧ 0 < Y m) ∨ (Y (k+1) < -B ∧ Y m < 0)) := by
  obtain ⟨_,eq,safe⟩ := ColumnSign.correct x g hb bound hk start ok
  exact ⟨fun h => bad (h.trans eq.symm),eq,safe⟩

/-- High-to-low scan: the kernel grows rather than decays. -/
theorem rank {H B : ℕ} (A C : Unit × Fin H → Unit × Fin B → ℚ)
    (eq : ∀ i h j l, C (i,h) (j,l) =
      (∑ a ∈ univ.filter (· < h), ((2:ℚ)^(h.val*B) / 2^(a.val*B)) *
        ∑ b, (2^l.val / 2^b.val) * A (i,a) (j,b)) +
      ∑ b ∈ univ.filter (· ≤ l), (2^l.val / 2^b.val) * A (i,h) (j,b)) :
    finrank ℚ (span ℚ (Set.range C)) ≤ 2 * finrank ℚ (span ℚ (Set.range A)) :=
  WordCarry.scan A C (fun h a => 2^(h.val*B) / 2^(a.val*B))
    (fun l b => 2^l.val / 2^b.val) eq

theorem allZero {m w : ℕ} (a : Fin m → Fin w → ℤ) :
    (∑ j ∈ range (2*w), (2:ℤ)^j *
      ∑ i, ∑ u : Fin w, ∑ v : Fin w,
        if u.val + v.val = j then a i u * a i v else 0) = 0 ↔
      ∀ i, (∑ u : Fin w, (2:ℤ)^u.val * a i u) = 0 := by
  rw [ColumnSign.batch,sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  simp

theorem cell {d n : ℕ} (c r : Fin n → ℝ) (E ε : ℝ) (he : 0 ≤ E) (hp : 0 ≤ ε)
    (stable : E^2 ≤ ∑ i, c i * r i)
    (diff : (∑ i, c i ^ 2) ≤ (n * 4^d) * E^2)
    (budget : (n * 4^d) * (∑ i, r i ^ 2) ≤ ε^2) : E ≤ ε :=
  ColumnSign.residual c r he hp stable diff budget

end Review.ColumnSign
