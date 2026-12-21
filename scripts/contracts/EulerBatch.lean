import ThreeBody.EulerBatch
import Mathlib.Tactic.Linarith

namespace Review.EulerBatch
open ThreeBody EulerBatch Polynomial

-- Start with the characteristic equation, not a separation assumption.
theorem center {w v : ℝ} (hw : 1 < w) (hv : 0 < v)
    (eq : v^4 + (w^2-2)*v^2 - (w^2-1)*(2*w^2+1) = 0) :
    w < v ∧ v < w+1 ∧ ∀ x y z : ℝ, w ≤ x → x ≤ v → w ≤ y → y ≤ v →
      1 ≤ z → z ≤ v → x+y ≠ z ∧ x+z ≠ y ∧ y+z ≠ x := by
  have h := frequencies hw hv (by unfold planar; linarith)
  exact ⟨h.1,h.2,fun _ _ _ a b c d e f => noSum hw h.2 ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩⟩

-- Different terminal parameters may be used for different candidate
-- rows. Actual observations are noisy and need not be polynomials.
theorem joint {m D : ℕ} (P : Fin m → ℝ[X]) (deg : ∀ i, (P i).natDegree ≤ D)
    (S : Finset (Fin m → Bool)) (Y : ℝ → Fin m → ℝ) {δ : ℝ}
    (rows : ∀ b ∈ S, ∃ u : ℝ, ∀ i,
      |Y u i - (P i).eval u| ≤ δ ∧ δ < |Y u i| ∧ (b i = true ↔ 0 < Y u i)) :
    S.card ≤ m*D + 1 := by
  have bound : (∑ i, (P i).natDegree) ≤ m*D := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => deg i))
  apply le_trans _ (Nat.add_le_add_right bound 1)
  apply patterns
  intro b hb
  obtain ⟨u,h⟩ := rows b hb
  refine ⟨u,fun i => ?_⟩
  obtain ⟨err,gap,sign⟩ := h i
  obtain ⟨l,r⟩ := abs_le.mp err
  split
  next yes =>
    rw [abs_of_pos (sign.mp yes)] at gap
    linarith
  next no =>
    rw [abs_of_nonpos (le_of_not_gt (mt sign.mpr no))] at gap
    linarith

end Review.EulerBatch
