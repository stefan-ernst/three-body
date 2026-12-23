import ThreeBody.HistoryReset
import Mathlib.Tactic.Linarith

namespace Review.HistoryReset
open ThreeBody.HistoryReset

-- The same scan must find any passing partition, without reading it.
-- Even the failed tests above the returned partition count.
theorem pruning (test : ℕ → Bool) (b n : ℕ) (possible : Cover test b 1 n) :
    (scan test b 1).1 = true ∧
    ∃ m ≤ n, Cover test b 1 m ∧ (scan test b 1).2 + 1 = 2*m := by
  obtain ⟨hit, cost⟩ := discover possible
  obtain ⟨m, tree, eq⟩ := accepted hit
  exact ⟨hit, m, by omega, tree, eq⟩

-- Each interval can change its energy. The squared error agrees on
-- both sides of a join, but the incoming and outgoing energies need not.
theorem exit (n : ℕ) (x a z : ℕ → ℝ) {D G r : ℝ}
    (g : 1 ≤ G) (d : 0 ≤ D) (pos : ∀ i ≤ n, 0 ≤ x i)
    (start : ∀ i < n, a i ≤ G * x i)
    (finish : ∀ i < n, x (i+1) ≤ G * z i)
    (gain : ∀ i < n, z i ≤ a i + D)
    (budget : (2*G^2)^n * (x 0 + D) < r^2) : x n < r^2 :=
  lt_of_le_of_lt (le_add_of_nonneg_right d)
    (lt_of_le_of_lt (restart x a z n g d pos start finish gain) budget)

-- Repeated complex roots are indexed separately. No lower bound on
-- distances among the roots, or on the nonzero leading coefficient.
theorem disk {n : ℕ} (c z : ℂ) (r : Fin n → ℂ) (d : Fin n → ℝ) (η : ℝ)
    (small : η ≤ 1) (pos : ∀ i, 0 ≤ d i) (mass : ∑ i, d i ≤ η/2)
    (away : ∀ i, ‖z-c‖ ≤ d i * ‖c - r i‖) :
    ‖(∏ i : Fin n, (z - r i)) - ∏ i : Fin n, (c - r i)‖ ≤
      η * ‖∏ i : Fin n, (c - r i)‖ := by
  apply (factors (Finset.univ : Finset (Fin n)) (fun i => z - r i) (fun i => c - r i) d
    (fun i _ => pos i) (by linarith) (fun i _ => by simpa using away i)).trans
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

-- A large real rate would be seen in the actual gain, even when
-- only the sum of the two coupling errors is bounded.
theorem realRate (X Y : ℝ → ℝ) (a gap : ℝ)
    (one : X 0 = 1) (zero : Y 0 = 0) (pos : 0 ≤ Y 1)
    (cx : ContinuousOn X (Set.Icc 0 1)) (cy : ContinuousOn Y (Set.Icc 0 1))
    (rates : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ u v e f,
      HasDerivAt X u t ∧ HasDerivAt Y v t ∧
      2*(a+gap)*X t - e ≤ u ∧ v ≤ 2*(a-gap)*Y t + f ∧
      e + f ≤ 2*gap*(X t+Y t)) :
    Real.exp (2*a) ≤ X 1 + Y 1 := by
  apply le_trans (growth X Y a (by rw [one, zero, sub_zero]) pos (cx.sub cy) _)
    (le_add_of_nonneg_right pos)
  intro t ht
  obtain ⟨u, v, e, f, hu, hv, up, down, err⟩ := rates t ht
  exact ⟨u-v, hu.sub hv, by linarith⟩

end Review.HistoryReset
