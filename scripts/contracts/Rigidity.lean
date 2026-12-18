import ThreeBody.ReturnRigidity

namespace Review
open ThreeBody.ReturnRigidity

-- A single earlier date must work on the full carrier, for all 18
-- coordinates and all sampled tangent directions at once. The chart
-- remainders, filling and finite-horizon bounds are still inputs.
theorem common_date {M : Set (Fin 18 → ℝ)} (S : M → M) (x : M)
    {Y : Type} (u : Y → M) (v : ℕ → Y → M) (D : ℕ → Y → Fin 18 → ℝ)
    (B δ r e : ℕ → ℝ) (N : ℕ)
    (budget : ∀ n ≥ N, 0 ≤ B n ∧ 0 < r n ∧
      max (3*B n*δ n) ((6*B n*δ n+2*e n)/r n) ≤ 1/(n+1:ℝ) - 1/(n+2:ℝ))
    (net : ∀ n ≥ N, ∀ y, ∃ i ≤ 2^n, dist (S^[i] x) y ≤ δ n)
    (lip : ∀ n ≥ N, ∀ k ≤ 2^(n+1), ∀ a b, dist (S^[k] a) (S^[k] b) ≤ B n * dist a b)
    (rem : ∀ n ≥ N, ∀ k ≤ 2^(n+1), ∀ y,
      ‖(S^[k] (v n y)).val - (S^[k] (u y)).val - r n • D k y‖ ≤ e n) :
    ∀ k : ℕ, ∃ i ≤ 2^N, ∀ y,
      dist (S^[k] (u y)) (S^[i] (u y)) ≤ 1/(N+1:ℝ) ∧
      dist (D k y) (D i y) ≤ 1/(N+1:ℝ) := by
  intro k
  refine jets S x Subtype.val u v D (fun n => 2^n) B δ r e (fun n => 1/(n+1:ℝ))
    (fun _ _ => rfl) (fun _ => by positivity) ?_ net lip rem (N+k) (by omega)
    k ((Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le)
  intro n hn
  obtain ⟨hb,hr,h⟩ := budget n hn
  refine ⟨Nat.pow_le_pow_right (by decide) (Nat.le_succ _),hb,hr,?_⟩
  rw [show 2*(3*B n*δ n) = 6*B n*δ n by ring, Nat.cast_succ,
    show (n:ℝ)+1+1 = n+2 by ring]
  exact h

-- The spectral estimate must not require any arithmetic premise.
theorem hit_opposite (z : ℂ) (unit : ‖z‖ = 1) (N : ℕ)
    (hit : ∃ i ≤ N, 1 ≤ ‖z^i-1‖) : 1 ≤ N * ‖z-1‖ := divisor unit hit

end Review
