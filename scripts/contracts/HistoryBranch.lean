import ThreeBody.HistoryBranch

namespace Review.HistoryBranch
open Module

-- A residual matrix on start data is allowed to depend on the block.
-- The claim does not require a lower bound on its least singular value.
theorem choose {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Submodule ℝ E) (R : E →ₗ[ℝ] F) (x : E)
    (d a b ρ : ℝ) (hd : 0 < d) (ha : 0 ≤ a)
    (far : ∀ y ∈ U, d ≤ ‖x-y‖)
    (inherited : ∀ y ∈ U, ‖R y‖ ≤ a*‖y‖)
    (safe : a*(d+‖x‖)+b ≤ ρ*d)
    (few : ∀ V : Submodule ℝ E, (∀ z ∈ V, ‖R z‖ ≤ ρ*‖z‖) →
      finrank ℝ V ≤ finrank ℝ U) : b < ‖R x‖ :=
  ThreeBody.HistoryBranch.forced U R x hd ha far inherited safe few

theorem novelty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (S : Submodule ℝ E) (rows v : Fin n → E) (actual : E)
    (δ : ℝ) (pos : 0 < δ)
    (miss : ∀ y ∈ S, δ < ‖actual-y‖)
    (earlier : ∀ i, v i ∈ S)
    (approx : ∀ i, (n:ℝ)*‖rows i-v i‖ ≤ δ/2)
    (c : Fin n → ℝ) (hc : ∀ i, |c i| ≤ 1) :
    δ/2 < ‖actual - ∑ i, c i • rows i‖ :=
  ThreeBody.HistoryBranch.hidden rows S actual δ pos miss v earlier approx c hc

theorem precision (k h : ℕ) :
    128 * 128^((h+1)^k-1) * 128^((h+1)^(k+1)-1) ≤
      128^((h+1+1)^(k+1)-1) :=
  ThreeBody.HistoryBranch.reserve k h

end Review.HistoryBranch
