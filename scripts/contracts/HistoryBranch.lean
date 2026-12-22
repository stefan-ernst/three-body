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

theorem scaledChoice {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Submodule ℝ E) (R : E →ₗ[ℝ] F) (x y : E) (hy : y ∈ U)
    (d a b ρ : ℝ) (hd : 0 < d) (ha : 0 ≤ a)
    (far : ∀ z ∈ U, d ≤ ‖x-z‖)
    (inherited : ∀ z ∈ U, ‖R z‖ ≤ a*‖z‖)
    (safe : a*(d+‖x-y‖) + (b + ‖R y‖) ≤ ρ*d)
    (few : ∀ V : Submodule ℝ E, (∀ z ∈ V, ‖R z‖ ≤ ρ*‖z‖) →
      finrank ℝ V ≤ finrank ℝ U) : b < ‖R x‖ :=
  ThreeBody.HistoryBranch.relative U R x y hy hd ha far inherited safe few

theorem restriction {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Submodule ℝ E) (R : E →ₗ[ℝ] F) (T : E →ₗ[ℝ] E)
    (x y x' : E) (hy : y ∈ U) (best : ∀ z ∈ U, ‖x-y‖ ≤ ‖x-z‖)
    (C a e : ℝ) (hc : 0 ≤ C) (ha : 0 ≤ a)
    (res : ∀ z ∈ U, ‖R z‖ ≤ a*‖z‖)
    (stability : ∀ z ∈ U, ‖x-z‖ ≤ C*(‖x'-T z‖ + ‖R z‖ + e))
    (small : 8*C*a ≤ 1) (absErr : 4*C*(‖R y‖ + e) ≤ ‖x-y‖)
    (z : E) (hz : z ∈ U) : ‖x-y‖ ≤ 2*C*‖x'-T z‖ :=
  ThreeBody.HistoryBranch.transfer U R T x y x' hy best hc ha res stability small absErr z hz

theorem newStart {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : Submodule ℝ E) (R : E →ₗ[ℝ] F) (x y z : E)
    (hy : y ∈ V) (hz : z ∈ V) (best : ∀ w ∈ V, ‖x-z‖ ≤ ‖x-w‖)
    (a : ℝ) (ha : 0 ≤ a) (op : ∀ w ∈ V, ‖R w‖ ≤ a * ‖w‖) :
    ‖R z‖ ≤ ‖R y‖ + 2*a*‖x-y‖ :=
  ThreeBody.HistoryBranch.projected V R x y z hy hz best ha op

theorem additive (b k i : ℕ) (hi : i ≤ b) :
    i * ((b+2)^(k+1) * 200 + 130) + (b+2)^(k+1) * 200 + 200 ≤
      (b+2)^(k+2) * 200 :=
  ThreeBody.HistoryBranch.scaledReserve b k i hi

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
