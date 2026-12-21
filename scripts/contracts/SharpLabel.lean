import ThreeBody.SharpLabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace Review.SharpLabel
open scoped Topology

-- The order and bound must precede the choice of the pair, depth,
-- carriers and localized differences. No band assumption after scale zero.
theorem bin {E I : Type} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [BaireSpace E]
    (p : ℕ → Seminorm ℝ E)
    (basis : ∀ U ∈ 𝓝 (0 : E), ∃ m : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ f, p m f < r → f ∈ U)
    (ev : I → E →L[ℝ] ℝ) (dist : I → ℝ) (nn : ∀ i, 0 ≤ dist i)
    (ideal : ∀ f, ∃ C : ℝ, ∀ i, |ev i f| ≤ C * dist i) :
    ∃ m : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ (i : I) (N j out : ℕ) (a δ z : ℝ)
      (x y g w : ℕ → ℝ), 0 < δ → K * dist i ≤ δ/16 →
      let rate := a + δ*j
      |g 0 - rate| ≤ w 0 →
      |x 0 - y 0| ≤ δ/16 →
      (∀ k < N, δ ≤ w (k+1)) →
      (∀ k < N, |g k - rate| ≤ w k → |x k - rate| ≤ w (k+1)/4) →
      (∀ k < N, |g (k+1) - y k| ≤ w (k+1)/4) →
      (∀ k < N, |g k - rate| ≤ w k → |g (k+1) - rate| ≤ w (k+1) →
        ∃ F : E, ev i F = (x (k+1)-x k) - (y (k+1)-y k) ∧
          p m F ≤ 1/((k:ℝ)+1) - 1/((k:ℝ)+2)) →
      (|g N - rate| ≤ w N → |x N - rate| ≤ δ/16) →
      |z-y N| ≤ δ/16 →
      |z-(a+δ*out)| ≤ |z-rate| → out = j := by
  obtain ⟨m,K,hK,loss⟩ := ThreeBody.SharpLabel.finiteLoss p basis ev dist nn ideal
  refine ⟨m,K,hK,?_⟩
  intro i N j out a δ z x y g w hd budget rate initial base wide near move localize
    terminal rounding best
  have step (k : ℕ) (hk : k < N) (left : |g k - rate| ≤ w k)
      (right : |g (k+1) - rate| ≤ w (k+1)) :
      |(x (k+1)-x k) - (y (k+1)-y k)| ≤ δ/16 * ThreeBody.SharpLabel.weight k := by
    obtain ⟨F,hF,bound⟩ := localize k hk left right
    have pos := ThreeBody.SharpLabel.weight_pos k
    rw [← hF]
    exact (loss F i _ pos bound).trans (mul_le_mul_of_nonneg_right budget pos.le)
  obtain ⟨band,err⟩ := ThreeBody.SharpLabel.track hd x y g w initial base wide near move
    step N le_rfl
  apply ThreeBody.SharpLabel.nearest hd _ best
  change |z-rate| < δ/2
  rw [abs_sub_comm (x N)] at err
  linarith [terminal band,abs_sub_le z (y N) rate,abs_sub_le (y N) (x N) rate,
    show 0 < δ * (1/((N:ℝ)+1)) by positivity]

end Review.SharpLabel
