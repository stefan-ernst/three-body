import ThreeBody.ShortLabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace Review.ShortLabel
open ThreeBody Finset

def wave (x : ℝ) := Complex.exp (↑(2*Real.pi*x) * Complex.I)

-- An independent reader: split an integer interval in half, comparing
-- to the half-integer immediately below the first upper-half label.
def read (a ρ : ℝ) (u v : ℂ) (r : ℕ → ℂ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | n+1, lo =>
    let k := lo + 2^n
    let y := a + ρ*((k:ℝ)-1/2)
    let yes := if y < -1/8 then true else if 1/8 < y then false
      else decide (0 < (v/u*r k).im)
    read a ρ u v r n (if yes then k else lo)

-- g is already incorporated in a = S(λ₀-g); ρ = S/H.
-- `near` compares to a reference filter on the coarse grid.
theorem exact_bin (n j : ℕ) (bound : j < (2^n)^2) (a ρ : ℝ) (r : ℕ → ℂ)
    (pos : 0 < ρ) (small : ρ ≤ 1)
    (z near ref u v c : ℂ) (hz : 0 < ‖z‖)
    (pass : ‖z-near‖ ≤ ‖z‖/4) (weak : ‖ref-near‖ ≤ ‖z‖/8)
    (maximum : ‖ref‖ ≤ ‖u‖) (coarse : ‖u-c‖ ≤ ‖z‖/8)
    (stop : 1/8 < |a+ρ*j| → ‖c‖ ≤ ‖z‖/8)
    (pair : |a+ρ*j| ≤ 1/8 →
      ‖u-c‖ ≤ ‖z‖*ρ/64 ∧ ‖v-c*wave (a+ρ*j)‖ ≤ ‖z‖*ρ/64)
    (rot : ∀ k : ℕ, |a+ρ*((k:ℝ)-1/2)| ≤ 1/8 →
      ‖r k - wave (-(a+ρ*((k:ℝ)-1/2)))‖ ≤ ρ/16) :
    read a ρ u v r (2*n) 0 = j := by
  obtain ⟨hit, arc⟩ := ThreeBody.ShortLabel.locate hz pass weak maximum coarse stop
  have h := pair arc
  have eq (m lo : ℕ) : read a ρ u v r m lo =
      ThreeBody.ShortLabel.search (ThreeBody.ShortLabel.above (v/u) r a ρ) m lo := by
    induction m generalizing lo with
    | zero => rfl
    | succ m ih =>
      rw [read, ThreeBody.ShortLabel.search]
      exact ih _
  rw [eq]
  exact ThreeBody.ShortLabel.recover _ j (by rwa [Nat.mul_comm, pow_mul]) _ _ _ _
    pos small arc (ThreeBody.ShortLabel.quotient hz hit h.1 h.2) rot

theorem sidebands {ι : Type*} [Fintype ι] (N B : ℕ) (c : ι → ℂ) (x : ι → ℝ)
    (mesh : ∀ k, |x k| ≤ 1/2) (gap : ∀ k, 1 ≤ N*|x k|) :
    ‖∑ k, c k * ((∑ i ∈ range N, wave (x k)^i) / (N:ℂ))^B‖ ≤
      (∑ k, ‖c k‖) * (1/2:ℝ)^B :=
  ThreeBody.ShortLabel.stop N B c x mesh gap

theorem long_box (M : ℕ) (x : ℝ) (mesh : |x| ≤ 1/2) (far : 1/8 < |M*x|) :
    ‖(∑ i ∈ range (32*M), wave x^i) / ((32*M:ℕ):ℂ)‖ ≤ 1/8 := by
  apply ThreeBody.ShortLabel.attenuation _ _ _ mesh (by norm_num)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at far
  push_cast
  linarith

end Review.ShortLabel
