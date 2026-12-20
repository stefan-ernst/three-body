import ThreeBody.SaddleBand
import Mathlib.Tactic.Linarith

namespace Review.Saddle
open ThreeBody Set MeasureTheory

-- Compare the signed numerical label at launch with the actual
-- signed energy at a later time, allowing a changing critical value.
theorem resolved {T M η δ value : ℝ} (ht : 0 ≤ T) (hm : 0 ≤ M)
    (g a b r s j : ℝ → ℝ)
    (dg : ∀ t ∈ Icc 0 T,
      HasDerivAt g (a t*(b t+r t)+b t*(-a t+s t)+j t) t)
    (bd : ∀ t ∈ Ico 0 T, |a t| ≤ M ∧ |b t| ≤ M ∧ |r t| ≤ η ∧
      |s t| ≤ η ∧ |j t| ≤ η)
    (budget : (2*M+1)*η*T + |g 0-value| ≤ δ/4) :
    (2*δ ≤ |value| → δ ≤ |g T|) ∧ (|value| < 2*δ → |g T| ≤ 3*δ) := by
  apply SaddleBand.flag
  exact (abs_sub_le (g T) (g 0) value).trans
    ((add_le_add_left (SaddleBand.drift ht hm g a b r s j dg bd) _).trans budget)

theorem transit {T c d M ε η : ℝ} (ht : 0 ≤ T) (hc : 0 < c) (hd : 0 < d)
    (x a r F b : ℝ → ℝ)
    (dx : ∀ t ∈ Icc 0 T, HasDerivAt x (x t/a t+r t) t)
    (df : ∀ t ∈ Icc 0 T, HasDerivAt F (-b (x t)/x t) (x t))
    (data : ∀ t ∈ Ico 0 T, c ≤ a t ∧ d ≤ x t ∧ |b (x t)| ≤ M ∧
      |a t-b (x t)| ≤ ε ∧ |r t| ≤ η)
    (exit : F (x T) = 0) :
    |T-F (x 0)| ≤ (ε/c + M*η/d)*T :=
  SaddleBand.passage ht hc hd x a r F b dx df data exit

theorem displaced_area (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (small : s ≤ 1) :
    volume.real {p : ℝ × ℝ | ∃ x y : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧ |x*y| ≤ 1/2^n ∧
      |p.1-x| ≤ s ∧ |p.2-y| ≤ s} ≤ 16*(2*n+1)/2^n + 32*s :=
  SaddleBand.collar n hs small _ (fun _ h => h)

theorem total {ι : Type*} [DecidableEq ι] (grid bad : Finset ι)
    (cost : ι → ℝ) {base W : ℝ} (hp : 0 ≤ base)
    (few : (bad.card : ℝ)*W ≤ grid.card)
    (fast : ∀ i ∈ grid, i ∉ bad → cost i ≤ base)
    (slow : ∀ i ∈ grid, i ∈ bad → cost i ≤ (1+W)*base) :
    ∑ i ∈ grid, cost i ≤ grid.card*(2*base) := by
  refine SaddleBand.charge grid bad cost hp few ?_
  intro i hi
  split
  · next h => linarith [slow i hi h]
  · next h => simpa using fast i hi h

end Review.Saddle
