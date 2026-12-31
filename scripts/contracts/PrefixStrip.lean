import ThreeBody.PrefixStrip

noncomputable section
namespace Review.PrefixStrip
open ThreeBody Set

/-- A strict derivative excess forces a finite reading on an ordinary
member when the sampled readings control the real traces. The latter
implication is the physical clock argument, not a complex estimate. -/
theorem separation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℕ) (h ε : ℝ) (hh : 0 < h) (f : ℕ → ℂ → E)
    (start : ∀ z : ℂ, |z.re| ≤ 1 → DifferentiableAt ℂ (f 0) z ∧ ‖f 0 z‖ ≤ 1)
    (step : ∀ i < n, ∀ z : ℂ, DifferentiableAt ℂ (f i) z → ‖f i z‖ ≤ 1 →
      DifferentiableAt ℂ (f (i+1)) z ∧ ‖f (i+1) z‖ ≤ Real.exp 1)
    (center : f n 0 = 0)
    (large : Real.exp ((n:ℝ)/h) < ‖deriv (f n) 0‖)
    (bad : ℕ → Set ℝ) (answer : ℕ → ℝ → ℝ)
    (pin : ∀ i < n, 0 ∉ bad i)
    (charts : ∀ i < n, ∀ x : ℝ, ∃ U : Set ℝ, x ∈ U ∧ IsOpen U ∧ IsPreconnected U ∧
      ∃ g : ℝ → ℝ, AnalyticOnNhd ℝ g U ∧ ∀ y ∈ U, y ∈ bad i ↔ g y = 0)
    (cont : ∀ i < n, Continuous (answer i))
    (clock : (∀ i < n, ∀ x, answer i x ≤ ε) →
      ∀ i < n, ∀ z : ℂ, z.re = 0 → ‖f (i+1) z‖ ≤ Real.exp (-h)) :
    ∃ i < n, ∃ x ∉ bad i, ε < answer i x := by
  by_contra! small
  have readings (i : ℕ) (hi : i < n) (x : ℝ) : answer i x ≤ ε := by
    have dense := PrefixStrip.ordinary _ (pin i hi) (charts i hi)
    exact closure_minimal (t := {y | answer i y ≤ ε}) (fun y hy => small i hi y hy)
      (isClosed_le (cont i hi) continuous_const) (dense x)
  refine large.not_ge (PrefixStrip.derivative f n hh start ?_ (clock readings) center)
  intro i hi r _ onStrip z hz
  exact step i hi z (onStrip z hz).1 (onStrip z hz).2

theorem clocks (n : ℕ) (a b : ℕ → ℝ) (u : ℝ)
    (init : a 0 = 0 ∧ b 0 = 0)
    (localError : ∀ i < n, |(a (i+1) - b (i+1)) - (a i - b i)| ≤ u) :
    |a n - b n| ≤ n * u := by
  refine PrefixStrip.drift a b n u (init.1.trans init.2.symm) ?_
  intro i hi
  convert localError i hi using 2
  ring

/-- Apply the restricted prefix bound to an initially normal column,
allowing a new inhomogeneous term in the tangent rows at every step. -/
theorem column {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) (A B L : ℕ → V →L[ℝ] V) (y : ℕ → V)
    {M K : ℝ} (hm : 0 ≤ M) (hk : 0 ≤ K) (zero : y 0 = 0)
    (init : A 0 = ContinuousLinearMap.id ℝ V)
    (inverse : ∀ i ≤ n, ∀ v, A i (B i v) = v)
    (prop : ∀ i < n, ∀ v, A (i+1) v = L i (A i v))
    (gain : ∀ i ≤ n, ‖A i‖ ≤ M) (back : ∀ i ≤ n, ‖B i‖ ≤ K * M^7)
    (forcing : ∀ i < n, ‖y (i+1) - L i (y i)‖ ≤ K) :
    ‖y n‖ ≤ n * K^2 * M^8 := by
  have est := PrefixStrip.shear n A B L y (fun i => y (i+1) - L i (y i))
    hm hk init inverse prop (fun i _ => by abel) (gain n le_rfl) back forcing
  rw [zero,norm_zero] at est
  exact est.trans_eq (by ring)

end Review.PrefixStrip
