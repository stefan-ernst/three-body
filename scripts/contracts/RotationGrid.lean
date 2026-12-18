import ThreeBody.RotationGrid

namespace Review
open MeasureTheory Filter ThreeBody.RotationGrid

-- TB-128. The Fourier decomposition, pair counts and cap estimates are
-- external. No moment bound or sampling assumption on the thin set itself.
theorem submesh {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [Measure.OuterRegular μ]
    (S : Set X) (hs : MeasurableSet S)
    (W : Set (Fin 12 → ℝ)) (G : ℕ → Finset (Fin 12 → ℝ))
    (w : ℕ → (Fin 12 → ℝ) → X → ℝ)
    (C b a : ℝ) (m : ℕ) (hc : 0 ≤ C) (hb : b < μ.real S) (ha : 0 < a)
    (openSets : ∀ U : Set X, S ⊆ U → IsOpen U → ∀ d < μ.real S,
      ∀ᶠ B in atTop, d < ∫ x in U, ∑ g ∈ G B, w B g x ∂μ)
    (bands : ∀ᶠ B in atTop,
      Integrable (fun x => (∑ g ∈ G B, w B g x)^2) μ ∧
      ∃ (q n : ℕ) (L : ℕ → ℝ) (P : ℕ → ℕ → ℝ),
        ((2:ℝ)^q)^3 ≤ 2^B ∧
        (∫ x, (∑ g ∈ G B, w B g x)^2 ∂μ) ≤ C +
          ∑ j ∈ Finset.range (q+1), (L j + ∑ i ∈ Finset.range n, P j i) ∧
        ∀ j ≤ q, let K := (2:ℝ)^j
                 L j ≤ C*K^6 / (2^B*K)^2 ∧
                 ∀ i < n, let t := ((1:ℝ)/2)^i
                          P j i ≤ C*K^12*t^3 / ((2^B*K)^3*t))
    (row : ∀ᶠ B in atTop, ∀ g ∈ G B, Integrable (w B g) μ ∧
      (∀ x, 0 ≤ w B g x) ∧ ∫ x, w B g x ∂μ ≤ 1/((2:ℝ)^B)^12)
    (support : ∀ᶠ B in atTop, ∀ g ∈ G B, ∀ x ∈ S, 0 < w B g x →
      ∃ z ∈ W, dist g z ^ 3 * ((2:ℝ)^B)^4 ≤ 1)
    (Good : (Fin 12 → ℝ) → ℝ → Prop)
    (transfer : ∀ z ∈ W, ∀ y H, 1 ≤ H →
      dist y z * (1+Real.log H)^m ≤ a → Good y H) :
    ∀ᶠ B in atTop, ∃ A : Finset (Fin 12 → ℝ), A ⊆ G B ∧ b*((2:ℝ)^B)^12 < A.card ∧
      ∀ g ∈ A, ∀ H : ℝ, 1 ≤ H → (1+Real.log H)^(3*m) ≤ a^3*((2:ℝ)^B)^4 → Good g H := by
  refine grid hs (C := C + 6*C) (by positivity) hb ha openSets ?_ row support Good transfer
  filter_upwards [bands] with B h
  obtain ⟨int, q, n, L, P, cut, sum, sizes⟩ := h
  refine ⟨int, sum.trans (add_le_add le_rfl (octaves hc cut ?_))⟩
  intro j hj
  have le : ((2:ℝ)^j)^3 ≤ 2^B := le_trans (by gcongr; norm_num) cut
  exact shell (one_le_pow₀ (by norm_num)) le hc (sizes j hj).1 (sizes j hj).2

end Review
