import ThreeBody.SimilarityGrid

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
  refine grid (by decide : 3 ≠ 0) hs (C := C + 6*C) (by positivity) hb ha openSets ?_
    row support Good transfer
  filter_upwards [bands] with B h
  obtain ⟨int, q, n, L, P, cut, sum, sizes⟩ := h
  refine ⟨int, sum.trans (add_le_add le_rfl (octaves hc cut ?_))⟩
  intro j hj
  have le : ((2:ℝ)^j)^3 ≤ 2^B := le_trans (by gcongr; norm_num) cut
  exact shell (one_le_pow₀ (by norm_num)) le hc (sizes j hj).1 (sizes j hj).2

-- TB-130. Both column groups are functions on the same parameter space.
-- Only the first moment, pair incidences and large-count cover are assumed.
open ThreeBody.SimilarityGrid in
theorem scaledGrid {X U : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [MeasurableSpace U] (ν : Measure U) [IsFiniteMeasure ν]
    (μ : Measure X) [IsFiniteMeasure μ] [Measure.OuterRegular μ]
    (S : Set X) (hs : MeasurableSet S)
    (W : Set (Fin 12 → ℝ)) (G : ℕ → Finset (Fin 12 → ℝ))
    (w : ℕ → (Fin 12 → ℝ) → X → ℝ)
    (C b a : ℝ) (m : ℕ) (hc : 0 < C) (hb : b < μ.real S) (ha : 0 < a)
    (openSets : ∀ V : Set X, S ⊆ V → IsOpen V → ∀ d < μ.real S,
      ∀ᶠ B in atTop, d < ∫ x in V, ∑ g ∈ G B, w B g x ∂μ)
    (overlap : ∀ᶠ B in atTop,
      Integrable (fun x => (∑ g ∈ G B, w B g x)^2) μ ∧
      ∃ (K : ℝ) (M : Bool → U → ℝ), 0 < K ∧
        Integrable (fun u => (1+M true u)^2 * (1+M false u)^2) ν ∧
        (∫ x, (∑ g ∈ G B, w B g x)^2 ∂μ) ≤
          C*(∫ u, (1+M true u)^2 * (1+M false u)^2 ∂ν) ∧
        ∀ s, (∀ u, 0 ≤ M s u) ∧ Integrable (M s) ν ∧
          Integrable (fun u => M s u ^ 4) ν ∧ (∫ u, M s u ∂ν) ≤ C/K^3 ∧
          ∃ (n : ℕ) (E : ℕ × ℕ → Set U),
            (∀ i < n, ∀ j < n, MeasurableSet (E (i,j)) ∧
              ν.real (E (i,j)) ≤ C*((2:ℝ)^i)^6*(2^j)^4/K^12 ∧ (j < i → E (i,j) = ∅)) ∧
            ∀ u, C*K < M s u → ∃ i < n, ∃ j < n, u ∈ E (i,j) ∧
              M s u ≤ C*K^3/(2^i*(2^j)^2))
    (row : ∀ᶠ B in atTop, ∀ g ∈ G B, Integrable (w B g) μ ∧
      (∀ x, 0 ≤ w B g x) ∧ ∫ x, w B g x ∂μ ≤ 1/((2:ℝ)^B)^12)
    (support : ∀ᶠ B in atTop, ∀ g ∈ G B, ∀ x ∈ S, 0 < w B g x →
      ∃ z ∈ W, dist g z ^ 2 * ((2:ℝ)^B)^3 ≤ 1)
    (Good : (Fin 12 → ℝ) → ℝ → Prop)
    (transfer : ∀ z ∈ W, ∀ y H, 1 ≤ H →
      dist y z * (1+Real.log H)^m ≤ a → Good y H) :
    ∀ᶠ B in atTop, ∃ A : Finset (Fin 12 → ℝ), A ⊆ G B ∧ b*((2:ℝ)^B)^12 < A.card ∧
      ∀ g ∈ A, ∀ H : ℝ, 1 ≤ H → (1+Real.log H)^(2*m) ≤ a^2*((2:ℝ)^B)^3 → Good g H := by
  refine grid (by decide : 2 ≠ 0) hs (C := C*(ν.real Set.univ*8 + 8*(C^4 + 4*C^5)))
    (by positivity) hb ha openSets ?_ row support Good transfer
  filter_upwards [overlap] with B h
  obtain ⟨int, K, M, hk, joint, bound, data⟩ := h
  have estimates (s) : ∫ u, M s u ^ 4 ∂ν ≤ C^4 + 4*C^5 := by
    obtain ⟨nn, mi, fi, first, n, E, events, large⟩ := data s
    exact fourth hc hk nn mi fi first events large
  exact ⟨int, bound.trans (mul_le_mul_of_nonneg_left (mixed (data true).2.2.1
    (data false).2.2.1 joint (estimates true) (estimates false)) hc.le)⟩

end Review
