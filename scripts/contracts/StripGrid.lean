import ThreeBody.StripGrid

namespace Review.Strips
open MeasureTheory Filter Finset

-- TB-152. The whole-row cap applies even to intersecting strips.
theorem union {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (G I : Finset ℕ) (v : ℕ → X → ℝ) (lost : ℕ → ℝ) (part : ℕ → ℕ → ℝ)
    (p : ℕ → X → ℝ) (vi : ∀ g ∈ G, Integrable (v g) μ)
    (pos : ∀ g ∈ G, ∀ x, 0 ≤ v g x)
    (paid : ∀ g ∈ G, Integrable (fun x => v g x * min 1 (∑ i ∈ I, p i x)) μ)
    (whole : ∀ g ∈ G, lost g ≤ ∫ x, v g x ∂μ)
    (cover : ∀ g ∈ G, lost g ≤ ∑ i ∈ I, part g i)
    (strip : ∀ g ∈ G, ∀ i ∈ I, ∀ x, 0 < v g x →
      part g i ≤ (∫ y, v g y ∂μ) * p i x) :
    ∑ g ∈ G, lost g ≤ ∫ x, (∑ g ∈ G, v g x) * min 1 (∑ i ∈ I, p i x) ∂μ :=
  ThreeBody.StripGrid.charge G I v lost part p _ (fun _ => rfl) vi pos paid whole cover strip

-- The only second moment here is on J, the coarser comb. E L is
-- tested at fixed finite cutoff; S is the full divisor set.
theorem fixedWindow {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : Set X) (E : ℝ → Set X) (J : ℕ → X → ℝ)
    (W : Set (Fin 12 → ℝ)) (G : ℕ → Finset (Fin 12 → ℝ))
    (w : ℕ → (Fin 12 → ℝ) → X → ℝ) (C b a : ℝ)
    (hc : 0 < C) (hb : b < μ.real S) (ha : 0 < a)
    (finite : ∀ L : ℝ, 1 ≤ L → ∀ u < μ.real S,
      ∀ᶠ B in atTop, u < ∫ x in E L, ∑ g ∈ G B, w B g x ∂μ)
    (moment : ∀ᶠ B in atTop, Integrable (fun x => J B x ^ 2) μ ∧
      ∫ x, J B x ^ 2 ∂μ ≤ C)
    (strips : ∀ L : ℝ, 1 ≤ L → ∀ᶠ B in atTop,
      ∃ (M : ℝ) (q n : ℕ) (h : X → ℝ), M^250 = 2^B ∧ L ≤ M ∧ L*2^q ≤ 2*M^75 ∧
        Integrable h μ ∧ Integrable (fun x => J B x*h x) μ ∧
        (∀ x, h x ∈ Set.Icc (0:ℝ) 1) ∧
        (∫ x, h x ∂μ) ≤ C*((∑ i ∈ range q, (L*2^i)^5*(1/(L*2^i)^6 + 1/M^376)) +
          ∑ i ∈ range n, (L*2^q*2^i)^5*(1/M^376)*((L*2^q)/(L*2^q*2^i))^6) ∧
        (∫ x in E L, ∑ g ∈ G B, w B g x ∂μ) ≤
          (∫ x in S, ∑ g ∈ G B, w B g x ∂μ) + (∫ x, J B x*h x ∂μ) + 1/L)
    (row : ∀ᶠ B in atTop, ∀ g ∈ G B, Integrable (w B g) μ ∧
      (∀ x, 0 ≤ w B g x) ∧ ∫ x, w B g x ∂μ ≤ 1/((2:ℝ)^B)^12)
    (support : ∀ᶠ B in atTop, ∀ g ∈ G B, ∀ x ∈ S, 0 < w B g x →
      ∃ z ∈ W, dist g z ^ 5 * ((2:ℝ)^B)^9 ≤ 1)
    (Good : (Fin 12 → ℝ) → ℝ → Prop)
    (localStep : ∀ z ∈ W, ∀ y H, 1 ≤ H →
      dist y z * (1+Real.log H)^6 ≤ a → Good y H) :
    ∀ᶠ B in atTop, ∃ A : Finset (Fin 12 → ℝ), A ⊆ G B ∧ b*((2:ℝ)^B)^12 < A.card ∧
      ∀ g ∈ A, ∀ H : ℝ, 1 ≤ H → (1+Real.log H)^30 ≤ a^5*((2:ℝ)^B)^9 → Good g H := by
  have mass := ThreeBody.StripGrid.capture (F := fun B x => ∑ g ∈ G B, w B g x)
    hc hb finite moment strips
  filter_upwards [mass, row, support] with B hm hr hs
  obtain ⟨A, sub, size, hit⟩ := ThreeBody.RotationGrid.rows hm hr
  rw [← mul_div_assoc, mul_one, lt_div_iff₀ (by positivity)] at size
  refine ⟨A, sub, size, fun g hg H lo hi => ?_⟩
  obtain ⟨x, hx, hw⟩ := hit g hg
  obtain ⟨z, hz, near⟩ := hs g (sub hg) x hx hw
  exact localStep z hz g H lo
    (ThreeBody.RotationGrid.radius (m := 6) (by decide : 5 ≠ 0) ha lo near hi)

end Review.Strips
