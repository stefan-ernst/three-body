import ThreeBody.ProjectedClock
import ThreeBody.ClockEnvelope

namespace Review.ProjectedClock
open ThreeBody

variable {m : Body → ℝ} {I : Set ℝ} {x v : Path 3} {k : Fin 3}

def cone (p : Triple) (k : Fin 3) :=
  0 < p 1 k - p 0 k ∧ 0 < p 2 k - p 1 k ∧
  separation (p 0) (p 1) ≤ 8 * (p 1 k - p 0 k) ∧
  separation (p 1) (p 2) ≤ 8 * (p 2 k - p 1 k)

private theorem ordered {p : Triple} (h : cone p k) :
    ThreeBody.ProjectedClock.Ordered p k :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩

noncomputable def rate (p v : Triple) (k : Fin 3) (i j : Body) :=
  (v j k - v i k) / (p j k - p i k)

noncomputable def pull (m : Body → ℝ) (p : Triple) :=
  (m 0 + m 1) * (separation (p 0) (p 1)^3)⁻¹ +
  (m 1 + m 2) * (separation (p 1) (p 2)^3)⁻¹ +
  (m 0 + m 2) * (separation (p 0) (p 2)^3)⁻¹

theorem charge (H : Solves m I x v) {t : ℝ} (ht : t ∈ I) (h : cone (x t) k) :
    ∃ d, HasDerivAt (fun s => rate (x s) (v s) k 0 1 + rate (x s) (v s) k 1 2 +
      8192 * rate (x s) (v s) k 0 2) d t ∧
      pull m (x t)/2 + (rate (x t) (v t) k 0 1 ^ 2 + rate (x t) (v t) k 1 2 ^ 2 +
      8192 * rate (x t) (v t) k 0 2 ^ 2) ≤ -d :=
  ThreeBody.ProjectedClock.curvature H ht (ordered h)

theorem all_edges (H : Solves m I x v) {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (short : 16388 * (b-a) ≤ δ) (hs : Set.Icc (a-δ) (b+δ) ⊆ I)
    (ho : ∀ r ∈ Set.Icc (a-δ) (b+δ), cone (x r) k) {i j : Body} (hij : i < j) :
    separation (x b i) (x b j) ≤ 24 * separation (x a i) (x a j) :=
  ThreeBody.ProjectedClock.comparable H hab hδ short hs (fun r h => ordered (ho r h)) hij

theorem free_fall (H : Solves m I x v) {t δ : ℝ} (hδ : 0 < δ)
    (hs : Set.Icc (t-2*δ) (t+2*δ) ⊆ I)
    (ho : ∀ r ∈ Set.Icc (t-2*δ) (t+2*δ), cone (x r) k) :
    δ^2 * pull m (x t) ≤ 2 * 24^3 * 16388^2 :=
  ThreeBody.ProjectedClock.interior H hδ hs (fun r h => ordered (ho r h))

theorem common_clock {ι τ : Type*} [Fintype ι] {n : ℕ}
    (f : ι → τ → ℝ) (hf : ∀ i t, 0 ≤ f i t) {ε : ℝ} (he : 0 ≤ ε)
    (u : ι → Fin n → ℝ) (v : τ → Fin n → ℝ)
    (basis : ∃ s : Fin n → ι, (Matrix.of fun j l => u (s j) l).det ≠ 0)
    (fit : ∀ i t, |f i t ^ 2 - ∑ j, u i j * v t j| ≤ ε^2) :
    ∃ s : Fin n → ι, ∀ i t, f i t ≤ ε + ∑ j, (f (s j) t + ε) :=
  ThreeBody.ClockEnvelope.envelope f hf he u v basis fit

end Review.ProjectedClock
