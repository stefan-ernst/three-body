import EscapeWindow
import WindowDelay

noncomputable section
namespace Review
open ThreeBody Window Foundation Set Filter

def diameter (p : Body → Vec 3) : ℝ :=
  max (separation (p 0) (p 1)) (max (separation (p 0) (p 2)) (separation (p 1) (p 2)))

theorem diameter_eq (p : Body → Vec 3) : size (pack p) = diameter p := by
  unfold size diameter pack Space.Burrau.pair
  simp only [norm_gap, separation_symm (p 1) (p 0), separation_symm (p 2) (p 0)]

-- The witness must be an actual visit, and there can be no later one.
-- Test the packed pair and the escaper's two distances separately.
theorem last_exit (a : Launch) (l u : Probe) (ok : Window.check a l u = true) :
    0 < (l.T:ℝ) ∧ (u.T:ℝ) ≤ 2*l.T ∧
    ∃ (x v : ThreeBody.Path 3) (τ : ℝ),
      Solves (fun i => a.m i) (Ici 0) x v ∧
      x 0 = (fun i k => (a.x i k:ℝ)) ∧ v 0 = (fun i k => (a.v i k:ℝ)) ∧
      diameter (x 0) < a.R ∧ (l.T:ℝ) ≤ τ ∧ τ < u.T ∧ diameter (x τ) ≤ a.R ∧
      (∀ t > τ, (a.R:ℝ) < diameter (x t)) ∧
      (∃ b : ℝ, ∀ t ≥ (u.T:ℝ), separation (x t 1) (x t 2) < b) ∧
      (∀ i : Fin 2, Tendsto (fun t => separation (x t 0) (x t i.succ)) atTop atTop) := by
  obtain ⟨hl,hu,h0,_,x,v,f,e,τ,ht,g⟩ := Window.sound ok
  refine ⟨hl,hu,x,v,τ,f.1,f.2.1,f.2.2,?_,ht.1,ht.2,?_,?_,?_,?_⟩
  · rw [f.2.1, ← diameter_eq]; exact h0
  · rw [← diameter_eq]; exact g.1.2
  · intro t h
    rw [← diameter_eq]
    exact lt_of_not_ge fun h' => h.not_ge (g.2 ⟨g.1.1.trans h.le,h'⟩)
  · obtain ⟨_,b,_,hb⟩ := e.binary
    exact ⟨b,fun t h => by rw [← norm_gap]; exact (hb t h).2⟩
  · intro i
    fin_cases i
    · change Tendsto (fun t => separation (x t 0) (x t 1)) atTop atTop
      simpa only [pack,norm_gap] using e.first
    · change Tendsto (fun t => separation (x t 0) (x t 2)) atTop atTop
      simpa only [pack,norm_gap] using e.second

-- This is a separate existence theorem; it supplies no passing probes.
theorem delay :
    ∃ f : ℝ → Space.Triple3, ∀ K : ℝ, 0 < K → ∃ (R : ℚ) (τ : ℝ),
      0 < τ ∧ IsGreatest {t | 0 ≤ t ∧ size (f t) ≤ R} τ ∧
        ∀ s ∈ Icc 0 (K*τ), Delay.Blind (f s) := by
  obtain ⟨_,f,_,_,_,h⟩ := Delay.delay
  refine ⟨f,fun K hk => ?_⟩
  obtain ⟨R,τ,_,p,_,g,b⟩ := h K hk
  exact ⟨R,τ,p,g,b⟩

end Review
