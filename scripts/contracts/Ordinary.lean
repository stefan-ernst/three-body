import Newton
import ThreeBody.ClippedDomain

namespace Review
open ThreeBody Spatial.Clip Set

def motion (m : Fin 3 → ℝ) (p w : State) (T : ℝ) (x v : History) :=
  newton m (Icc (min 0 T) (max 0 T)) x v ∧ x 0 = p ∧ v 0 = w

theorem arc (a : Spatial.Input) (T : ℝ) (x v : History) :
    Arc a x v T ↔ motion a.m a.p a.v T x v :=
  ⟨fun h => ⟨(equations ..).mp h.sol,h.pos,h.speed⟩,
   fun h => ⟨(equations ..).mpr h.1,h.2.1,h.2.2⟩⟩

-- Both directions matter: an empty acceptance predicate cannot pass this test.
theorem dates (m : Fin 3 → ℝ) (p w : State) (hm : ∀ i, 0 < m i)
    (T : ℝ) (bits : ℕ) :
    (∃ b : Ticket, b.Accept ⟨m,p,w⟩ T bits) ↔ ∃ x v, motion m p w T x v := by
  rw [Ticket.accepts_iff (a := ⟨m,p,w⟩) hm]
  simp only [arc]

theorem neighborhood (m : Fin 3 → ℝ) (p w : State) (hm : ∀ i, 0 < m i)
    (hp : ∀ i j, i ≠ j → 0 < distance (p i) (p j)) :
    ∃ r : ℝ, 0 < r ∧ ∀ T : ℝ, |T| < r → ∀ bits : ℕ,
      ∃ b : Ticket, b.Accept ⟨m,p,w⟩ T bits := by
  let a : Spatial.Input := ⟨m,p,w⟩
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp (open_domain a) 0 (zero_mem_domain hm hp)
  refine ⟨r,hr,fun T ht bits => (mem_domain (a := a) hm T bits).mp (h ?_)⟩
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht

end Review
