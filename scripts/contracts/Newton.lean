import ThreeBody

/- Reference in Cartesian components. Do not use the project's acceleration,
   distance, coordinate packing, or trajectory predicate in the specification. -/
noncomputable section
namespace Review
open ThreeBody

abbrev State := Fin 3 → Fin 3 → ℝ
abbrev History := ℝ → State

def distance (a b : Fin 3 → ℝ) := Real.sqrt (∑ k, (b k - a k)^2)

def newton (m : Fin 3 → ℝ) (D : Set ℝ) (x v : History) : Prop :=
  (∀ i, 0 < m i) ∧
  (∀ t ∈ D, ∀ i j, i ≠ j → 0 < distance (x t i) (x t j)) ∧
  (∀ t ∈ D, ∀ i k, HasDerivAt (fun s => x s i k) (v t i k) t) ∧
  (∀ t ∈ D, ∀ i k, HasDerivAt (fun s => v s i k)
    (∑ j ∈ Finset.univ.erase i,
      m j * (x t j k - x t i k) / distance (x t i) (x t j)^3) t)

theorem equations (m : Fin 3 → ℝ) (D : Set ℝ) (x v : History) :
    Solves m D x v ↔ newton m D x v := by
  have force (t : ℝ) (i k : Fin 3) : accel m (x t) i k =
      ∑ j ∈ Finset.univ.erase i,
        m j * (x t j k - x t i k) / distance (x t i) (x t j)^3 := by
    rw [← Finset.filter_ne, Finset.sum_filter]
    simp only [accel, ne_eq, ite_not, distance, separation]
  unfold newton
  simp only [← force]
  exact ⟨fun h => ⟨h.positive, h.apart, h.velocity, h.gravity⟩,
    fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

end Review
