import ThreeBody.LabelCount
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Linarith

noncomputable section
namespace Review.LabelCount

-- The separation constant has to work for every feasible pair and noise level.
theorem fit {X S E : Type} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    [NormedAddCommGroup E] (jet : X → E) (obs : X → Fin 23 → ℝ)
    (trace : S → Fin 23 → ℝ) (cont : Continuous trace)
    (sep : ∀ s, ∃ k, trace s k ≠ 0)
    (normalized : ∀ x y, jet x ≠ jet y →
      ∃ s, ‖obs x - obs y‖ = ‖jet x - jet y‖ * ‖trace s‖) :
    ∃ a : ℝ, 0 < a ∧ ∀ x y z (ε : ℝ), ‖obs x - z‖ ≤ ε →
      ‖obs y - z‖ ≤ 3*ε → ‖jet x - jet y‖ * a ≤ 4*ε := by
  have nz (s : S) : trace s ≠ 0 := by
    obtain ⟨k,hk⟩ := sep s
    exact fun h => hk (congrFun h k)
  obtain ⟨a,ha,bound⟩ := ThreeBody.LabelCount.control jet obs trace cont nz normalized
  refine ⟨a,ha,fun x y z ε hx hy => ?_⟩
  rw [norm_sub_rev] at hy
  linarith [bound x y,norm_sub_le_norm_sub_add_norm_sub (obs x) z (obs y)]

-- A possibly ill-conditioned schedule is decoded from the stronger
-- divided-difference data by a forward map with bounded norm.
theorem impossible {L I C : Type} [Fintype L] [Fintype I] [Fintype C]
    (ideal actual : L → I → Fin 11 → ℝ) (code : L → I → C)
    (center : C → Fin 11 → ℝ) (r ε budget : ℝ)
    (many : Fintype.card C < Fintype.card L * Fintype.card I)
    (apart : ∀ l i j, i ≠ j → 2*(r+ε) < ‖ideal l i - ideal l j‖)
    (round : ∀ l i, ‖ideal l i - actual l i‖ ≤ r)
    (cover : ∀ l i, ‖actual l i - center (code l i)‖ ≤ ε)
    (raw : (Fin 11 → ℝ) → Fin 11 → ℝ)
    (forward : ∀ x y, ‖x-y‖ ≤ ε → ‖raw x - raw y‖ ≤ budget) :
    ¬ ∃ read : (Fin 11 → ℝ) → L, ∀ l i z, ‖raw (actual l i) - z‖ ≤ budget → read z = l := by
  obtain ⟨l,m,ne,i,j,eq⟩ :=
    ThreeBody.LabelCount.packing ideal actual code center r ε many apart round cover
  rintro ⟨read,ok⟩
  have h := ok l i _ (forward _ _ (cover l i))
  rw [eq] at h
  exact ne (h.symm.trans (ok m j _ (forward _ _ (cover m j))))

end Review.LabelCount
