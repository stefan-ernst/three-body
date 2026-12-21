module

public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Topology.Order.Compact
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-! TB-204. Quantitative separation after compactifying normalized output
differences, and a finite packing obstruction for noisy label readers. -/
@[expose] public noncomputable section
namespace ThreeBody.LabelCount

/-- Compactness is required on the normalized family including *limits*.
The jet may identify distinct starts. -/
theorem control {X S E F : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (jet : X → E) (obs : X → F) (trace : S → F)
    (cont : Continuous trace) (sep : ∀ s, trace s ≠ 0)
    (realize : ∀ x y, jet x ≠ jet y →
      ∃ s, ‖obs x - obs y‖ = ‖jet x - jet y‖ * ‖trace s‖) :
    ∃ a : ℝ, 0 < a ∧ ∀ x y, ‖jet x - jet y‖ * a ≤ ‖obs x - obs y‖ := by
  obtain ⟨s,_,hs⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty cont.norm.continuousOn
  refine ⟨_,norm_pos_iff.mpr (sep s),fun x y => ?_⟩
  by_cases h : jet x = jet y
  · simp [h]
  obtain ⟨t,ht⟩ := realize x y h
  rw [ht]
  exact mul_le_mul_of_nonneg_left (hs (Set.mem_univ t)) (norm_nonneg _)

/-- Each label has many separated ideal values. A perturbation may exceed
the noise radius. Only separation *within* each label pays for it. -/
theorem packing {L I C F : Type*} [Fintype L] [Fintype I] [Fintype C]
    [NormedAddCommGroup F] (ideal actual : L → I → F)
    (code : L → I → C) (center : C → F) (r ε : ℝ)
    (many : Fintype.card C < Fintype.card L * Fintype.card I)
    (apart : ∀ l i j, i ≠ j → 2*(r+ε) < ‖ideal l i - ideal l j‖)
    (round : ∀ l i, ‖ideal l i - actual l i‖ ≤ r)
    (cover : ∀ l i, ‖actual l i - center (code l i)‖ ≤ ε) :
    ∃ l m, l ≠ m ∧ ∃ i j, code l i = code m j := by
  rw [← Fintype.card_prod] at many
  obtain ⟨⟨l,i⟩,⟨m,j⟩,ne,eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (Function.uncurry code) many
  change code l i = code m j at eq
  refine ⟨l,m,?_,i,j,eq⟩
  rintro rfl
  have near (k : I) : ‖ideal l k - center (code l k)‖ ≤ r+ε :=
    (norm_sub_le_norm_sub_add_norm_sub _ (actual l k) _).trans
      (add_le_add (round l k) (cover l k))
  have hi := near i
  rw [eq] at hi
  have hj := near j
  rw [norm_sub_rev] at hj
  have h := apart l i j (fun h => ne (by rw [h]))
  linarith [norm_sub_le_norm_sub_add_norm_sub (ideal l i) (center (code l j)) (ideal l j)]

end ThreeBody.LabelCount
