import Newton
import ThreeBody.OrderExchange
import Mathlib.Tactic.Linarith

noncomputable section
namespace Review.OrderExchange
open Set

/-- A group is a chosen pair or all three bodies. Each coordinate
has two fixed extreme labels. No curvature premise or spin restriction. -/
theorem lifetime {m : Fin 3 → ℝ} {x v : History} {u d A : ℝ}
    (group : Set (Fin 3)) (lo hi : Fin 3 → Fin 3)
    (h : newton m (Icc 0 d) x v) (hd : 0 ≤ d) (hu : 0 < u) (mass : ∀ i, u ≤ m i)
    (labels : ∀ k, lo k ∈ group ∧ hi k ∈ group ∧ lo k ≠ hi k)
    (order : ∀ t ∈ Icc 0 d, ∀ i ∈ group, ∀ k,
      x t (lo k) k ≤ x t i k ∧ x t i k ≤ x t (hi k) k)
    (outside : ∀ t ∈ Icc 0 d, ∀ i ∈ group, ∀ w ∉ group,
      72*m w*A^2 ≤ u*distance (x t i) (x t w)^2)
    (start : (∑ k, (x 0 (hi k) k - x 0 (lo k) k)) ≤ A)
    (slope : (∑ k, (v 0 (hi k) k - v 0 (lo k) k)) ≤ 0) :
    (∀ t ∈ Icc 0 d, (∑ k, (x t (hi k) k - x t (lo k) k)) ≤ A) ∧
      u*d^2 < 8*A^3 := by
  apply ThreeBody.OrderExchange.ranked (lo := lo) (hi := hi) ((equations ..).mpr h)
    hd hu mass start slope (fun k => (labels k).2.2)
  · intro t ht k l
    obtain ⟨a,b⟩ := order t ht _ (labels k).1 l
    obtain ⟨c,e⟩ := order t ht _ (labels k).2.1 l
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro t ht k w
    exact ⟨fun hw => outside t ht _ (labels k).1 w
      (fun mem => hw.not_ge (order t ht w mem k).1),
      fun hw => outside t ht _ (labels k).2.1 w
      (fun mem => hw.not_ge (order t ht w mem k).2)⟩

end Review.OrderExchange
