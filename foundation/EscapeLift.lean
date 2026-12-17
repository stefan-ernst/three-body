module

public import ThreeBody.SpaceForces

/-! R6. Transport the launch chart, rather than choosing new Hopf roots
at the endpoint. The field here still includes the raw edge product. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.EscapeLift
open scoped RealInnerProductSpace

variable {M : Masses} {p : Phase} {e : ℝ}

private lemma horizontal {u w : U} {a b r s : ℝ} {x y : E}
    (hu : 0 < ‖u‖^2) (hw : ⟪J u,w⟫ = 0) :
    X ((a+b)*r*s) ((-b*s) • r • x + (-a*r) • s • y) u w =
      (r*s/2) • Lt u (b • (P u w - x) - a • (y - P u w)) := by
  unfold X
  conv_lhs => rw [canonical hu hw]
  have sub (v z : E) : Lt u (v-z) = Lt u v - Lt u z := (Ltmap u).map_sub v z
  simp only [sub,Lt_add_right,Lt_smul_right]
  module

/-- Divide by `vol p` to obtain the three physical-time derivatives. -/
theorem transport (H : Valid M e p) (hv : 0 < vol p) :
    let v := vel M p
    X₁ M p = (r₂ p*r₃ p/2) • Lt p.1.1 (v.2.1-v.1) ∧
    X₂ M p = (r₃ p*r₁ p/2) • Lt p.1.2.1 (v.2.2-v.2.1) ∧
    X₃ M p = (r₁ p*r₂ p/2) • Lt p.1.2.2 (v.1-v.2.2) := by
  obtain ⟨h₁,h₂,h₃⟩ := (vol_pos p).mp hv
  simp only [X₁,X₂,X₃,D₁,D₂,D₃,b₁_eq,b₂_eq,b₃_eq,α₁,α₂,α₃,vel,fromP,P₁,P₂,P₃]
  exact ⟨horizontal h₁ (congrArg Prod.fst H.horizontal),
    horizontal h₂ (congrArg (fun x : Bodies ℝ => x.2.1) H.horizontal),
    horizontal h₃ (congrArg (fun x : Bodies ℝ => x.2.2) H.horizontal)⟩

/-- One weighted average fixes the common momentum shift. -/
theorem gauge_readout (H : Valid M e p) :
    R p • P₁ p = r₂ p • M.m₂ • (vel M p).2.1 - r₃ p • M.m₁ • (vel M p).1 := by
  have h := H.balanced
  rw [gauge,b₁_eq,b₂_eq,b₃_eq] at h
  rw [momentum₂,momentum₁,R]
  conv_rhs => rw [← add_zero (_ - _),← h]
  module

end ThreeBody.Space.EscapeLift
