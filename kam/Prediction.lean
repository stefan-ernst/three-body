module

public import SpatialKAM
public import ThreeBody.PredictionPhysical

/-! Optional TB-71 → TB-73 bridge. See research/R16-integration.md
for the pinned SpatialKAM build. -/
@[expose] public section
namespace ThreeBody.PredictionTarget
open SpatialKAM

/-- The two outstanding inputs are upstream of the choice of a
particular positive-measure set. No rational point on a torus is used. -/
theorem of_planetary_chart (d : Secular) (A : Chart d) {cap : ℝ} (hc : 0 < cap)
    (construct : ∀ μ : ℚ, 0 < μ → (μ : ℝ) < cap → ∃ plans : ℕ → Budget,
      ∀ w K, Physical μ w K → ∀ θ, ∃ j, Constructs μ (plans j) (K θ)) :
    R16c := by
  obtain ⟨μ,hm,small,S,_,pos,tori⟩ := spatial_five_tori d A hc
  obtain ⟨plans,works⟩ := construct μ hm small
  refine of_spatial_family hm pos ?_ plans ?_
  · intro x hx i j ij
    obtain ⟨w,K,physical,⟨θ,rfl⟩,_⟩ := tori x hx
    have gap := (physical.motion θ).apart 0 (Set.mem_univ _) i j ij
    simpa only [zero_smul,add_zero,SpatialKAM.centered,absolute] using gap
  · intro x hx
    obtain ⟨w,K,physical,⟨θ,rfl⟩,_⟩ := tori x hx
    exact works w K physical θ

#check of_planetary_chart
#print axioms of_planetary_chart

/-- Version 2: the physical premise concerns real and complex flows
and true jet estimates. No local certificate or search premise. -/
theorem of_planetary_tubes (d : Secular) (A : SpatialKAM.Chart d)
    (program : Algorithm) {cap : ℝ} (hc : 0 < cap)
    (restart : ∀ μ : ℚ, 0 < μ → (μ : ℝ) < cap →
      ∀ w K, Physical μ w K → ∀ θ, Restart μ (K θ)) : R16c := by
  obtain ⟨μ,hm,small,S,_,pos,tori⟩ := spatial_five_tori d A hc
  refine of_tubes program hm pos ?_ ?_
  · intro x hx i j ij
    obtain ⟨w,K,physical,⟨θ,rfl⟩,_⟩ := tori x hx
    have gap := (physical.motion θ).apart 0 (Set.mem_univ _) i j ij
    simpa only [zero_smul,add_zero,SpatialKAM.centered,absolute] using gap
  · intro x hx
    obtain ⟨w,K,physical,⟨θ,rfl⟩,_⟩ := tori x hx
    exact restart μ hm small w K physical θ

#check of_planetary_tubes
#print axioms of_planetary_tubes

theorem of_planetary_flows (d : Secular) (A : SpatialKAM.Chart d)
    (program : Algorithm) {cap : ℝ} (hc : 0 < cap)
    (jets : ∀ μ : ℚ, 0 < μ → (μ : ℝ) < cap → JetLaw μ)
    (flows : ∀ μ : ℚ, 0 < μ → (μ : ℝ) < cap →
      ∀ w K, Physical μ w K → ∀ θ, RealTubes μ (K θ)) : R16c :=
  of_planetary_tubes d A program hc fun μ hm small w K physical θ =>
    (flows μ hm small w K physical θ).restart (jets μ hm small)

#check of_planetary_flows
#print axioms of_planetary_flows

end ThreeBody.PredictionTarget
