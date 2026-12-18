module

public import ThreeBody.PredictionAxes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! TB-73. Isotropy and stationary transverse angular momentum imply
the whole static coordinate condition in the independent lift. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc Filter Topology

def Isotropic (m : Body → ℚ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → Z) : Prop :=
  ∀ y u v, massForm m (fderiv ℝ G y u) (fderiv ℝ G y v) = 0

theorem bias_tangent_germ {G : Slide → Z} (g : AnalyticAt ℝ G 0)
    (fixed : ∀ᶠ y in 𝓝 0, liftState (G y) = G y) (ne : ∀ e, G 0 (.inr e) ≠ 0) (u : Slide) :
    fderiv ℝ bias (G 0) (fderiv ℝ G 0 u) = 0 := by
  have eq : bias ∘ G =ᶠ[𝓝 0] fun _ => (0:Vec 3) := by
    filter_upwards [fixed] with y hy
    rw [Function.comp_apply,← hy]
    exact funext (graph_bias _ _)
  have d := (bias_analytic ne).differentiableAt.hasFDerivAt.comp 0
    g.differentiableAt.hasFDerivAt
  exact DFunLike.congr_fun (d.unique
    ((hasFDerivAt_const (𝕜 := ℝ) (0:Vec 3) (0:Slide)).congr_of_eventuallyEq eq)) u

theorem bias_tangent {G : Slide → Z} (g : AnalyticAt ℝ G 0)
    (fixed : ∀ y, liftState (G y) = G y) (ne : ∀ e, G 0 (.inr e) ≠ 0) (u : Slide) :
    fderiv ℝ bias (G 0) (fderiv ℝ G 0 u) = 0 :=
  bias_tangent_germ g (Eventually.of_forall fixed) ne u

theorem section_of_germ {m : Body → ℚ} {G : Slide → Z} (hm : ∀ i, 0 < m i)
    (g : AnalyticAt ℝ G 0) (rank : Function.Injective (fderiv ℝ G 0))
    (fixed : ∀ᶠ y in 𝓝 0, liftState (G y) = G y) (ne : ∀ e, G 0 (.inr e) ≠ 0)
    (iso : ∀ᶠ y in 𝓝 0, ∀ u v, massForm m (fderiv ℝ G y u) (fderiv ℝ G y v) = 0)
    (spin : moment m (G 0) 2 ≠ 0)
    (const : moment m ∘ G =ᶠ[𝓝 0] fun _ => moment m (G 0)) : SectionRows G (axes m G) := by
  have perp : ∀ᶠ y in 𝓝 0, ∀ u,
      massForm m (rotation axis₁ (G y)) (fderiv ℝ G y u) = 0 ∧
      massForm m (rotation axis₂ (G y)) (fderiv ℝ G y u) = 0 := by
    filter_upwards [g.eventually_analyticAt,const.eventuallyEq_nhds] with y gy eq
    intro u
    have der := (moment_smooth m _).hasFDerivAt.comp y gy.differentiableAt.hasFDerivAt
    have d : fderiv ℝ (moment m) (G y) (fderiv ℝ G y u) = 0 :=
      DFunLike.congr_fun (der.unique
        ((hasFDerivAt_const (𝕜 := ℝ) _ y).congr_of_eventuallyEq eq)) u
    rw [(transverse ..).1,(transverse ..).2,d]
    exact ⟨rfl,rfl⟩
  refine ⟨g,rank,ne,axes_analytic m g,?_,?_⟩
  · filter_upwards [iso,perp] with y hy h
    exact fun u => (axes_zero ..).mpr ⟨fun v => hy v u,h u⟩
  intro v hv ker
  have tangent := bias_tangent_germ g fixed ne
  have phys (u) (vert : Vertical (fderiv ℝ G 0 u)) : u = 0 :=
    rank ((bias_vertical ne vert (tangent u)).trans (map_zero _).symm)
  obtain ⟨t,p,q⟩ := (axes_zero ..).mp hv
  obtain ⟨u,vert⟩ := mass_kernel hm phys iso.self_of_nhds
    (show massForm m (rotation axis₁ (G 0)) (rotation axis₂ (G 0)) ≠ 0 by
      rw [rotation_bracket]; exact spin) (fun u => (perp.self_of_nhds u).1)
    (fun u => (perp.self_of_nhds u).2) v t p q
  exact ⟨u,(sub_eq_zero.mp (bias_vertical ne vert (by
    rw [map_sub,ker,tangent,sub_zero]))).symm⟩

theorem section_of_isotropic {m : Body → ℚ} {G : Slide → Z} (hm : ∀ i, 0 < m i)
    (g : ∀ y, AnalyticAt ℝ G y) (rank : Function.Injective (fderiv ℝ G 0))
    (fixed : ∀ y, liftState (G y) = G y) (ne : ∀ e, G 0 (.inr e) ≠ 0)
    (iso : Isotropic m G) (spin : 0 < moment m (G 0) 2)
    (const : ∀ y, moment m (G y) = moment m (G 0)) : SectionRows G (axes m G) :=
  section_of_germ hm (g 0) rank (Eventually.of_forall fixed) ne (Eventually.of_forall iso)
    spin.ne' (Eventually.of_forall const)

end ThreeBody.PredictionTarget
