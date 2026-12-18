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

theorem bias_tangent {G : Slide → Z} (g : AnalyticAt ℝ G 0)
    (fixed : ∀ y, liftState (G y) = G y) (ne : ∀ e, G 0 (.inr e) ≠ 0) (u : Slide) :
    fderiv ℝ bias (G 0) (fderiv ℝ G 0 u) = 0 := by
  have eq : bias ∘ G = fun _ => (0:Vec 3) := by
    funext y
    rw [Function.comp_apply,← fixed y]
    exact funext (graph_bias _ _)
  have d := (bias_analytic ne).differentiableAt.hasFDerivAt.comp 0
    g.differentiableAt.hasFDerivAt
  rw [eq] at d
  exact DFunLike.congr_fun (d.unique (hasFDerivAt_const (𝕜 := ℝ) (0:Vec 3) (0:Slide))) u

theorem section_of_isotropic {m : Body → ℚ} {G : Slide → Z} (hm : ∀ i, 0 < m i)
    (g : ∀ y, AnalyticAt ℝ G y) (rank : Function.Injective (fderiv ℝ G 0))
    (fixed : ∀ y, liftState (G y) = G y) (ne : ∀ e, G 0 (.inr e) ≠ 0)
    (iso : Isotropic m G) (spin : 0 < moment m (G 0) 2)
    (const : ∀ y, moment m (G y) = moment m (G 0)) : SectionRows G (axes m G) := by
  have d (y u) : fderiv ℝ (moment m) (G y) (fderiv ℝ G y u) = 0 := by
    have der := (moment_smooth m _).hasFDerivAt.comp y (g y).differentiableAt.hasFDerivAt
    have eq : moment m ∘ G = fun _ => moment m (G 0) := funext const
    rw [eq] at der
    exact DFunLike.congr_fun (der.unique (hasFDerivAt_const (𝕜 := ℝ) _ y)) u
  have a (y u) : massForm m (rotation axis₁ (G y)) (fderiv ℝ G y u) = 0 := by
    rw [(transverse ..).1,d]; rfl
  have b (y u) : massForm m (rotation axis₂ (G y)) (fderiv ℝ G y u) = 0 := by
    rw [(transverse ..).2,d]; rfl
  refine ⟨g 0,rank,ne,axes_analytic m (g 0),Eventually.of_forall fun y u =>
    (axes_zero ..).mpr ⟨fun v => iso y v u,a y u,b y u⟩,?_⟩
  intro v hv ker
  have phys (u) (vert : Vertical (fderiv ℝ G 0 u)) : u = 0 :=
    rank ((bias_vertical ne vert (bias_tangent (g 0) fixed ne u)).trans (map_zero _).symm)
  obtain ⟨t,p,q⟩ := (axes_zero ..).mp hv
  obtain ⟨u,vert⟩ := mass_kernel hm phys (iso 0)
    (show massForm m (rotation axis₁ (G 0)) (rotation axis₂ (G 0)) ≠ 0 by
      rw [rotation_bracket]; exact spin.ne') (a 0) (b 0) v t p q
  exact ⟨u,(sub_eq_zero.mp (bias_vertical ne vert (by
    rw [map_sub,ker,bias_tangent (g 0) fixed ne,sub_zero]))).symm⟩

end ThreeBody.PredictionTarget
