module

public import SpatialKAM.Average
import LeanPool.FixedSunPlanetaryKAM.Planetary.PGAssembly.ComplexGlue
import LeanPool.FixedSunPlanetaryKAM.Planetary.PGAssembly.JetsAverage

/-! Joint real analyticity under the compact longitude integral.
Translate one complex increment along the entire real cell. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS
open KAM.Planetary Set Metric MeasureTheory
open scoped Topology

theorem analytic_mean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x : E} {f : E × Fast → ℝ}
    (hf : ∀ φ ∈ SecularForm.cell 2, AnalyticAt ℝ f (x, φ)) :
    AnalyticAt ℝ (fun y => SecularForm.avg fun φ => f (y, φ)) x := by
  let N := Module.finrank ℝ (E × Fast)
  let e : (E × Fast) ≃L[ℝ] (Fin N → ℝ) := (Module.finBasis ℝ (E × Fast)).equivFunL
  let a := fun φ : Fast => e (x, φ)
  let Q := SecularForm.cell 2
  let X := a '' Q
  have hQ : IsCompact Q := SecularForm.isCompact_cell
  have ha : Continuous a := e.continuous.comp (continuous_const.prodMk continuous_id)
  have hX : AnalyticOnNhd ℝ (f ∘ e.symm) X := by
    rintro _ ⟨φ,hφ,rfl⟩
    exact (hf φ hφ).comp_of_eq (e.symm.toContinuousLinearMap.analyticAt _) (e.symm_apply_apply _)
  obtain ⟨r,_,F,hr,_,hd,he,_⟩ := compact_real_complexification (hQ.image ha) hX
  let Z := Fin N → ℂ
  let b := fun φ => KAM.realInclusion N (a φ)
  let U := ball (0 : Z) r
  let T := fun y : Fast × Z => b y.1 + y.2
  have ht : Continuous T :=
    (((KAM.realInclusion N).continuous.comp ha).comp continuous_fst).add continuous_snd
  have hm : MapsTo T (Q ×ˢ U) (KAM.actionNbhd X r) := by
    intro y hy
    refine ⟨a y.1, ⟨y.1, hy.1, rfl⟩, ?_⟩
    change ‖b y.1 + y.2 - b y.1‖ < r
    rw [add_sub_cancel_left]
    simpa [U, mem_ball] using hy.2
  have hop := isOpen_actionNbhd X r
  let G := fun (φ : Fast) (z : Z) => F (b φ + z)
  have hg : ∀ φ ∈ Q, DifferentiableOn ℂ (G φ) U := fun φ hφ =>
    hd.comp (differentiable_id.const_add _).differentiableOn
      (fun z hz => hm (x := (φ,z)) ⟨hφ,hz⟩)
  have hg' : ContinuousOn (fun y : Fast × Z => fderiv ℂ (G y.1) y.2) (Q ×ˢ U) := by
    refine ((KAM.differentiableOn_fderiv_of_isOpen hop hd).continuousOn.comp
      ht.continuousOn hm).congr ?_
    intro y hy
    exact ((hd.differentiableAt (hop.mem_nhds (hm hy))).hasFDerivAt.comp y.2
      ((hasFDerivAt_id (𝕜 := ℂ) y.2).const_add (b y.1))).fderiv
  have hi := holomorphic_parametric_integral_gen hQ (U := U) isOpen_ball (G := G)
    (hd.continuousOn.comp ht.continuousOn hm) hg hg'
  let v := fun y : E => KAM.realInclusion N (e (y - x, 0))
  have hv : AnalyticAt ℝ v x := (KAM.realInclusion N).analyticAt _ |>.comp
    (e.toContinuousLinearMap.analyticAt _ |>.comp
      ((analyticAt_id.sub analyticAt_const).prod analyticAt_const))
  have hvx : v x ∈ U := by
    unfold v
    rw [sub_self, show ((0 : E), (0 : Fast)) = 0 from rfl, map_zero, map_zero]
    exact mem_ball_self hr
  have h := (KAM.analyticOnNhd_of_differentiableOn isOpen_ball hi _ hvx).restrictScalars
    (𝕜 := ℝ)
  refine analyticAt_const.mul (((Complex.reCLM.analyticAt _).comp (h.comp hv)).congr ?_)
  filter_upwards [hv.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hvx)] with y hy
  change (∫ φ in Q, G φ (v y)).re = ∫ φ in Q, f (y, φ)
  have eq : (∫ φ in Q, G φ (v y)) = ∫ φ in Q, (f (y, φ) : ℂ) := by
    apply setIntegral_congr_fun hQ.measurableSet
    intro φ hφ
    have hs : b φ + v y = KAM.realInclusion N (e (y, φ)) := by
      simp [b, v, a, ← map_add, Prod.mk_add_mk]
    have hc : b φ + v y ∈ KAM.actionNbhd X r := hm (x := (φ,v y)) ⟨hφ,hy⟩
    rw [hs] at hc
    simp only [G, hs, he _ hc, Function.comp_apply, e.symm_apply_apply]
  rw [eq, integral_complex_ofReal, Complex.ofReal_re]

end SpatialKAM.RPS
