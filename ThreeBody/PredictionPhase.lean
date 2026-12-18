module

public import ThreeBody.PredictionExtend
public import ThreeBody.PredictionOrbit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Tactic.Positivity

/-! TB-73. Local inverse phase coordinates on a periodic immersion.
The period fibers exclude other sheets even at the faces of the cube. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc Metric Filter Topology Set

abbrev Five := Fin 5 → ℝ
abbrev CTrack := Fin 5 → ℂ

theorem immersion_readout {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {g : E → F} {x : E}
    (hg : AnalyticAt ℝ g x) (rank : Function.Injective (fderiv ℝ g x)) :
    ∃ q : F → E, AnalyticAt ℝ q (g x) ∧ ∀ᶠ y in 𝓝 x, q (g y) = y := by
  let _ := FiniteDimensional.completeSpace ℝ E
  obtain ⟨l,hl⟩ := (fderiv ℝ g x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr rank)
  let L := l.toContinuousLinearMap
  let e := ContinuousLinearEquiv.refl ℝ E
  have left : L.comp (fderiv ℝ g x) = e.toContinuousLinearMap := by
    exact ContinuousLinearMap.ext (fun v => LinearMap.congr_fun hl v)
  have der : HasStrictFDerivAt (L ∘ g) e.toContinuousLinearMap x :=
    left ▸ L.hasStrictFDerivAt.comp x hg.hasStrictFDerivAt
  let T := der.toOpenPartialHomeomorph _
  obtain ⟨p,hp⟩ := (L.analyticAt (g x)).comp hg
  have first : p 1 = (continuousMultilinearCurryFin1 ℝ E E).symm e := by
    apply (continuousMultilinearCurryFin1 ℝ E E).eq_symm_apply.mpr
    exact hp.hasFDerivAt.unique der.hasFDerivAt
  have inv : AnalyticAt ℝ T.symm (L (g x)) :=
    (T.hasFPowerSeriesAt_symm der.mem_toOpenPartialHomeomorph_source hp first).analyticAt
  exact ⟨T.symm ∘ L,inv.comp (L.analyticAt (g x)),der.eventually_left_inverse⟩

theorem phase_readout {g : Five → Z} {x : Five}
    (hg : AnalyticAt ℝ g x) (rank : Function.Injective (fderiv ℝ g x)) :
    ∃ Q : Chart.CZ → CTrack, AnalyticAt ℂ Q (Chart.embed (g x)) ∧
      ∀ᶠ y in 𝓝 x, Q (Chart.embed (g y)) = Chart.embed y := by
  obtain ⟨_,inv,left⟩ := immersion_readout hg rank
  obtain ⟨Q,hQ,real⟩ := extend_real inv
  refine ⟨Q,hQ,?_⟩
  filter_upwards [hg.continuousAt.eventually real,left] with y eq le
  exact eq.trans (congrArg Chart.embed le)

structure PeriodicImage (g : Five → Z) : Prop where
  analytic : ∀ θ, AnalyticAt ℝ g θ
  rank : ∀ θ, Function.Injective (fderiv ℝ g θ)
  period : ∀ θ (j : Fin 5 → ℤ), g (θ + fun i => (j i : ℝ)) = g θ
  fibers : ∀ θ θ', g θ = g θ' → ∃ j : Fin 5 → ℤ, θ' = θ + fun i => (j i : ℝ)

namespace PeriodicImage
variable {g : Five → Z} (a : PeriodicImage g)
include a

theorem cont : Continuous (fun t => Chart.embed (g t)) := by
  have c := continuous_iff_continuousAt.mpr fun θ => (a.analytic θ).continuousAt
  exact continuous_pi fun j => Complex.continuous_ofReal.comp ((continuous_apply j).comp c)

theorem cube : range g = g '' Icc (0:Five) 1 := by
  refine Subset.antisymm (range_subset_iff.mpr fun θ => ?_) (image_subset_range _ _)
  let u : Five := fun i => Int.fract (θ i)
  refine ⟨u,⟨fun i => Int.fract_nonneg _,fun i => (Int.fract_lt_one _).le⟩,?_⟩
  have eq : u + (fun i => (⌊θ i⌋:ℝ)) = θ := funext fun i => Int.fract_add_floor _
  exact (a.period u (fun i => ⌊θ i⌋)).symm.trans (congrArg g eq)

theorem compact : IsCompact (Chart.embed '' range g) := by
  rw [a.cube,image_image]
  exact isCompact_Icc.image a.cont

/-- A germ holding on one lift holds on every real sheet in a
whole ambient neighborhood of the image point. -/
theorem sheets {θ : Five} {p : Chart.CZ → Prop}
    (good : ∀ᶠ y in 𝓝 θ, p (Chart.embed (g y))) :
    ∀ᶠ u in 𝓝 (Chart.embed (g θ)), u ∈ Chart.embed '' range g → p u := by
  let V := {y | p (Chart.embed (g y))}
  have all (y : Five) (hy : g θ = g y) : y ∈ interior V := by
    obtain ⟨j,rfl⟩ := a.fibers θ y hy
    let v : Five := fun i => (j i : ℝ)
    have shift : Tendsto (fun z => z-v) (𝓝 (θ+v)) (𝓝 θ) := by
      simpa using (continuous_sub_right v).tendsto (θ+v)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [shift.eventually good] with z hz
    have eq : g (z-v) = g z := by
      simpa [v] using (a.period (z-v) j).symm
    exact show p (Chart.embed (g z)) from eq ▸ hz
  have closed := (isCompact_Icc (a := (0:Five)) (b := 1)).inter_right
    (isOpen_interior (s := V)).isClosed_compl
  have outside : Chart.embed (g θ) ∉ (fun y => Chart.embed (g y)) ''
      (Icc (0:Five) 1 ∩ (interior V)ᶜ) := by
    rintro ⟨y,⟨_,bad⟩,eq⟩
    apply bad
    apply all
    funext i
    exact Complex.ofReal_injective (congrFun eq.symm i)
  filter_upwards [(closed.image a.cont).isClosed.isOpen_compl.mem_nhds outside] with u hu
  rw [a.cube]
  rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
  change y ∈ V
  apply interior_subset
  by_contra bad
  exact hu ⟨y,⟨hy,bad⟩,rfl⟩

end PeriodicImage
end ThreeBody.PredictionTarget
