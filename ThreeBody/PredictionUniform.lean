module

public import ThreeBody.PredictionSection
import Mathlib.Tactic.Linarith

/-! TB-73. Uniform two-sided coordinates on the real phase cover,
from pointwise linear rank and annihilation. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc Metric Filter Topology Set
open Chart (CZ)

def phaseIn (𝕜 : Type) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] :
    (Fin 5 → 𝕜) →L[𝕜] (Fin 8 → 𝕜) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => Fin.append x (0 : Fin 3 → 𝕜)
    map_add' := by
      intro x y
      funext i
      refine Fin.addCases (m := 5) (n := 3) (fun j => ?_) (fun j => ?_) i <;> simp
    map_smul' := by
      intro c x
      funext i
      refine Fin.addCases (m := 5) (n := 3) (fun j => ?_) (fun j => ?_) i <;> simp }

theorem phase_embed (y : Five) :
    Chart.embed (phaseIn ℝ y) = phaseIn ℂ (Chart.embed y) := by
  change Chart.embed (Fin.append y (0:Fin 3 → ℝ)) = Fin.append (Chart.embed y) (0:Fin 3 → ℂ)
  funext i
  refine Fin.addCases (m := 5) (n := 3) (fun j => ?_) (fun j => ?_) i <;> simp

variable {μ : ℚ} {K : Five → Relative}

theorem sheet_shift (μ : ℚ) (K : Five → Relative) (t v : Five) :
    (fun y => sheet μ K t (phaseIn ℝ v + y)) = sheet μ K (t+v) := by
  funext y
  have phase : phasePart (phaseIn ℝ v + y) = v + phasePart y := by
    funext j
    change Fin.append v (0:Fin 3 → ℝ) (j.castAdd 3) + _ = _
    rw [Fin.append_left]; rfl
  have origin : originPart (phaseIn ℝ v + y) = originPart y := by
    funext j
    change Fin.append v (0:Fin 3 → ℝ) (j.natAdd 5) + _ = _
    rw [Fin.append_right,Pi.zero_apply,zero_add]; rfl
  simp only [sheet,phase,origin,add_assoc]

theorem RowCriterion.uniform (rows : RowCriterion μ K)
    (period : ∀ t (j : Fin 5 → ℤ), K (t + fun i => (j i:ℝ)) = K t) :
    ∃ read r, 0 < r ∧ ∀ t, Covered (masses μ) read r (sheet μ K t) := by
  obtain ⟨read,h⟩ := rows
  have cube : ∃ r, 0 < r ∧ ∀ t ∈ Icc (0:Five) 1, Covered (masses μ) read r (sheet μ K t) := by
    apply isCompact_Icc.induction_on (p := fun U => ∃ r, 0 < r ∧
      ∀ t ∈ U, Covered (masses μ) read r (sheet μ K t))
    · exact ⟨1,zero_lt_one,by simp⟩
    · rintro _ _ sub ⟨r,hr,all⟩
      exact ⟨r,hr,fun t ht => all t (sub ht)⟩
    · rintro _ _ ⟨r,hr,a⟩ ⟨s,hs,b⟩
      refine ⟨min r s,lt_min hr hs,fun t ht => ?_⟩
      exact ht.elim (fun ht => (a t ht).shrink (min_le_left ..))
        (fun ht => (b t ht).shrink (min_le_right ..))
    · intro t _
      obtain ⟨B,s,b⟩ := h t
      obtain ⟨D,P,l⟩ := s.localChart b (fun _ => rfl)
      obtain ⟨r,hr,near⟩ := l.recenter s.sheet.continuousAt
      have shift : Tendsto (fun u => phaseIn ℝ (u-t)) (𝓝 t) (𝓝 0) := by
        simpa using (show Continuous (fun u => phaseIn ℝ (u-t)) by fun_prop).tendsto t
      have ok : ∀ᶠ u in 𝓝 t, Covered (masses μ) read r (sheet μ K u) := by
        filter_upwards [shift.eventually near] with u hu
        rwa [sheet_shift,add_sub_cancel] at hu
      exact ⟨_,mem_nhdsWithin_of_mem_nhds ok, r,hr,fun _ ht => ht⟩
  obtain ⟨r,hr,all⟩ := cube
  refine ⟨read,r,hr,fun t => ?_⟩
  let u := fun i => Int.fract (t i)
  have same : sheet μ K u = sheet μ K t := by
    funext y
    have eq := period (u+phasePart y) (fun i => ⌊t i⌋)
    rw [add_right_comm,show u + (fun i => (⌊t i⌋:ℝ)) = t from
      funext fun i => Int.fract_add_floor _] at eq
    rw [sheet,sheet,eq]
  rw [← same]
  exact all u ⟨fun _ => Int.fract_nonneg _,fun _ => (Int.fract_lt_one _).le⟩

theorem RowCriterion.static (rows : RowCriterion μ K)
    (period : ∀ t (j : Fin 5 → ℤ), K (t + fun i => (j i:ℝ)) = K t) :
    StaticGeometry μ K := by
  obtain ⟨read,r,hr,all⟩ := rows.uniform period
  unfold Covered at all
  choose D P h using all
  have chart (t z) (hz : ‖z‖ ≤ 2*r) := (h t).chart z hz
  have inv (t x) (hx : ‖x-base μ K t‖ ≤ 2*r) :
      AnalyticAt ℂ (P t) x ∧ ‖P t x‖ ≤ 1 ∧ D t (P t x) = x := by
    apply (h t).inverse x
    rwa [sheet_zero]
  refine ⟨phaseIn ℂ,D,P,r,⟨hr,?_,?_,?_,?_,?_,?_,?_⟩,fun t => (h t).ground,?_,
    Chart.embed ∘ read,fun t => (h t).row⟩
  · intro t
    have tend : Tendsto (phaseIn ℝ) (𝓝 0) (𝓝 0) := by
      simpa using (phaseIn ℝ).continuous.tendsto 0
    filter_upwards [tend.eventually (h t).ground] with y hy
    have eq := congrFun (sheet_shift μ K t y) 0
    rw [add_zero,sheet_zero] at eq
    rwa [phase_embed,eq] at hy
  · exact fun t z hz => (chart t z (mem_closedBall_zero_iff.mp hz)).1
  · intro t z hz
    simpa only [sheet_zero,base] using (chart t z hz).2.1
  · exact fun t x hx => (inv t x (mem_closedBall_iff_norm.mp hx)).1
  · exact fun t x hx => (inv t x hx).2.1
  · exact fun t z hz => (chart t z (by linarith)).2.2
  · exact fun t x hx => (inv t x (by linarith)).2.2
  · intro t
    simpa only [sheet_zero] using (h t).cal

end ThreeBody.PredictionTarget
