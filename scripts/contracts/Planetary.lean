import Newton
import SpatialKAM.Assembly
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section
namespace Review
open SpatialKAM SpatialKAM.RPS KAM.Planetary Set

-- All eccentricity and inclination variables vanish; both longitudes are free.
def flat (θ : Fast) : Input := (assemble ![3,20] θ (0 : Slow) 0, 0)

theorem regular_flat (θ : Fast) :
    Apart (raw (flat θ)) ∧ AnalyticAt ℝ raw (flat θ) ∧
    Function.Injective (fderiv ℝ raw (flat θ)) ∧
    ∀ μ : ℝ, fderiv ℝ raw (flat θ)
      (KAM.hamiltonianVectorField (reduced μ) (flat θ).1,0) = canonicalField μ (raw (flat θ)) := by
  have w : Window ![2,18] ![4,22] 1 := by
    refine ⟨?_,by norm_num,by norm_num,by norm_num⟩
    intro i; fin_cases i <;> norm_num
  have hz : (flat θ).1 ∈ tube (box ![2,18] ![4,22]) 1 := by
    constructor
    · intro i _
      simp only [flat,assemble,fast,Fin.append_left]
      fin_cases i <;> norm_num [Set.mem_Ioo]
    · intro j
      norm_num [flat,assemble,slow]
  obtain ⟨h,hp⟩ := w.safe (subset_closure hz) (v := 0) (by norm_num [RPS.sq])
  exact ⟨hp,h.chart.1,h.chart.2,h.push hp⟩

-- Keep the normalization explicit. The rational number is a mass, not a point on a torus.
theorem tori (N : Normalization) (cap : ℝ) (hc : 0 < cap) :
    ∃ μ : ℚ, 0 < μ ∧ (μ:ℝ) < cap ∧ ∃ S : Set Relative,
      MeasurableSet S ∧ 0 < MeasureTheory.volume S ∧
      ∀ x ∈ S, ∃ (w : Fin 5 → ℝ) (K : (Fin 5 → ℝ) → Relative),
        x ∈ range K ∧ Function.Injective (fderiv ℝ K 0) ∧
        ∀ θ, newton ![1, (μ:ℝ), (μ:ℝ)] univ
          (fun t => centered μ (K (θ + t • w) 0)) (fun t => centered μ (K (θ + t • w) 1)) := by
  obtain ⟨μ,hμ,lt,S,meas,pos,h⟩ := N.five_tori hc
  refine ⟨μ,hμ,lt,S,meas,pos,fun x hx => ?_⟩
  obtain ⟨w,K,phys,mem,_⟩ := h x hx
  exact ⟨w,K,mem,phys.rank 0,fun θ => (equations ..).mp (phys.motion θ)⟩

end Review
