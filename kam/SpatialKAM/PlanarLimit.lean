module

public import SpatialKAM.Gram
import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Match the upper block to the planar asymptotic theorem, on the
unit-Kepler path of actions `(t,1)` and axes `(t²,1)`. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS.Gram
open KAM.Planetary Set Filter Real
open scoped Topology

private theorem block_formula (c : Planar) (d : Tilt) (g s : ℝ) :
    let B := matrix (extract (p11cBetaGram c g s)) d
    let P := betaDef c !![g^2,g*s;g*s,s^2]
    B 0 0 = P 0 0 ∧ B 0 1 = P 0 1 ∧ B 1 1 = P 1 1 := by
  simp [matrix, extract, betaDef, p11cBetaGram]
  constructor
  · ring
  constructor <;> ring

theorem projector {a : Fast} (ha : a ∈ p11cAxes) (i j : Fin 2) :
    p11cProjector unitPlanets a i j =
      p11cFrame unitPlanets a i 0 * p11cFrame unitPlanets a j 0 := by
  let U := p11cFrame unitPlanets a
  have hf := (global_planar_frame _ unit_valid).2 a ha
  have hu : U * U.transpose = 1 := mul_eq_one_comm.mp hf.1
  have hq : p11cQ unitPlanets a =
      U * Matrix.diagonal (p11cSigma unitPlanets a) * U.transpose := by
    rw [← hf.2.2]
    calc
      _ = (U * U.transpose) * p11cQ unitPlanets a * (U * U.transpose) := by rw [hu]; simp
      _ = _ := by simp only [Matrix.mul_assoc]; rfl
  have hm : StrictMono (p11cSigma unitPlanets a) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · exact p11c_sigma_lt _ unit_valid ha
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  exact (p11c_projector_eq_frame _ unit_valid ha ⟨hf.1,hf.2.1⟩ hm hq).2 i j

theorem block {I : Fast} (ha : unitPlanets.axes I ∈ p11cAxes) (d : Tilt) :
    let B := matrix (planar I) d
    let P := p11cBeta unitPlanets (unitPlanets.axes I)
    B 0 0 = P 0 0 ∧ B 0 1 = P 0 1 ∧ B 1 1 = P 1 1 := by
  let a := unitPlanets.axes I
  let U := p11cFrame unitPlanets a
  have he : p11cProjector unitPlanets a =
      !![U 0 0 ^ 2, U 0 0 * U 1 0; U 0 0 * U 1 0, U 1 0 ^ 2] := by
    ext i j
    rw [projector ha]
    fin_cases i <;> fin_cases j <;> simp [U, a, pow_two, mul_comm]
  dsimp only [p11cBeta]
  rw [he]
  exact block_formula _ d _ _

def path (t : ℝ) : Fast := ![t,1]

theorem path_axes (t : ℝ) : unitPlanets.axes (path t) = ![t^2,1] := by
  funext i
  fin_cases i <;> simp [path, unitPlanets, PlanarData.axes, PlanarData.kappa]

theorem small : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ 4*t < 1 ∧ unitPlanets.axes (path t) ∈ p11cAxes := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1/4 by norm_num)] with t ht
  rw [path_axes]
  exact ⟨ht.1, by linarith [ht.2], sq_pos_of_pos ht.1, show t^2 < 1 by nlinarith [ht.1,ht.2]⟩

private theorem relative {f g : ℝ → ℝ} (h : p11cRelativeError f g)
    {c : ℝ} (hc : c ≠ 0) {n : ℕ}
    (he : ∀ t : ℝ, 0 < t → g (t^2) = c * t^n) :
    Tendsto (fun t => f (t^2) / t^n) (𝓝[>] 0) (𝓝 c) := by
  have ht : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
      (tendsto_id (α := ℝ) (x := 𝓝 0))).pow 2
  have ht' : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht using sq_pos_of_pos ht
  unfold p11cRelativeError at h
  have hf := ((h.trans_tendsto ht).comp ht').add_const (1 : ℝ)
  have hl := hf.mul_const c
  rw [zero_add, one_mul] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply, sub_add_cancel, he t ht]
  field_simp

theorem planar_limits (d : ℝ → Tilt) :
    let B := fun t => matrix (planar (path t)) (d t)
    Tendsto (fun t => B t 0 0 / t^2) (𝓝[>] 0) (𝓝 (3/4)) ∧
    Tendsto (fun t => B t 0 1 / t^3) (𝓝[>] 0) (𝓝 (-9/4)) ∧
    Tendsto (fun t => B t 1 1 / t^4) (𝓝[>] 0) (𝓝 (-3)) := by
  obtain ⟨h₀,h₁,h₂,_⟩ := asymptotics _ unit_valid
  have h := small.mono fun t ht => block ht.2.2 (d t)
  simp only [path_axes] at h
  refine ⟨(relative h₀ (by norm_num : (3/4 : ℝ) ≠ 0) (n := 2) ?_).congr' ?_,
    (relative h₁ (by norm_num : (-9/4 : ℝ) ≠ 0) (n := 3) ?_).congr' ?_,
    (relative h₂ (by norm_num : (-3 : ℝ) ≠ 0) (n := 4) ?_).congr' ?_⟩
  · intro t _; norm_num [unitPlanets]
  · filter_upwards [h] with t ht using congrArg (· / t^2) ht.1.symm
  · intro t ht
    rw [rpow_div_two_eq_sqrt _ (sq_nonneg t), sqrt_sq ht.le]
    norm_num [unitPlanets]
  · filter_upwards [h] with t ht using congrArg (· / t^3) ht.2.1.symm
  · intro t _; norm_num [unitPlanets]; ring
  · filter_upwards [h] with t ht using congrArg (· / t^4) ht.2.2.symm

end SpatialKAM.RPS.Gram
