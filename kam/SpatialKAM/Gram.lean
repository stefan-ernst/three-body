module

public import SpatialKAM.Modes
public import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.Birkhoff.BetaAvg
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Gram coefficients in the diagonal frame. The horizontal six are
computed from the planar theorem; only the seven coefficients of the
inclination correction need to be supplied. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS.Gram
open KAM.Planetary Set Modes
open scoped Topology

abbrev Planar := Fin 6 → ℝ
abbrev Tilt := Fin 7 → ℝ

def horizontal (c : Planar) (z : Phase 3) :=
  let A := dot z 0 0
  let B := dot z 1 1
  let D := dot z 0 1
  c 0 * A^2 + c 1 * B^2 + c 2 * A * B + c 3 * D^2 + c 4 * A * D + c 5 * B * D

def inclination (d : Tilt) (z : Phase 3) :=
  let C := dot z 2 2
  let E := dot z 0 2
  let F := dot z 1 2
  d 0 * dot z 0 0 * C + d 1 * dot z 1 1 * C + d 2 * dot z 0 1 * C +
    d 3 * E^2 + d 4 * F^2 + d 5 * E * F + d 6 * C^2

def amplitudes (c : Planar) (d : Tilt) : Amplitude :=
  ![c 4, c 5, c 3 / 2, d 2 + d 5 / 2, d 3 / 2, d 4 / 2, d 5 / 2]

def matrix (c : Planar) (d : Tilt) : Torsion :=
  let xy := 4 * c 2 + 2 * c 3
  let xz := 4 * d 0 + 2 * d 3
  let yz := 4 * d 1 + 2 * d 4
  !![8*c 0, xy, xz; xy, 8*c 1, yz; xz, yz, 8*d 6]

theorem symmetric (c : Planar) (d : Tilt) : (matrix c d).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem split (c : Planar) (d : Tilt) (z : Phase 3) :
    horizontal c z + inclination d z =
      actionForm (matrix c d) z + oscillating (amplitudes c d) z := by
  simp [horizontal, inclination, actionForm, matrix, oscillatorAction, oscillating,
    Fin.sum_univ_succ, amplitudes, modes, re, dot, skew]
  ring

def extract (P : ℝ → ℝ → ℝ → ℝ) : Planar :=
  ![P 1 0 0, P 0 1 0, P 1 1 0 - P 1 0 0 - P 0 1 0, P 0 0 1,
    P 1 0 1 - P 1 0 0 - P 0 0 1, P 0 1 1 - P 0 1 0 - P 0 0 1]

def planar (I : Fast) : Planar :=
  let a := unitPlanets.axes I
  let U := p11cFrame unitPlanets a
  extract (p11cBetaGram (p11cCoeffs unitPlanets a) (U 0 0) (U 1 0))

private theorem reconstruct (c : Planar) (g s A B D : ℝ) :
    let f := p11cBetaGram c g s
    let h := extract f
    f A B D = h 0 * A^2 + h 1 * B^2 + h 2 * A * B + h 3 * D^2 +
      h 4 * A * D + h 5 * B * D := by
  simp [extract, p11cBetaGram]
  ring

theorem horizontal_eq (I : Fast) (z : Phase 3) :
    p11cQuartic (p11cCoeffs unitPlanets (unitPlanets.axes I)) (Ray.horizontal (rotated I z)) =
      horizontal (planar I) z := by
  let U := p11cFrame unitPlanets (unitPlanets.axes I)
  have he : Ray.horizontal (rotated I z) = p11cRotateSlow U (Ray.horizontal z) := by
    ext i <;> fin_cases i <;> rfl
  rw [he, show U = !![U 0 0, -U 1 0; U 1 0, U 0 0] from p11cB_frame_eq _ _,
    p11c_quartic_rotateSlow_gram, reconstruct]
  have h0 : (Ray.horizontal z).1 0 ^ 2 + (Ray.horizontal z).2 0 ^ 2 = dot z 0 0 := by
    change z.2 0 ^ 2 + z.1 0 ^ 2 = _
    unfold dot; ring
  have h1 : (Ray.horizontal z).1 1 ^ 2 + (Ray.horizontal z).2 1 ^ 2 = dot z 1 1 := by
    change z.2 1 ^ 2 + z.1 1 ^ 2 = _
    unfold dot; ring
  have hd : (Ray.horizontal z).1 0 * (Ray.horizontal z).1 1 +
      (Ray.horizontal z).2 0 * (Ray.horizontal z).2 1 = dot z 0 1 := add_comm _ _
  rw [h0,h1,hd]
  rfl

variable {l u I : Fast} {R : ℝ}

theorem analytic_planar (W : Window l u R) (hi : I ∈ Icc l u) (i : Fin 6) :
    AnalyticAt ℝ (fun J => planar J i) I := by
  have ha : unitPlanets.axes I ∈ p11cAxes := W.frame_domain hi
  have hx := p11c_axes_map_analyticAt _ unit_valid I
  have hf (j : Fin 2) : AnalyticAt ℝ
      (fun J => p11cFrame unitPlanets (unitPlanets.axes J) j 0) I :=
    (p11c_frame_analyticAt _ unit_valid ha j 0).comp hx
  have hc (j : Fin 6) : AnalyticAt ℝ
      (fun J => p11cCoeffs unitPlanets (unitPlanets.axes J) j) I :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) j).analyticAt _).comp
      ((qe_coeffs_analyticAt _ unit_valid ha).comp hx)
  have hp (A B D : ℝ) : AnalyticAt ℝ (fun J =>
      let a := unitPlanets.axes J
      let U := p11cFrame unitPlanets a
      p11cBetaGram (p11cCoeffs unitPlanets a) (U 0 0) (U 1 0) A B D) I := by
    dsimp only [p11cBetaGram]
    fun_prop
  fin_cases i
  · exact hp 1 0 0
  · exact hp 0 1 0
  · exact ((hp 1 1 0).sub (hp 1 0 0)).sub (hp 0 1 0)
  · exact hp 0 0 1
  · exact ((hp 1 0 1).sub (hp 1 0 0)).sub (hp 0 0 1)
  · exact ((hp 0 1 1).sub (hp 0 1 0)).sub (hp 0 0 1)

theorem analytic_amplitudes {d : Fast → Tilt} (W : Window l u R) (hi : I ∈ Icc l u)
    (hd : ∀ i, AnalyticAt ℝ (fun J => d J i) I) (i : Fin 7) :
    AnalyticAt ℝ (fun J => amplitudes (planar J) (d J) i) I := by
  have hc := analytic_planar W hi
  fin_cases i <;> simp [amplitudes] <;> fun_prop

theorem continuous_det {d : Fast → Tilt} (W : Window l u R) (hi : I ∈ Icc l u)
    (hd : ∀ i, AnalyticAt ℝ (fun J => d J i) I) :
    ContinuousAt (fun J => (matrix (planar J) (d J)).det) I := by
  have hc (i : Fin 6) := (analytic_planar W hi i).continuousAt
  have ht (i : Fin 7) := (hd i).continuousAt
  have hm : ContinuousAt (fun J => matrix (planar J) (d J)) I := by
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [matrix] <;> fun_prop
  exact continuous_id.matrix_det.continuousAt.comp hm

end SpatialKAM.RPS.Gram
