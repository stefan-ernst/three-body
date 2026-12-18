module

public import SpatialKAM.Sun
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The canonical pair is (heliocentric positions, barycentric planetary
velocities). At masses (1,μ,μ) the latter are momenta divided by μ.
Unlike positions, velocities in the output must be sheared. -/

@[expose] public noncomputable section
namespace SpatialKAM
open ThreeBody

abbrev Canonical := Fin 2 → Pair

def sunFrame (x : Pair) : Triple := ![0, x 0, x 1]

def shear (μ : ℝ) (p : Pair) : Pair :=
  fun i k => p i k + μ * (p 0 k + p 1 k)

def recoil (μ : ℝ) : Canonical →L[ℝ] Relative :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := fun z : Canonical => ![z 0, shear μ (z 1)]
      map_add' := by
        intro a b
        funext i j k
        fin_cases i <;> simp [shear]
        ring
      map_smul' := by
        intro c a
        funext i j k
        fin_cases i <;> simp [shear]
        ring }

/-- Vector field of CP (2.1) after dividing momenta and Hamiltonian by
the same μ. The Sun is the origin for evaluating forces only. -/
def canonicalField (μ : ℝ) (z : Canonical) : Canonical :=
  let a := accel (masses μ) (sunFrame (z 0))
  ![shear μ (z 1), ![a 1, a 2]]

def scaledAxial (z : Canonical) : ℝ :=
  cross (z 0 0) (z 1 0) 2 + cross (z 0 1) (z 1 1) 2

private theorem shear_center {μ : ℝ} (hμ : 0 < μ) (p : Pair) (k : Fin 3) :
    centered μ (shear μ p) 0 k = -μ * (p 0 k + p 1 k) := by
  simp [centered, shear]
  field_simp
  ring

private theorem planet_velocity {μ : ℝ} (hμ : 0 < μ) (p : Pair) (i : Fin 2) (k : Fin 3) :
    centered μ (shear μ p) i.succ k = p i k := by
  have hh : centered μ (shear μ p) i.succ k =
      shear μ p i k + centered μ (shear μ p) 0 k := by fin_cases i <;> rfl
  rw [hh, shear_center hμ, shear]
  ring

theorem recoil_injective {μ : ℝ} (hμ : 0 < μ) : Function.Injective (recoil μ) := by
  intro x y h
  funext i j k
  fin_cases i
  · have he := congrArg (fun z : Relative => z 0 j k) h
    exact he
  · exact (planet_velocity hμ (x 1) j k).symm.trans
      ((congrArg (fun z : Relative => centered μ (z 1) j.succ k) h).trans
        (planet_velocity hμ (y 1) j k))

theorem recoil_axial {μ : ℝ} (hμ : 0 < μ) (z : Canonical) :
    axial μ (recoil μ z) = μ * scaledAxial z := by
  change angular (masses μ) (centered μ (z 0)) (centered μ (shear μ (z 1))) 2 = _
  have h1 (k) : centered μ (shear μ (z 1)) 1 k = z 1 0 k := planet_velocity hμ _ 0 k
  have h2 (k) : centered μ (shear μ (z 1)) 2 k = z 1 1 k := planet_velocity hμ _ 1 k
  simp [angular, weighted, cross, scaledAxial, Fin.sum_univ_three, masses, h1, h2, shear_center hμ]
  simp [centered]
  ring

private theorem shift_eq (μ : ℝ) (x : Pair) (i j : Body) (k : Fin 3) :
    centered μ x j k - centered μ x i k = sunFrame x j k - sunFrame x i k := by
  fin_cases i <;> fin_cases j <;> simp [centered, sunFrame]

theorem recoil_separation (μ : ℝ) (z : Canonical) (i j : Body) :
    separation (centered μ (recoil μ z 0) i) (centered μ (recoil μ z 0) j) =
      separation (sunFrame (z 0) i) (sunFrame (z 0) j) := by
  change separation (centered μ (z 0) i) (centered μ (z 0) j) = _
  simp only [separation, shift_eq]

theorem recoil_field (μ : ℝ) (z : Canonical) :
    recoil μ (canonicalField μ z) = field μ (recoil μ z) := by
  let a := accel (masses μ) (sunFrame (z 0))
  have he : accel (masses μ) (centered μ (recoil μ z 0)) = a := by
    funext i k
    simp only [a, accel, recoil_separation]
    change (∑ j, if i = j then 0 else masses μ j *
      (centered μ (z 0) j k - centered μ (z 0) i k) / _) = _
    simp only [shift_eq]
  unfold field
  rw [he]
  funext i j k
  have h : a 0 k + μ * a 1 k + μ * a 2 k = 0 := by
    simpa [a, masses, Fin.sum_univ_three] using net_force (masses μ) (sunFrame (z 0)) k
  change (![shear μ (z 1), shear μ ![a 1, a 2]] : Relative) i j k =
    (![shear μ (z 1), ![a 1 - a 0, a 2 - a 0]] : Relative) i j k
  fin_cases i <;> fin_cases j <;> simp [shear] <;> linarith

end SpatialKAM
