module

public import ThreeBody.Geometry
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Physical reconstruction for the two equal planetary masses μ.
Both relative velocities include the motion of body zero. -/

@[expose] public noncomputable section
namespace SpatialKAM
open ThreeBody

abbrev Pair := Fin 2 → Vec 3
abbrev Relative := Fin 2 → Pair

def masses (μ : ℝ) : Body → ℝ := ![1, μ, μ]

def centered (μ : ℝ) (x : Pair) : Body → Vec 3 :=
  let a := fun k => -μ * (x 0 k + x 1 k) / (1 + 2 * μ)
  ![a, x 0 + a, x 1 + a]

def ordinary (μ : ℝ) (x : Relative) :=
  ∀ i j : Body, i ≠ j → 0 < separation (centered μ (x 0) i) (centered μ (x 0) j)

def axial (μ : ℝ) (x : Relative) : ℝ :=
  angular (masses μ) (centered μ (x 0)) (centered μ (x 1)) 2

def field (μ : ℝ) (x : Relative) : Relative :=
  let a := accel (masses μ) (centered μ (x 0))
  ![x 1, ![a 1 - a 0, a 2 - a 0]]

theorem center_zero {μ : ℝ} (hμ : 0 < μ) (x : Pair) (k : Fin 3) :
    ∑ i, masses μ i * centered μ x i k = 0 := by
  simp [Fin.sum_univ_three, masses, centered]
  field_simp
  ring

private theorem center_accel {μ : ℝ} (hμ : 0 < μ) (x : Relative) :
    centered μ (field μ x 1) = accel (masses μ) (centered μ (x 0)) := by
  let a := accel (masses μ) (centered μ (x 0))
  funext i k
  have h : a 0 k + μ * a 1 k + μ * a 2 k = 0 := by
    simpa [a, Fin.sum_univ_three, masses] using net_force (masses μ) (centered μ (x 0)) k
  have hs : -μ * ((a 1 k - a 0 k) + (a 2 k - a 0 k)) / (1 + 2 * μ) = a 0 k := by
    apply (div_eq_iff (by positivity : 1 + 2 * μ ≠ 0)).2
    linarith
  change centered μ ![a 1 - a 0, a 2 - a 0] i k = a i k
  rw [neg_mul] at hs
  fin_cases i <;> simp [centered, hs]

private theorem center_deriv {x : ℝ → Pair} {v : Pair} {t : ℝ}
    (h : HasDerivAt x v t) (μ : ℝ) (i : Body) (k : Fin 3) :
    HasDerivAt (fun s => centered μ (x s) i k) (centered μ v i k) t := by
  have h0 := hasDerivAt_pi.mp (hasDerivAt_pi.mp h 0) k
  have h1 := hasDerivAt_pi.mp (hasDerivAt_pi.mp h 1) k
  have hs := ((h0.add h1).const_mul (-μ)).div_const (1 + 2 * μ)
  fin_cases i
  · exact hs
  · exact h0.add hs
  · exact h1.add hs

theorem reconstruct {μ : ℝ} (hμ : 0 < μ) {x : ℝ → Relative}
    (ho : ∀ t, ordinary μ (x t))
    (hd : ∀ t, HasDerivAt x (field μ (x t)) t) :
    Solves (masses μ) Set.univ (fun t => centered μ (x t 0)) (fun t => centered μ (x t 1)) where
  positive i := by fin_cases i <;> simp [masses, hμ]
  apart t _ := ho t
  velocity t _ := center_deriv (hasDerivAt_pi.mp (hd t) 0) μ
  gravity t _ i k := by
    rw [← center_accel hμ (x t)]
    exact center_deriv (hasDerivAt_pi.mp (hd t) 1) μ i k

end SpatialKAM
