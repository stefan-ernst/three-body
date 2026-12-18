module

public import ThreeBody.Dynamics
import Mathlib.Tactic.NormNum

/-! A counterexample at zero triangle area, with no collisions.
The two initial states have identical positions. Equal and opposite transverse
velocities are assigned to different pairs. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Collinear

def mass : Body → ℝ := fun _ => 1
def line : Triple := ![![-1,0,0], ![0,0,0], ![1,0,0]]
def left : Triple := ![![0,0,0], ![0,0,-2], ![0,0,2]]
def right : Triple := ![![0,0,-2], ![0,0,2], ![0,0,0]]

theorem same_readings : observe mass line left = observe mass line right := by
  have hr : rates (line 1-line 0) (line 2-line 0) (left 1-left 0) (left 2-left 0) =
      rates (line 1-line 0) (line 2-line 0) (right 1-right 0) (right 2-right 0) := by
    norm_num [rates, dot, Fin.sum_univ_three, line, left, right]
  have hp : weighted mass left = weighted mass right := by
    funext k
    norm_num [weighted, mass, left, right, Fin.sum_univ_three]
    ring
  have hl : angular mass line left = angular mass line right := by
    funext k
    norm_num [angular, weighted, cross, mass, line, left, right, Fin.sum_univ_three]
    ring
  simp only [observe, hr, hp, hl]

theorem same_energy : energy mass line left = energy mass line right := by
  norm_num [energy, mass, dot, Fin.sum_univ_three, left, right]

theorem different_bends :
    bend mass line left 0 1 = 11/4 ∧ bend mass line right 0 1 = 59/4 := by
  have h : Real.sqrt 4 = 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [bend, accel, dot, separation, Fin.sum_univ_three, mass, line, left, right, h]

-- Even adding energy cannot turn these readings into a universal prediction rule.
theorem no_universal_bend :
    ¬ ∃ f : Observation → ℝ → ℝ, ∀ v : Triple,
      f (observe mass line v) (energy mass line v) = bend mass line v 0 1 := by
  rintro ⟨f, hf⟩
  have h := hf left
  rw [same_readings, same_energy, hf right, different_bends.1, different_bends.2] at h
  norm_num at h

end ThreeBody.Collinear
