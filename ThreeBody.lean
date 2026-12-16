module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/- Newton's equations, in units where G = 1. All arithmetic here is exact. -/
@[expose] public section
noncomputable section
namespace ThreeBody

abbrev Body := Fin 3
abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Path (d : ℕ) := ℝ → Body → Vec d
variable {d : ℕ} {m : Body → ℝ} {T : Set ℝ}

def separation (p q : Vec d) : ℝ :=
  Real.sqrt (∑ k, (q k - p k)^2)

def accel (mass : Body → ℝ) (p : Body → Vec d) (i : Body) (k : Fin d) : ℝ :=
  ∑ j, if i = j then 0 else
    mass j * (p j k - p i k) / separation (p i) (p j) ^ 3

-- Positions x and velocities v must satisfy the equations throughout T.
structure Solves (mass : Body → ℝ) (times : Set ℝ) (x v : Path d) : Prop where
  positive : ∀ i, 0 < mass i
  apart : ∀ t ∈ times, ∀ i j, i ≠ j → 0 < separation (x t i) (x t j)
  velocity : ∀ t ∈ times, ∀ i k, HasDerivAt (fun s => x s i k) (v t i k) t
  gravity : ∀ t ∈ times, ∀ i k, HasDerivAt (fun s => v s i k) (accel mass (x t) i k) t

/- Experiment 1: embed an entire planar orbit in space, keeping time unchanged. -/
def up (p : Vec 2) : Vec 3 := ![p 0, p 1, 0]

def liftPath (x : Path 2) : Path 3 := fun t i => up (x t i)

@[simp] theorem separation_up (p q : Vec 2) :
    separation (up p) (up q) = separation p q := by
  simp [separation, up, Fin.sum_univ_three, Fin.sum_univ_two]

theorem accel_up (p : Body → Vec 2) (i : Body) :
    accel m (fun j => up (p j)) i = up (accel m p i) := by
  funext k
  fin_cases k <;> simp only [accel, separation_up] <;> simp [up, accel]

theorem lift_solution {x v : Path 2} (h : Solves m T x v) :
    Solves m T (liftPath x) (liftPath v) where
  positive := h.positive
  apart t ht i j hij := by
    simpa [liftPath] using h.apart t ht i j hij
  velocity t ht i k := by
    fin_cases k
    · exact h.velocity t ht i 0
    · exact h.velocity t ht i 1
    · exact hasDerivAt_const t (0 : ℝ)
  gravity t ht i k := by
    unfold liftPath
    rw [accel_up]
    fin_cases k
    · exact h.gravity t ht i 0
    · exact h.gravity t ht i 1
    · exact hasDerivAt_const t (0 : ℝ)

/- Experiment 2: total momentum has zero derivative even for nonplanar orbits. -/
theorem separation_symm (p q : Vec d) : separation p q = separation q p := by
  unfold separation
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

theorem net_force (mass : Body → ℝ) (p : Body → Vec d) (k : Fin d) :
    ∑ i, mass i * accel mass p i k = 0 := by
  simp [accel, Fin.sum_univ_three]
  rw [separation_symm (p 1) (p 0), separation_symm (p 2) (p 0),
      separation_symm (p 2) (p 1)]
  ring

theorem momentum_derivative {x v : Path d} (h : Solves m T x v)
    (t : ℝ) (ht : t ∈ T) (k : Fin d) :
    HasDerivAt (fun s => ∑ i, m i * v s i k) 0 t := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i s => m i * v s i k) (A' := fun i => m i * accel m (x t) i k)
    (fun i _ => (h.gravity t ht i k).const_mul (m i))
  rwa [net_force] at hsum

end ThreeBody
