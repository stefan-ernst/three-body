module

import ThreeBody.Collinear
import ThreeBody.Koopman
import ThreeBody.Prediction
import Mathlib.Tactic.NormNum

open ThreeBody

-- Run with `lake env lean Play.lean`, or step through the proof in the Lean editor.
#check lift_solution
#check momentum_derivative
#print axioms lift_solution
#print axioms momentum_derivative

-- Reconstruct a snapshot, check the exceptional case, and evolve the scalar table.
#check reconstruct_observe
#check Solves.conserved
#check Collinear.different_bends
#check Solves.table_deriv
#check distances_unique
#print axioms reconstruct_observe
#print axioms Solves.conserved
#print axioms Collinear.no_universal_bend
#print axioms Solves.halfSquare_second
#print axioms distances_unique

-- The first two bodies have different squared relative speeds, even though
-- the distances, rates, energy and momenta agree. This entry survives alignment.
open Collinear in
example : table line left 2 2 = 4 ∧ table line right 2 2 = 16 := by
  norm_num [table, relative, dot, line, left, right, Fin.sum_univ_three]

-- The two neighbors of the origin are each 5 units away.
-- Which way does body 0 accelerate along z? Indices x,y,z are 0,1,2.
noncomputable def positions : Body → Vec 3 :=
  ![![0, 0, 0], ![3, 0, 4], ![0, 4, -3]]

-- Try replacing -3 with 3. Predict the new numerator, then check it!
example : accel (fun _ => 1) positions 0 2 = 1 / 125 := by
  have h : Real.sqrt 25 = 5 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    norm_num
  norm_num [accel, positions, separation, Fin.sum_univ_three, h]

-- Clock experiments: ordering, obstruction, and the equilateral oscillator.
#check generator_clock_iff
#check Solves.no_commuting_clock
#check Solves.inverse_radius
#print axioms generator_clock_iff
#print axioms isoModes_diagonalize
#print axioms Solves.clock_system
#print axioms Solves.no_commuting_clock
#print axioms Solves.equilateral_scaled
#print axioms Solves.inverse_radius

-- Specialize the theorem to the initial data in `lake exe orbit breathing`.
-- The numerical program estimates τ; here the clock derivative is exact.
example {T : Set ℝ} {x w : Path 3} {τ : ℝ → ℝ} {t : ℝ}
    (h : Solves (fun _ => 1) T x w) (ho : IsOpen T) (hc : IsPreconnected T)
    (he : ∀ r ∈ T, Equilateral (lengths x r)) (h0 : 0 ∈ T) (ht : t ∈ T)
    (hr : radius x 0 = 1) (hv : rate x w 0 = 0) (ha : arealSq x w 0 = 4)
    (hτ : ∀ r ∈ T, HasDerivAt τ ((radius x r ^ 2)⁻¹) r) (hstart : τ 0 = 0) :
    (radius x t)⁻¹ = (3 + Real.cos (2 * τ t)) / 4 := by
  have eq := h.inverse_radius ho hc he h0 ht (by norm_num : (2 : ℝ) ≠ 0)
    (by rw [ha]; norm_num) hτ
  rw [eq, hr, hv, hstart, sub_zero, inv_one, totalMass]
  ring

-- Does lifting the state to finitely many nonlinear observables allow a single
-- linear evolution rule with a linear readout for position?
#check Koopman.no_finite_position
#check Koopman.no_fixed_matrix
#print axioms Circular.solves
#print axioms Koopman.no_finite_position
#print axioms Koopman.no_fixed_matrix

-- For example, even an exact one-second update for equal unit masses fails
-- if the feature space must contain x₁ − x₀ along the first spatial axis.
example (V : Koopman.Space) [FiniteDimensional ℝ V] (hx : Koopman.edgeX ∈ V) :
    ¬ Koopman.ShiftClosed (fun _ => 1) V 1 := by
  intro h
  exact Koopman.no_finite_position (fun _ => one_pos) (Or.inr hx)
    (Or.inr ⟨1, one_pos, h⟩) inferInstance
