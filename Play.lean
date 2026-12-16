module

import ThreeBody.Collinear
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
