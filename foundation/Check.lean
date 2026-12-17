import Bridge
import WholeArc
import EulerClock

open ThreeBody ThreeBody.Foundation

-- Use the upstream center-of-mass theorem on our componentwise accelerations.
example (M : Masses) (p : Body → Vec 3) :
    M.center (pack (accel (weights M) p)) = 0 := by
  rw [pack_accel, Masses.center_accel]

-- Conversely, an ordinary upstream trajectory gives a local solution.
example (M : Masses) (T : Set ℝ) (q v : ℝ → Bodies (Point 3))
    (h : ∀ t ∈ T, Sundman.ordinary (q t) ∧ HasDerivAt q (v t) t ∧
      HasDerivAt v (M.accel (q t)) t) :
    Solves (weights M) T (fun t => unpack (q t)) (fun t => unpack (v t)) := by
  apply (solves_iff M T _ _).mpr
  simpa only [pack_unpack] using h

#print axioms ThreeBody.Foundation.solves_iff
#print axioms ThreeBody.Masses.center_accel

open ThreeBody.Foundation.WholeArc
#check sound
#print axioms Envelope.order_exists
#print axioms Envelope.compare
#print axioms Tube.budget
#print axioms Tube.enclose
#print axioms Tube.solves
#print axioms Trial.tube
#print axioms clearance_ceiling
#print axioms Trial.diameter
#print axioms sound

section
open EulerClock ReturnClock
#print axioms Scale.solves
#print axioms Scale.launch
#print axioms Scale.bounds
#print axioms Scale.speed
#print axioms Scale.aligned
#print axioms Scale.criterion
#print axioms radii
#print axioms rationalGap
#print axioms noCommon

-- Even an exact real-valued readout fails on a unit mesh.
example {α : Type} [Finite α] {c : ℕ → α} (hc : BinaryStates c)
    (read : α → ℚ → ℝ) :
    ∃ n : ℕ, ∃ u ∈ Set.Icc (0:ℚ) 1,
      1/4 < |read (c n) u - first.radius (n+u)| := by
  simpa only [Rat.cast_one,mul_one,show (1:ℝ)/2/2 = 1/4 by norm_num]
    using (rationalGap 1 one_pos).noReadout hc read
end
