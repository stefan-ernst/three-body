import Bridge
import PrefixClock
import VirialClock
import PrefixPole
import EscapeLift
import WholeArc
import EulerClock
import KeplerInverse
import EulerShape
import EulerBack
import EulerPrecision
import SurvivorExample
import AxialExample
import CorrectedTideExample
import CorrectedTideReplay

open ThreeBody ThreeBody.Foundation

#print axioms PrefixClock.cut_bound
#print axioms PrefixClock.locate
#print axioms Space.Horizon.VirialClock.cancel_gap
#print axioms Space.Horizon.VirialClock.upper
#print axioms Space.Horizon.VirialClock.eighth
#print axioms Space.Horizon.VirialClock.lower
#print axioms Space.PrefixPole.speed
#print axioms Space.PrefixPole.posterior
#print axioms Space.EscapeLift.transport
#print axioms Space.EscapeLift.gauge_readout

section
open Survivor
#print axioms Clock.axes
#print axioms Clock.read
#print axioms Box.energy
#print axioms Box.frequency
#print axioms Box.clock
#print axioms Launch.certify
#print axioms Launch.forecast
#print axioms Demo.launch
#print axioms Demo.jump
#print axioms Axial.corrected_rates
#print axioms Axial.quartic_defect
#print axioms Axial.corrected_launch
#print axioms Axial.global
#print axioms Axial.reduced
#print axioms Axial.Reduced.energy
#print axioms Axial.Reduced.bounds
#print axioms Axial.raw
#print axioms Axial.Reduced.forecast
#print axioms Axial.Reduced.crossing
#print axioms Axial.Reduced.persistence
#print axioms Axial.predict
#print axioms Axial.Demo.jump
#print axioms Cubic.energy
#print axioms Cubic.clock
#print axioms Cubic.certify
#print axioms Cubic.forecast
#print axioms Cubic.budget_le
#print axioms Cubic.Demo.jump
#print axioms Cubic.Demo.quadratic
#print axioms Cubic.replay_launch
#print axioms Cubic.replay_budget

example : Cubic.Guards (2^32) (6/5) := by norm_num [Cubic.Guards]
example : ¬ Cubic.Guards 1 (6/5) := by norm_num [Cubic.Guards]

-- The signal in the confined example exceeds 26 full interval widths.
example : ∃ f, Space.MaximalFlight Axial.masses Axial.sites (Axial.launch Axial.Demo.b) Set.univ f ∧
    Axial.distance (f 1048576) + 26/2^41 < Axial.distance (f 1045387) := by
  obtain ⟨f,H,_,_,x,y⟩ := Axial.Demo.jump
  exact ⟨f,H,by linarith only [x.1,y.2]⟩

-- The same direct formula also works at the negative edge of the window.
example : ∃ f, Space.MaximalFlight Axial.masses Axial.sites (Axial.launch Axial.Demo.b) Set.univ f ∧
    |Axial.distance (f (-1048576)) - Axial.prediction Axial.Demo.b (-1048576)| ≤ 1/2^42 := by
  obtain ⟨f,H,_,_,h⟩ := Axial.predict (b:=Axial.Demo.b)
    (by norm_num [Axial.Demo.b]) (by norm_num [Axial.Demo.b])
  exact ⟨f,H,(h _ (by norm_num [Axial.Demo.b])).trans (by norm_num [Axial.Demo.b])⟩

-- The enclosures distinguish genuine large excursions of one pair.
example : ∃ D f, Space.MaximalFlight Space.Tidal.Example.equal Demo.Q Demo.V D f ∧
    ‖Space.Burrau.pair (f 15340227734)‖ + 43/100 < ‖Space.Burrau.pair (f 15339865081)‖ := by
  obtain ⟨D,f,H,_,a,b⟩ := Demo.jump
  exact ⟨D,f,H,by linarith [(abs_le.mp a).1,(abs_le.mp b).2]⟩

-- At launch the axial quadratic term cancels the initial radial offset.
example (b : ℝ) : 1 + Axial.Y 1 0 b + 18*b^2/49 = 1 := by
  rw [(Axial.corrected_launch b).1]
  ring
end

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

section
open EulerClock EulerClock.Inverse KeplerForms Filter Topology
#print axioms residue
#print axioms no_log
#print axioms Rate.primitive
#print axioms Rate.exponential
#print axioms Rate.descend
#print axioms Rate.transcendental
#print axioms square_rate
#print axioms recover
#print axioms law
#print axioms Model.no_square
#print axioms Model.no_positions
#print axioms constants
#print axioms obstruction

-- The circular control is in the class at every date.
example (t : ℝ) : LiouvillianAt t (fun u =>
    (EulerTail.Precision.gap EulerTail.Precision.orbit u : ℂ)) := by
  simp only [EulerTail.Precision.constant,Complex.ofReal_one]
  exact constants t 1

-- Even agreement on a short open interval is impossible.
example (a b : ℝ) (hb : a < b) (f : ℝ → ℂ) (hf : LiouvillianAt a f) :
    ¬ Set.EqOn f (fun u => (first.radius u : ℂ)) (Set.Ioo a b) := by
  intro eq
  obtain ⟨E,_,_,_,_,M,F,tower,r,hr,h⟩ := hf
  apply M.no_distance tower hr
  rw [h,Germ.coe_eq]
  change ∀ᶠ u in 𝓝[>] a, f u = (first.radius u : ℂ)
  apply eventually_of_mem (Ioo_mem_nhdsGT hb)
  intro u hu
  exact eq hu
end

section
open EulerTail.Back
#print axioms advance
#print axioms track
#print axioms certify
#print axioms rounded
#print axioms mesh
#print axioms read_error
#print axioms launch_error

-- Shorten the future interval using the requested date, or omit it entirely.
example : ‖EulerTail.Back.read 64 4 10-state 10‖ ≤ 1/2^64 :=
  read_error (by norm_num) (by norm_num)

example : EulerTail.Back.read 256 0 (2^100) = seed (2^100) ∧
    ‖seed (2^100)-state (2^100)‖ ≤ 1/2^256 := by
  have e (t : ℝ) : EulerTail.Back.read 256 0 t = seed t := by
    simp only [EulerTail.Back.read,count,zero_mul,Function.iterate_zero_apply,
      Nat.cast_zero,add_zero]
  rw [e]
  exact ⟨rfl,by rw [← e]; exact read_error (by norm_num) (by norm_num)⟩
end

section
open EulerTail
#print axioms Future.Problem.contract
#print axioms Future.Problem.fixed
#print axioms Future.Problem.solve
#print axioms eigen
#print axioms EulerTail.residual
#print axioms clearance
#print axioms solves
#print axioms bounded
#print axioms launch
#print axioms forecast
#print axioms late
#print axioms unequal
#print axioms limit
#print axioms nonperiodic

-- An arbitrarily distant physical date. Both inertial readouts use
-- the elementary trial, whereas the nonperiodicity concerns the exact path.
example : ‖X (2^100)-trial (2^100)‖ ≤ 1/2^256 ∧
    ‖V (2^100)-EulerTail.speed (2^100)‖ ≤ 1/2^256 :=
  late 256 (t:=2^100) (by norm_num)

example (P : ℝ) (h : 0 < P) :
    ∃ t ≥ (2:ℝ)^100, ratio (t+P) ≠ ratio t := by
  by_contra! repeats
  exact nonperiodic (by positivity) h repeats
end

section
open EulerTail.Precision
#print axioms reference
#print axioms circular_ok
#print axioms EulerTail.Precision.constant
#print axioms reverse_ok
#print axioms common
#print axioms separated
#print axioms required

-- Identical rational answers to all queries up to this cap cannot suffice.
example (a : ℝ) : ¬ Sound (2^100) (Set.Iic (3*2^100)) a := by
  intro h
  obtain ⟨_,hk,lt⟩ := required h
  exact (not_lt_of_ge hk) lt
end
