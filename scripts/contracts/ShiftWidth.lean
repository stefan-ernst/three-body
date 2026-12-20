import Certificate
import Machine
import ThreeBody.PairReadout
import ThreeBody.ShiftWidth

namespace Review.Shifts
open ThreeBody BlockCheck BlockLearn Binary StateTransition

-- A concrete binary program, including the length of the rational output.
theorem decoder (a b : Fin 3) :
    ∃ (code : Code) (P : Polynomial ℕ), ∀ (p : ℕ) (y : Answer),
      let tape := Wire.unary.put p ++ (Wire.rat.indexed physicalIndex).put y
      ∃ d : ℚ, (Wire.rat.put d).length ≤ P.eval tape.length ∧
        Nonempty (EvalsToInTime (Turing.TM2.step (linked code))
          (Code.cfg (some code.start) (blank tape))
          (some (Code.cfg none (blank (Wire.rat.put d)))) (P.eval tape.length)) ∧
        ∀ x v : State, accurate x v y (p+3) →
          |(d:ℝ) - distance (x a) (x b)| ≤ 1/2^p := by
  obtain ⟨code,P,run⟩ := PairReadout.fast a b
  refine ⟨code,P,fun p y => ?_⟩
  obtain ⟨size,steps⟩ := run (p,y)
  exact ⟨_,size,concrete steps,fun x v h => PairReadout.accurate ((readout ..).mpr h) a b⟩

-- One labelled Euclidean distance. The physical estimate is explicit;
-- neither a matrix bound nor a sign condition is a premise.
theorem obstruction {N r : ℕ} (x : History) (a b : Fin 3)
    (T h A δ ε : ℝ) (U V : ℝ → Fin r → ℝ)
    (hd : 0 ≤ δ) (he : 0 ≤ ε) (gap : ((N:ℝ)+1)*(4*(δ+ε)) < 2*A)
    (near : ∀ i j : Fin N, ∀ k ∈ ({-1,0,1} : Finset ℝ),
      let z := (i.val:ℝ) - j.val + k
      |distance (x (T+z*h) a) (x (T+z*h) b) - A * abs z| ≤ δ)
    (fit : ∀ i j : Fin N, ∀ k ∈ ({-1,0,1} : Finset ℝ),
      let s := i.val*h
      let d := T-j.val*h+k*h
      |(∑ l, U s l * V d l) - distance (x (s+d) a) (x (s+d) b)| ≤ ε) :
    N ≤ r := by
  refine ShiftWidth.passage (fun t => distance (x t a) (x t b))
    (fun i : Fin N => i.val*h) (fun j => T-j.val*h) h A δ ε
    (fun i => U (i.val*h)) V hd he gap ?_ fit
  intro i j k hk
  rw [show (i.val:ℝ)*h + (T-j.val*h+k*h) = T + (i.val-j.val+k)*h by ring]
  exact near i j k hk

end Review.Shifts
