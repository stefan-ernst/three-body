module

public import ThreeBody.BlockCheck
public import ThreeBody.PlanetaryBlocks
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! TB-73. A closed promise problem. The parameter `B` occurs in the
cost and the promise, never on a tape. The machines exchange an explicit
TB-69 certificate, not the expansion of its address space. -/
@[expose] public section
namespace ThreeBody.PredictionTarget
open BlockArc BlockCheck BlockColumns Computability Filter Set

abbrev Launch := Fin 12 → ℚ
abbrev Space := Fin 12 → ℝ
abbrev Anchor := Fin 12 → ℤ

/-- Position then velocity, planet 1 then 2, three Cartesian components. -/
def index : (Fin 2 × Fin 2) × Body ≃ Fin 12 :=
  (finProdFinEquiv.prodCongr (Equiv.refl Body)).trans finProdFinEquiv

def centered (μ : ℚ) (y : Launch) (b : Fin 2) : Points :=
  let u := fun i k => y (index ((b,i),k))
  let a := fun k => -μ * (u 0 k + u 1 k) / (1 + 2 * μ)
  ![a, u 0 + a, u 1 + a]

def masses (μ : ℚ) : Body → ℚ := ![1, μ, μ]

def query (μ : ℚ) (y : Launch) (T : ℚ) (p : ℕ) : Query :=
  ⟨masses μ, centered μ y 0, centered μ y 1, T, p⟩

theorem center_zero {μ : ℚ} (h : 0 < μ) (y : Launch) (b : Fin 2) (k : Body) :
    ∑ i, masses μ i * centered μ y b i k = 0 := by
  simp [Fin.sum_univ_three, masses, centered]
  field_simp
  ring

theorem relative (μ : ℚ) (y : Launch) (b i : Fin 2) (k : Body) :
    centered μ y b i.succ k - centered μ y b 0 k = y (index ((b,i),k)) := by
  fin_cases i <;> simp [centered]

namespace Tape
abbrev Word := List Γ'

/-- Little-endian binary terminated by a comma. Rationals use the
canonical numerator sign, magnitude and positive denominator. -/
def nat (n : ℕ) : Word := (encodeNat n).map Γ'.bit ++ [.comma]
def rat (x : ℚ) : Word := .bit (decide (x.num < 0)) :: nat x.num.natAbs ++ nat x.den
def tab {n : ℕ} (f : Fin n → Word) : Word := (List.ofFn f).flatten

def input (μ : ℚ) (y : Launch) (T : ℚ) (p : ℕ) : Word :=
  tab (rat ∘ masses μ) ++ tab (rat ∘ y) ++ rat T ++ nat p

def phys (f : Physical → Word) : Word :=
  (tab fun i => tab fun k => f (.inl (i,k))) ++
  (tab fun i => tab fun k => f (.inr (i,k)))

def coords (f : Coord → Word) : Word := phys (f ∘ Sum.inl) ++ tab (f ∘ Sum.inr)

def column {n : ℕ} (c : Column n) : Word :=
  nat c.width ++ tab (rat ∘ c.row) ++
  (tab fun l => tab fun a => tab fun b => tab fun i => tab (rat ∘ c.step l a b i)) ++
  tab (rat ∘ c.col)

def lines {n : ℕ} (l : Line n) : Word :=
  nat l.length ++ l.flatMap fun t => nat t.1 ++ column t.2

def pairs {n : ℕ} (l : Pair n) : Word :=
  nat l.length ++ l.flatMap fun t => nat t.1 ++ nat t.2.1 ++ column t.2.2

def certificate (c : Candidate) : Word :=
  nat c.n ++ nat c.d ++ coords (lines ∘ c.cores.Y) ++
  (coords fun i => coords (lines ∘ c.cores.A i)) ++
  (coords fun i => coords (pairs ∘ c.cores.K i)) ++
  rat c.r ++ rat c.δ ++ rat c.M ++ rat c.ε ++ rat c.B ++ phys (rat ∘ c.answer)

def result : Option Answer → Word
  | none => [.bit false]
  | some a => .bit true :: phys (rat ∘ a)
end Tape

structure Machine extends Turing.TM2ComputableAux Γ' Γ' where
  finite : ∀ k, Finite (tm.Γ k)

def Machine.runs (m : Machine) (x y : Tape.Word) (t : ℕ) : Prop :=
  Nonempty (Turing.TM2OutputsInTime m.tm (x.map m.inputAlphabet.symm)
    (some (y.map m.outputAlphabet.symm)) t)

/-- The second stage must implement the test also on rejected candidates.
Only successful runs on the promise are subject to the joint time bound. -/
structure Algorithm where
  search : Machine
  verify : Machine
  correct : ∀ μ y T p c, ∃ t, verify.runs
    (Tape.input μ y T p ++ Tape.certificate c)
    (Tape.result (check (query μ y T p) c)) t

def Paid (A : Algorithm) (Q : Polynomial ℕ) (B : ℕ) (μ : ℚ) (y : Launch)
    (T : ℚ) (p : ℕ) (c : Candidate) : Prop :=
  check (query μ y T p) c = some c.answer ∧
  ∃ s t, A.search.runs (Tape.input μ y T p) (Tape.certificate c) s ∧
    A.verify.runs (Tape.input μ y T p ++ Tape.certificate c)
      (Tape.result (some c.answer)) t ∧
    s + t + (Tape.input μ y T p).length + (Tape.certificate c).length +
      (Tape.result (some c.answer)).length ≤ Q.eval (B + (Tape.rat T).length + p + 1)

noncomputable section

def embed (y : Launch) : Space := fun i => y i
def origin (a : Anchor) : Space := fun i => a i
def box (a : Anchor) := PlanetaryBlocks.cube (origin a) 1
def dyadic (B : ℕ) (y : Launch) := ∀ i, ∃ z : ℤ, y i = z / (2:ℚ)^B
def horizon (B : ℕ) : ℚ := 2^(B/5)

/-- One motion, fixed before choosing the signed date or the precision. -/
def Predicts (A : Algorithm) (Q : Polynomial ℕ) (μ : ℚ) (M δ : ℝ)
    (B : ℕ) (y : Launch) : Prop :=
  let a := (query μ y 0 0).input
  let H : ℝ := horizon B
  ∃ x v, Solves a.m (Icc (-H) H) x v ∧ x 0 = a.p ∧ v 0 = a.v ∧
    (∀ t ∈ Icc (-H) H, ‖physical (x t) (v t)‖ ≤ M ∧
      ∀ i j, i ≠ j → δ ≤ separation (x t i) (x t j)) ∧
    ∀ T : ℚ, |T| ≤ horizon B → ∀ p : ℕ, ∃ c,
      Paid A Q B μ y T p c ∧
      Real.sqrt (∑ i, (physical (x T) (v T) i - (c.answer i : ℝ))^2) ≤ 1/2^p

/-- TB-73 acceptance target. The full mesh is specified extensionally;
in particular the denominator cannot be a chosen subgrid. -/
def R16c : Prop :=
  ∃ μ : ℚ, 0 < μ ∧ ∃ a : Anchor, 0 < MeasureTheory.volume (box a) ∧
  ∃ η M δ : ℝ, 0 < η ∧ 0 < M ∧ 0 < δ ∧
  ∃ (A : Algorithm) (Q : Polynomial ℕ), ∀ᶠ B : ℕ in atTop,
    ∃ mesh G : Finset Launch,
      (∀ y, y ∈ mesh ↔ embed y ∈ box a ∧ dyadic B y) ∧
      mesh.card = (2^B)^12 ∧ G ⊆ mesh ∧ η * mesh.card ≤ G.card ∧
      ∀ y ∈ G, Predicts A Q μ M δ B y

end
end ThreeBody.PredictionTarget
