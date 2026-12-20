module

public import ThreeBody.BlockMachine
public import ThreeBody.PlanetaryBlocks
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! TB-73. A closed promise problem. The parameter `B` occurs in the
cost and the promise, never on a tape. Use the TB-70 binary program
and its full TB-69 certificate, including the 18-entry readout. -/
@[expose] public section
namespace ThreeBody.PredictionTarget
open BlockArc BlockCheck BlockLearn Filter Set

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

/-- A single all-binary TM2 implementing the actual trial and checker,
including the rejection transition on unsuccessful attempts. -/
structure Algorithm where
  engine : Binary.Engine
  trialCost : Polynomial ℕ
  implements : engine.Trial trialCost

noncomputable section

/-- Charge machine steps plus input and *all* trial wire lengths. -/
def PaidQuery (A : Algorithm) (Q : Polynomial ℕ) (B : ℕ) (q : Query) (c : Candidate) : Prop :=
  check q c = some c.answer ∧
  ∃ j t, Search.First q 0 j ∧ c = Search.trial q j ∧
    Nonempty (Turing.TM2OutputsInTime A.engine.machine (Binary.query.put q)
      (some (Binary.candidate.put c)) t) ∧
    t + Binary.query.len q +
      (∑ i ∈ Finset.range (j+1), Binary.candidate.len (Search.trial q i)) ≤
       Q.eval (Uniform.inputSize B q)

def Paid (A : Algorithm) (Q : Polynomial ℕ) (B : ℕ) (μ : ℚ) (y : Launch)
    (T : ℚ) (p : ℕ) := PaidQuery A Q B (query μ y T p)

def embed (y : Launch) : Space := fun i => y i
def origin (a : Anchor) : Space := fun i => a i
def box (a : Anchor) := PlanetaryBlocks.cube (origin a) 1
def dyadic (B : ℕ) (y : Launch) := ∀ i, ∃ z : ℤ, y i = z / (2:ℚ)^B
def horizon (B : ℕ) : ℚ := 2^(B/5)

/-- One motion, fixed before choosing the signed date or the precision. -/
def ThroughInput (A : Algorithm) (Q : Polynomial ℕ) (mass : Body → ℚ) (M δ : ℝ)
    (B : ℕ) (x₀ v₀ : Points) (D : ℚ) : Prop :=
  let a := (⟨mass,x₀,v₀,0,0⟩ : Query).input
  let H : ℝ := D
  ∃ x v, Solves a.m (Icc (-H) H) x v ∧ x 0 = a.p ∧ v 0 = a.v ∧
    (∀ t ∈ Icc (-H) H, ‖physical (x t) (v t)‖ ≤ M ∧
      ∀ i j, i ≠ j → δ ≤ separation (x t i) (x t j)) ∧
    ∀ T : ℚ, |T| ≤ D → ∀ p : ℕ, ∃ c,
       PaidQuery A Q B ⟨mass,x₀,v₀,T,p⟩ c ∧
       Real.sqrt (∑ i, (physical (x T) (v T) i - (c.answer i : ℝ))^2) ≤ 1/2^p

def Through (A : Algorithm) (Q : Polynomial ℕ) (μ : ℚ) (M δ : ℝ)
    (B : ℕ) (y : Launch) (D : ℚ) : Prop :=
  ThroughInput A Q (masses μ) M δ B (centered μ y 0) (centered μ y 1) D

def Predicts (A : Algorithm) (Q : Polynomial ℕ) (μ : ℚ) (M δ : ℝ)
    (B : ℕ) (y : Launch) : Prop := Through A Q μ M δ B y (horizon B)

/-- The full mesh is specified extensionally;
in particular the denominator cannot be a chosen subgrid. -/
def GridInput (D : ℕ → ℚ) (mass : Body → ℚ) (center : Launch → Fin 2 → Points)
    (A : Algorithm) : Prop :=
  ∃ a : Anchor, 0 < MeasureTheory.volume (box a) ∧
  ∃ η M δ : ℝ, 0 < η ∧ 0 < M ∧ 0 < δ ∧
  ∃ Q : Polynomial ℕ, ∀ᶠ B : ℕ in atTop,
    ∃ mesh G : Finset Launch,
      (∀ y, y ∈ mesh ↔ embed y ∈ box a ∧ dyadic B y) ∧
      mesh.card = (2^B)^12 ∧ G ⊆ mesh ∧ η * mesh.card ≤ G.card ∧
      ∀ y ∈ G, ThroughInput A Q mass M δ B (center y 0) (center y 1) (D B)

def GridThrough (D : ℕ → ℚ) : Prop :=
  ∃ μ : ℚ, 0 < μ ∧ ∃ a : Anchor, 0 < MeasureTheory.volume (box a) ∧
  ∃ η M δ : ℝ, 0 < η ∧ 0 < M ∧ 0 < δ ∧
  ∃ (A : Algorithm) (Q : Polynomial ℕ), ∀ᶠ B : ℕ in atTop,
    ∃ mesh G : Finset Launch,
      (∀ y, y ∈ mesh ↔ embed y ∈ box a ∧ dyadic B y) ∧
      mesh.card = (2^B)^12 ∧ G ⊆ mesh ∧ η * mesh.card ≤ G.card ∧
      ∀ y ∈ G, Through A Q μ M δ B y (D B)

def R16c : Prop := GridThrough horizon

/-- TB-158. The integer offset is fixed before all grid depths. -/
def InverseGrid : Prop := ∃ b₀ : ℕ, GridThrough (fun B => 2^(B-b₀))

end
end ThreeBody.PredictionTarget
