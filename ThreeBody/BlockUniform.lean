module
public import ThreeBody.BlockFund
public import ThreeBody.BlockReadBits
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Positivity

/-! TB-70. A polynomial bound on the number of attempts of the
query-only program, including its failures. This is a uniform success
theorem, not a simulation of those attempts on binary tapes. -/
@[expose] public section
noncomputable section
namespace ThreeBody.BlockLearn.Uniform
open BlockArc BlockCheck Polynomial
variable {q : Query} {r t d B : ℕ}

def width (r t : ℕ) := t^4+t^r

theorem within {c : Setup} {F : c.Data} {H : ℝ} (a : Range r t c F H) :
    Search.Within c (4*t^2) (width r t) := by
  have le : t ≤ width r t := (Nat.le_pow (by decide : 0 < 4)).trans (Nat.le_add_right ..)
  have tt : t^r ≤ width r t := Nat.le_add_left ..
  refine ⟨a.cells.trans le,by rw [a.precision]; exact Nat.le_add_right ..,a.depth.trans le,
    a.box.trans tt,a.degree.trans tt,a.height.trans tt,a.localDegree.trans tt,
    a.localHeight.trans tt,?_⟩
  unfold width
  have := space a.large
  omega

/-- The mesh, (P) witnesses, true derivatives, and true one-cell
truncations are entirely in `Prop`. The date and precision constraints
only require covering the query. -/
def Horizon (q : Query) (r t : ℕ) :=
  ∃ (c : Setup) (F : c.Data) (V : Form.Variation c) (H : ℝ),
    Range r t c F H ∧ |q.T| ≤ (2:ℚ)^c.n / 2^c.depth ∧
    F.Analytic q ∧ F.Variation V ∧ Form.Local F V q H

theorem scheduled (r : ℕ) :
    ∃ T, ∀ (t : ℕ), T ≤ t → ∀ (q : Query), q.p+4 ≤ t →
      (∀ i, 0 < q.m i) → (∀ i j, i ≠ j → 0 < q.square i j) → Horizon q r t →
      ∃ j < (width r t+1)^16, Search.First q 0 j ∧ Search.run q = some (Search.trial q j) := by
  obtain ⟨T,h⟩ := threshold r
  refine ⟨T,fun t ht q prec pos apart w => ?_⟩
  obtain ⟨c,F,V,H,a,date,flow,var,loc⟩ := w
  have start := h ⟨t,c,F,H,a,0,le_rfl,zero_le_one⟩ ht
  have e := small_error a start
  have unit : 0 ≤ Form.error F H ∧ Form.error F H ≤ 1 :=
    ⟨e.1,e.2.trans (by
      have le : 1 ≤ S t := le_trans (by norm_num) (big a.large)
      rw [one_div]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ le))⟩
  have fund := funds a unit e.2 (h ⟨t,c,F,H,a,_,unit⟩ ht)
  exact Search.scheduled (within a) (scale a prec date) (bounds a flow start)
    var loc fund pos apart

def dateBits (q : Query) := q.T.num.natAbs.size + q.T.den.size + 1
def inputSize (B : ℕ) (q : Query) := B+dateBits q+q.p+1

/-- `B` bounds launch component heights. The fixed dimension makes
maximum and sum of component lengths equivalent up to constants. -/
structure Promised (r d B : ℕ) (q : Query) : Prop where
  mass : ∀ i, Bits B (q.m i)
  pos : ∀ i j, Bits B (q.x i j)
  vel : ∀ i j, Bits B (q.v i j)
  positive : ∀ i, 0 < q.m i
  apart : ∀ i j, i ≠ j → 0 < q.square i j
  theory : ∀ t, (inputSize B q+4)^d ≤ t → Horizon q r t

theorem Promised.bits (a : Promised r d B q) : InputBits q (inputSize B q) := by
  have le : B ≤ inputSize B q := by unfold inputSize; omega
  refine ⟨fun i => (a.mass i).mono le,fun i j => (a.pos i j).mono le,
    fun i j => (a.vel i j).mono le,⟨?_,?_⟩⟩ <;>
    exact (Nat.lt_size_self _).le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold inputSize dateBits; omega))

def attempts (r d T : ℕ) : ℕ[X] :=
  let t := C T + (X+4)^d + (X+4)
  (t^4+t^r+1)^16

def Result (q : Query) (B j : ℕ) :=
  Search.First q 0 j ∧ Search.run q = some (Search.trial q j) ∧
  (∀ i ≤ j, let (c,k) := Search.decode i
    Search.Within c k i ∧
    Heights.Tests (Search.trial q i) q (Heights.budget c (inputSize B q) k) (Size.base c) ∧
    ∀ l, Bits (Heights.outputSize c (inputSize B q)+1+(q.p+4)) ((Search.trial q i).answer l)) ∧
  ∃ x v, Spatial.Clip.Arc q.input x v (q.T : ℝ) ∧
    (∀ y u, Spatial.Clip.Arc q.input y u (q.T : ℝ) →
      ∀ s ∈ Set.uIcc 0 (q.T : ℝ), x s = y s ∧ v s = u s) ∧
    Real.sqrt (∑ i, (physical (x q.T) (v q.T) i - ((Search.trial q j).answer i:ℝ))^2) ≤
      1/2^q.p

/-- One polynomial per pair of uniform growth exponents; one search
for all exponents. The polynomial is not passed to the search. -/
theorem search (r d : ℕ) :
    ∃ P : ℕ[X], ∀ (B : ℕ) (q : Query), Promised r d B q →
      ∃ j < P.eval (inputSize B q), Result q B j := by
  obtain ⟨T,h⟩ := scheduled r
  refine ⟨attempts r d T,fun B q a => ?_⟩
  let N := inputSize B q
  let t := T + (N+4)^d + (N+4)
  have prec : q.p+4 ≤ t := by unfold t N inputSize; omega
  obtain ⟨j,hj,f,out⟩ := h t (by unfold t; omega) q prec a.positive a.apart
    (a.theory _ (by unfold t N; omega))
  refine ⟨j,?_,f,out,fun i _ => Heights.trial a.bits i,BlockCheck.sound _ _ f.accepted⟩
  simpa only [attempts,eval_pow,eval_add,eval_C,eval_X,eval_ofNat,eval_one,width,t,N] using hj

end ThreeBody.BlockLearn.Uniform
