module

public import ThreeBody.EndpointRecordSize
import Mathlib.Tactic.Linarith

/-! R20a §§3–4. Compile each intersection query to rational signs in
one existential block of two lifted states. No validity condition is
imposed on the extra coordinates. Both strict and weak signs matter. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Request
open BlockArc EndpointForms Storage BlockLearn.Binary MvPolynomial
open EndpointRelation (Form holds)

abbrev Origin := Form × Form
abbrev Packet := Origin × List SignPoly × List SignPoly
abbrev Solver := Tape → Bool

def originWire := formWire.pair formWire
def wire : Wire Packet := originWire.pair (polyWire.list.pair polyWire.list)

def origin : Source → Origin
  | .mask D => (maskForm D,[])
  | .band D ps s => (maskForm D,if 0 ≤ s then relation D ps s else [])

def strict : Option Row → List SignPoly
  | none => [C 4]
  | some ps => leftRow ps

def packet (V : Source) (w : Option Row) (u : Tile) : Packet :=
  (origin V,leftRow u.guard,strict w)

def atTarget (p : SignPoly) (y : Z) :=
  eval (Sum.elim y y) (p.map (algebraMap ℚ ℝ))

def Feasible (r : Packet) :=
  ∃ x y : Z, (holds r.1.1 y y ∨ holds r.1.2 x y) ∧
    (∀ p ∈ r.2.1, 0 ≤ atTarget p y) ∧ ∃ p ∈ r.2.2, 3 < |atTarget p y|

private theorem from_origin (V : Source) (y : Z) :
    (∃ x, holds (origin V).1 y y ∨ holds (origin V).2 x y) ↔ view y ∈ V.points := by
  cases V with
  | mask D => simp [origin,mask_iff,Source.points,show ∀ x, ¬ holds [] x y by simp [holds]]
  | band D ps s =>
    have rel (x) : holds (origin (.band D ps s)).2 x y ↔
        view x ∈ region D ∧ ∃ z ∈ centers ps (view x), dist (view y) z ≤ (s:ℝ) := by
      simp only [origin]
      split
      · exact relation_iff _ _ (by assumption_mod_cast) _ _
      · rename_i neg
        have lt : (s:ℝ) < 0 := by exact_mod_cast not_le.mp neg
        simp [holds,fun z => (lt.trans_le (dist_nonneg (x := view y) (y := z))).not_ge]
    simp only [rel,show (origin (.band D ps s)).1 = maskForm D from rfl,mask_iff,
      Source.points,temporary,Set.mem_union,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x,h|h⟩
      · exact .inl h
      · exact .inr ⟨view x,h⟩
    · rintro (h|⟨x,h⟩)
      · exact ⟨y,.inl h⟩
      · exact ⟨inflate x,.inr (by rwa [view_inflate])⟩

private theorem target (p : Poly) (y : Z) :
    atTarget (rename leftVar p) y = value p (view y) := by
  rw [atTarget,map_rename,eval_rename]
  rfl

theorem compile (V : Source) (w : Option Row) (u : Tile) :
    Feasible (packet V w u) ↔ ∃ z ∈ V.wanted w, u.contains z := by
  have aux (y : Z) :
      (∃ x, (holds (origin V).1 y y ∨ holds (origin V).2 x y) ∧
        (∀ p ∈ leftRow u.guard, 0 ≤ atTarget p y) ∧
        ∃ p ∈ strict w, 3 < |atTarget p y|) ↔
        view y ∈ V.wanted w ∧ u.contains (view y) := by
    rw [exists_and_right,from_origin,← u.applies_iff]
    cases w with
    | none =>
      have four : 3 < |atTarget (C 4) y| := by norm_num [atTarget]
      simp [strict,Source.wanted,applies,leftRow,target,four]
    | some ps =>
      simp [strict,Source.wanted,applies,leftRow,target,and_assoc,and_left_comm,and_comm]
  rw [Feasible,exists_comm]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨view y,(aux y).mp hy⟩
  · rintro ⟨z,hz⟩
    exact ⟨inflate z,(aux _).mpr (by rwa [view_inflate])⟩

def Accurate (solve : Solver) (cap : ℕ) :=
  ∀ r, wire.len r ≤ cap → (solve (wire.put r) = true ↔ Feasible r)

open Classical in
def classicalSolver : Solver := fun xs => decide (Feasible (wire.get xs).1)

theorem classical_accurate (cap) : Accurate classicalSolver cap := by
  intro r _
  have e := wire.parse r []
  rw [List.append_nil] at e
  simp [classicalSolver,e]

def limited (cap : ℕ) (solve : Solver) : Test := fun V w u =>
  let xs := wire.put (packet V w u)
  if xs.length ≤ cap then solve xs else false

theorem agrees {cap solve} (ok : Accurate solve cap) {V w u}
    (sz : wire.len (packet V w u) ≤ cap) : limited cap solve V w u = truth V w u := by
  apply Bool.eq_iff_iff.mpr
  unfold Wire.len at sz
  simp only [limited,sz,↓reduceIte]
  exact (ok _ sz).trans ((compile ..).trans (truth_exact ..).symm)

end ThreeBody.EndpointDiscovery.Request
