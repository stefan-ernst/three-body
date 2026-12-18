module

public import ThreeBody.EndpointSignSearch

/-! TB-108. A missing positive conclusion has a least positive row
about a witness. Recover that row using only decision bits. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Patterns
open BlockArc Storage Signs EndpointRelation
open Request (Solver)

abbrev Row := List SignPoly

def yes (x y : Z) (p : SignPoly) : Prop :=
  0 ≤ MvPolynomial.eval (Sum.elim x y) (p.map (algebraMap ℚ ℝ))

open Classical in
def pattern (ps : Row) (x y : Z) := ps.filter fun p => decide (yes x y p)

@[simp] theorem in_pattern (ps : Row) (x y : Z) (p : SignPoly) :
    p ∈ pattern ps x y ↔ p ∈ ps ∧ yes x y p := by
  classical
  simp [pattern]

def Uses (ps : Row) (r : Form) := ∀ row ∈ r, ∀ p ∈ row, p ∈ ps

theorem transfer {ps : Row} {r : Form} {x y u w : Z}
    (uses : Uses ps r) (got : holds r x y)
    (h : ∀ p ∈ pattern ps x y, yes u w p) : holds r u w := by
  obtain ⟨row,hr,good⟩ := got
  exact ⟨row,hr,fun p hp => h p ((in_pattern ..).mpr ⟨uses row hr p hp,good p hp⟩)⟩

def askBit (o : Solver) (f : Formula) := o (wire.put f)

def extract (o : Solver) (a b : Slot) : Row → Formula → Row
  | [],_ => []
  | p::ps,f =>
    let g := ge (pair a b p)
    if askBit o (f.both g) then p :: extract o a b ps (f.both g)
    else extract o a b ps (f.both g.neg)

theorem extract_spec {o : Solver} (ok : Answers o) (a b : Slot) (ps : Row)
    {f : Formula} (sat : Sat f) :
    ∃ v, meaning v f ∧ extract o a b ps f = pattern ps (v a) (v b) := by
  classical
  induction ps generalizing f with
  | nil =>
    obtain ⟨v,h⟩ := sat
    exact ⟨v,h,by simp [extract,pattern]⟩
  | cons p ps ih =>
    let g := ge (pair a b p)
    have eq (v : Point) : meaning v g ↔ yes (v a) (v b) p := by
      unfold g
      rw [ge_iff,pair_eq]; rfl
    rw [extract]
    split
    · rename_i h
      obtain ⟨v,⟨hv,hg⟩,e⟩ := ih ((ok _).mp h)
      exact ⟨v,hv,by simp [e,pattern,(eq v).mp hg]⟩
    · rename_i h
      have sat' : Sat (f.both g.neg) := by
        obtain ⟨v,hv⟩ := sat
        exact ⟨v,hv,fun hg => h ((ok _).mpr ⟨v,hv,hg⟩)⟩
      obtain ⟨v,⟨hv,hg⟩,e⟩ := ih sat'
      have no : ¬ yes (v a) (v b) p := fun hp => hg ((eq v).mpr hp)
      exact ⟨v,hv,by simp [g] at e; simp [e,pattern,no]⟩

open Classical in
/-- Proof-only universe: no enumeration of subsets by the learner. -/
def realized (ps : Row) : Finset Row :=
  ps.sublists.toFinset.filter fun r => ∃ x y, r = pattern ps x y

theorem mem_realized (ps : Row) (x y : Z) : pattern ps x y ∈ realized ps := by
  classical
  apply Finset.mem_filter.mpr
  exact ⟨List.mem_toFinset.mpr (List.mem_sublists.mpr (List.filter_sublist ..)),x,y,rfl⟩

theorem count (ps : Row) : (realized ps).card ≤ 2^ps.length := by
  classical
  apply (Finset.card_filter_le ..).trans
  simpa using List.toFinset_card_le ps.sublists

end ThreeBody.EndpointDiscovery.Patterns
