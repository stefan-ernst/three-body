module

public import ThreeBody.EndpointDomain
import Mathlib.Tactic.Linarith

/-! TB-108. Compile the physical masks and piecewise fits of R20a §4
into the two-state rational sign language. Keep every closed patch at
a seam; only the rational readout chooses a single incident piece. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointForms
open BlockArc BlockCheck EndpointRelation MvPolynomial

abbrev State := Physical → ℝ
abbrev Poly := MvPolynomial Physical ℚ
abbrev Row := List Poly
abbrev Mask := List Row

def view (x : Z) : State := fun i => x (.inl i)
def launch (q : Query) : Answer := physical q.x q.v
def cast (a : Answer) : State := fun i => a i

theorem launch_eq (q : Query) : cast (launch q) = view (start q) := by
  funext i
  cases i <;> rfl

def value (p : Poly) (x : State) := eval x (p.map (algebraMap ℚ ℝ))
def applies (a : Row) (x : State) := ∀ p ∈ a, 0 ≤ value p x
def region (D : Mask) : Set State := {x | ∃ a ∈ D, applies a x}

structure Piece where
  patch : Row
  center : Physical → Poly

def Piece.atPoint (P : Piece) (x : State) : State := fun i => value (P.center i) x

def centers (ps : List Piece) (x : State) : Set State :=
  {u | ∃ P ∈ ps, applies P.patch x ∧ u = P.atPoint x}

def incident (a : Answer) (P : Piece) :=
  P.patch.all fun p => decide (0 ≤ eval a p)

def readout (ps : List Piece) (a : Answer) : Answer :=
  match ps.find? (incident a) with
  | none => 0
  | some P => fun i => eval a (P.center i)

theorem readout_mem (ps : List Piece) (a : Answer) (h : (centers ps (cast a)).Nonempty) :
    cast (readout ps a) ∈ centers ps (cast a) := by
  have eq (p : Poly) : (eval a p : ℝ) = value p (cast a) := by
    exact (eval₂_comp (algebraMap ℚ ℝ) a p).trans (eval₂_eq_eval_map ..)
  have iff (p : Piece) : incident a p = true ↔ applies p.patch (cast a) := by
    simp [incident, applies, ← eq]
  unfold readout
  split
  next e =>
    obtain ⟨_,P,hp,ok,_⟩ := h
    exact (List.find?_eq_none.mp e P hp ((iff P).mpr ok)).elim
  next P e =>
    exact ⟨P,List.mem_of_find?_eq_some e,(iff P).mp (List.find?_some e),funext fun i => eq _⟩

def box {ι κ : Type} [Fintype κ] (r : ℚ) (d : κ → MvPolynomial ι ℚ) :=
  (Finset.univ : Finset κ).toList.flatMap fun i => [C r - d i, C r + d i]

theorem box_iff {ι κ : Type} [Fintype κ] (r : ℚ) (d : κ → MvPolynomial ι ℚ) (x : ι → ℝ) :
    (∀ p ∈ box r d, 0 ≤ eval x (p.map (algebraMap ℚ ℝ))) ↔
    ∀ i, |eval x ((d i).map (algebraMap ℚ ℝ))| ≤ (r : ℝ) := by
  have rat : algebraMap ℚ ℝ r = (r : ℝ) := rfl
  simp only [box,List.mem_flatMap,Finset.mem_toList,Finset.mem_univ,true_and,
    List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro h i
    have a := h _ ⟨i,Or.inl rfl⟩
    have b := h _ ⟨i,Or.inr rfl⟩
    simp only [map_sub,map_add,map_C,eval_C,rat] at a b
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rintro h p ⟨i,rfl|rfl⟩ <;> simp only [map_sub,map_add,map_C,eval_C,rat] <;>
      linarith [(abs_le.mp (h i)).1,(abs_le.mp (h i)).2]

def seed (a : Answer) : Mask := [box 0 fun i => X i - C (a i)]

theorem seed_iff (a : Answer) (x : State) : x ∈ region (seed a) ↔ x = cast a := by
  simp only [region,Set.mem_ofPred_eq,seed,List.mem_singleton,exists_eq_left,applies,value,box_iff]
  simp [sub_eq_zero,funext_iff,cast]

def leftVar (i : Physical) : Coord ⊕ Coord := .inl (.inl i)
def leftRow (a : Row) := a.map fun p => rename leftVar p
def maskForm (D : Mask) : Form := D.map leftRow

private theorem left_iff (a : Row) (x y : Z) :
    (∀ p ∈ leftRow a, 0 ≤ eval (Sum.elim x y) (p.map (algebraMap ℚ ℝ))) ↔
      applies a (view x) := by
  simp only [leftRow,List.forall_mem_map,map_rename,eval_rename]
  rfl

theorem mask_iff (D : Mask) (x : Z) :
    holds (maskForm D) x x ↔ view x ∈ region D := by
  simp [holds,maskForm,region,left_iff,-eval_map]

def band (r : ℚ) (P : Piece) :=
  box r fun i => X (Sum.inr (Sum.inl i) : Coord ⊕ Coord) - rename leftVar (P.center i)

def relation (D : Mask) (ps : List Piece) (r : ℚ) : Form :=
  D.flatMap fun a => ps.map fun P => leftRow a ++ leftRow P.patch ++ band r P

theorem relation_iff (D : Mask) (ps : List Piece) {r : ℚ} (hr : 0 ≤ (r : ℝ)) (x y : Z) :
    holds (relation D ps r) x y ↔ view x ∈ region D ∧
      ∃ u ∈ centers ps (view x), dist (view y) u ≤ (r : ℝ) := by
  have test (P : Piece) :
      (∀ p ∈ band r P, 0 ≤ eval (Sum.elim x y) (p.map (algebraMap ℚ ℝ))) ↔
        dist (view y) (P.atPoint (view x)) ≤ (r : ℝ) := by
    rw [band,box_iff,dist_pi_le_iff hr]
    simp only [map_sub,map_X,eval_X,map_rename,eval_rename,Real.dist_eq]
    rfl
  simp only [holds,relation,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨_,⟨a,ha,P,hP,rfl⟩,ok⟩
    simp only [List.forall_mem_append,left_iff,test] at ok
    exact ⟨⟨a,ha,ok.1.1⟩,_,⟨P,hP,ok.1.2,rfl⟩,ok.2⟩
  · rintro ⟨⟨a,ha,da⟩,_,⟨P,hP,dp,rfl⟩,near⟩
    refine ⟨_,⟨a,ha,P,hP,rfl⟩,?_⟩
    simp only [List.forall_mem_append,left_iff,test]
    exact ⟨⟨da,dp⟩,near⟩

end ThreeBody.EndpointForms
