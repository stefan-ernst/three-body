module

public import ThreeBody.EndpointInteger
public import ThreeBody.EndpointRequest

/-! TB-108. Common input for discovery and verification: a finite Boolean
formula of weak integer signs, with one existential block of 63 reals. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Signs
open BlockArc MvPolynomial Storage

abbrev Slot := Fin 3
abbrev Var := Slot × Coord
abbrev Point := Slot → Z
abbrev Poly := MvPolynomial Var ℚ

inductive Formula
  | atom (p : MvPolynomial Var ℤ)
  | both (a b : Formula)
  | neg (a : Formula)

def meaning (v : Point) : Formula → Prop
  | .atom p => 0 ≤ eval (Function.uncurry v) (p.map (Int.castRingHom ℝ))
  | .both a b => meaning v a ∧ meaning v b
  | .neg a => ¬ meaning v a

def Sat (a : Formula) := ∃ v, meaning v a

def val (v : Point) (p : Poly) := eval (Function.uncurry v) (p.map (algebraMap ℚ ℝ))
def ge (p : Poly) := Formula.atom (clear p)
def positive (p : Poly) := (ge (-p)).neg
def equal (p q : Poly) := (ge (p-q)).both (ge (q-p))
def within (p : Poly) (r : ℚ) := (ge (C r - p)).both (ge (p + C r))
def implies (a b : Formula) := (a.both b.neg).neg
def either (a b : Formula) := (a.neg.both b.neg).neg

variable {α : Type}
def every (f : α → Formula) : List α → Formula
  | [] => ge 0
  | a::l => (f a).both (every f l)
def someOf (f : α → Formula) (l : List α) := (every (fun a => (f a).neg) l).neg
def each [Fintype α] (f : α → Formula) := every f Finset.univ.toList

variable (v : Point)
@[simp] theorem both_iff (a b) : meaning v (.both a b) ↔ meaning v a ∧ meaning v b := by
  rw [meaning]
@[simp] theorem neg_iff (a) : meaning v (.neg a) ↔ ¬ meaning v a := by rw [meaning]
@[simp] theorem ge_iff (p) : meaning v (ge p) ↔ 0 ≤ val v p := by
  rw [ge,meaning,sign]; rfl
@[simp] theorem positive_iff (p) : meaning v (positive p) ↔ 0 < val v p := by
  simp [positive,val]
@[simp] theorem equal_iff (p q) : meaning v (equal p q) ↔ val v p = val v q := by
  simp only [equal,both_iff,ge_iff,val,map_sub,sub_nonneg]
  exact le_antisymm_iff.symm.trans eq_comm
@[simp] theorem within_iff (p r) : meaning v (within p r) ↔ |val v p| ≤ (r:ℝ) := by
  simp only [within,both_iff,ge_iff,val,map_sub,map_neg,map_C,eval_C,sub_nonneg,
    ← sub_neg_eq_add,abs_le]
  exact and_comm
@[simp] theorem implies_iff (a b) : meaning v (implies a b) ↔ (meaning v a → meaning v b) := by
  simp [implies]
@[simp] theorem either_iff (a b) : meaning v (either a b) ↔ meaning v a ∨ meaning v b := by
  simp [either,or_iff_not_imp_left]
@[simp] theorem every_iff (f : α → Formula) (l) :
    meaning v (every f l) ↔ ∀ a ∈ l, meaning v (f a) := by
  induction l <;> simp_all [every,val]
@[simp] theorem someOf_iff (f : α → Formula) (l) :
    meaning v (someOf f l) ↔ ∃ a ∈ l, meaning v (f a) := by simp [someOf]
@[simp] theorem each_iff [Fintype α] (f : α → Formula) :
    meaning v (each f) ↔ ∀ a, meaning v (f a) := by simp [each]

def pair (a b : Slot) (p : SignPoly) : Poly :=
  rename (Sum.elim (Prod.mk a) (Prod.mk b)) p

theorem pair_eq (a b p) : val v (pair a b p) =
    eval (Sum.elim (v a) (v b)) (p.map (algebraMap ℚ ℝ)) := by
  rw [val,pair,map_rename,eval_rename]
  congr 2
  funext i
  cases i <;> rfl

def table (a b : Slot) (r : EndpointRelation.Form) :=
  someOf (every (fun p => ge (pair a b p))) r

@[simp] theorem table_iff (a b r) :
    meaning v (table a b r) ↔ EndpointRelation.holds r (v a) (v b) := by
  simp [table,pair_eq,EndpointRelation.holds]

def question (r : Request.Packet) :=
  (either (table 1 1 r.1.1) (table 0 1 r.1.2)).both
    ((every (fun p => ge (pair 1 1 p)) r.2.1).both
      (someOf (fun p => (within (pair 1 1 p) 3).neg) r.2.2))

theorem question_iff (r : Request.Packet) : Sat (question r) ↔ Request.Feasible r := by
  simp only [Sat,question,both_iff,either_iff,table_iff,every_iff,ge_iff,someOf_iff,
    neg_iff,within_iff,pair_eq,not_le,Rat.cast_ofNat,Request.Feasible,Request.atTarget]
  exact ⟨fun ⟨w,h⟩ => ⟨w 0,w 1,h⟩,fun ⟨x,y,h⟩ => ⟨![x,y,y],h⟩⟩

end ThreeBody.EndpointDiscovery.Signs
