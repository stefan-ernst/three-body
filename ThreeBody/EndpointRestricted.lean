module

public import ThreeBody.EndpointRelative
public import ThreeBody.EndpointHullPower
import Mathlib.Tactic.FinCases

/-! TB-108, R20a-i. Use the same integer guard throughout training,
answer recovery and verification. No openness of the zero set is needed. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Restricted
open BlockArc BlockCheck EndpointDomain Signs Patterns Hull Equations
open EndpointRelation (start holds)
open Request (Solver)

abbrev Slice (K : Z → Prop) := {v : Point // ∀ i, K (v i)}
def points (K : Z → Prop) (v : Slice K) : Point := v.val

variable {K : Z → Prop} {q : Query} {e : Data} {o : Solver} {d : ℕ}

def triple {x y z : Z} (a : K x) (b : K y) (c : K z) : Slice K :=
  ⟨![x,y,z],by
    intro i; fin_cases i
    · exact a
    · exact b
    · exact c⟩

theorem close (cl : ∀ k : Key, k.1 ≤ top e → ¬ SatAt (points K) (gap q e k))
    (gateOk : gate q e = true) (init : K (start q))
    (space : ∀ x, starts e K 0 x → ‖x‖ + 1 ≤ (e.R:ℝ))
    (out : ∀ y, ends e K (top e) (start q) y →
      ∀ i, |y (.inl i) - (e.answer i : ℝ)| ≤ 1/(10*2^q.p)) : Relative q e K := by
  have force (k : Key) (le : k.1 ≤ top e) (v : Slice K)
      (h : meaning v.val (need q e k)) : holds (field e k) (v.val 0) (v.val (slot k)) := by
    by_contra no
    exact cl k le ⟨v,h,fun ht => no ((table_iff ..).mp ht)⟩
  obtain ⟨mass,apart,small⟩ := (gate_iff ..).mp gateOk
  refine { mass,apart,small, room := space, last := out
           launch := ?_, nest := ?_, middle := ?_, double := ?_, base := ?_ }
  · have h := (pin_iff (triple init init init).val apart).mpr rfl
    refine ⟨⟨(graphTest_iff ..).mp h.1,force (top e,false) le_rfl (triple init init init) ?_⟩,init⟩
    simpa only [need,Bool.false_eq_true,↓reduceIte] using h
  · intro j lt x hx
    refine ⟨⟨hx.1.1,force (j,false) lt.le (triple hx.2 init init) ?_⟩,hx.2⟩
    simp only [need,Bool.false_eq_true,↓reduceIte,lt.ne,either_iff,dom_iff]
    exact Or.inl hx.1
  · intro j lt x y hx hy
    refine ⟨⟨hy.1.1,force (j,false) lt.le (triple hy.2 hx.2 init) ?_⟩,hy.2⟩
    simp only [need,Bool.false_eq_true,↓reduceIte,lt.ne,either_iff,both_iff,dom_iff,rel_iff]
    exact Or.inr ⟨hx.1,hy.1⟩
  · intro j lt x y z hx hy hz
    refine ⟨⟨hz.1.1,force (j+1,true) lt (triple hx.2 hz.2 hy.2) ?_⟩,hz.2⟩
    simp only [need,↓reduceIte,Nat.succ_ne_zero,Nat.add_sub_cancel,both_iff,dom_iff,rel_iff]
    exact ⟨hx.1,hy.1,hz.1⟩
  · intro x y hx vy hy near
    refine ⟨vy,force (0,true) (Nat.zero_le _) (triple hx.2 hy init) ?_⟩
    simp only [need,↓reduceIte,both_iff,dom_iff,graphTest_iff,near_iff]
    exact ⟨hx.1,vy,near⟩

theorem select (ok : AnswersAt (points K) o) (t : Relative q e K)
    (small : ∀ i, BlockLearn.Bits d (e.answer i)) :
    Relative q {e with answer := Patterns.select q e o d} K := by
  refine { t with last := select_on ?_ t.last small }
  intro i high x
  rw [askBit,ok,SatAt]
  cases high <;>
    simp [-Subtype.exists,Patterns.cut,pin_iff _ t.apart,coord,val,Function.uncurry,Query.tolerance,
      lt_sub_iff_add_lt] <;> constructor
  all_goals
    first
    | rintro ⟨v,hv,hy,h⟩; rw [hv] at hy; exact ⟨_,⟨hy,v.property 1⟩,h⟩
    | rintro ⟨y,hy,h⟩; exact ⟨triple t.launch.2 hy.2 hy.2,rfl,hy.1,h⟩

/-- Bound both degrees and the generator heights. The full fixed
space may also contain equations too expensive to put on the wire. -/
def shortRows (q : Query) (d : ℕ) :=
  {p : LocalPoly | p ∈ learn q q.T d d ∧ Storage.Short d d p}

def zone (q : Query) (d : ℕ) (x : Z) :=
  ∀ p ∈ shortRows q d, MvPolynomial.aeval x p = 0

theorem initial (q : Query) (d : ℕ) : zone q d (start q) :=
  fun _ hp => launch q q.T d d _ hp.1

/-- The training set need not itself be invariant. Restrict to the
full invariant set only after the table has passed. -/
theorem strengthen (t : Relative q e (zone q d)) : Relative q e (Equations.guard q e d d) := by
  have same : learn q (step q e) d d = learn q q.T d d := by
    by_cases h : q.T = 0
    · simp [step,h]
    · rw [rescale q d d (show step q e ≠ 0 from div_ne_zero h (by positivity)),rescale q d d h]
  apply t.restrict (launch q (step q e) d d)
  rw [same]
  exact fun _ hx _ hp => hx _ hp.1

structure BasisFor (q : Query) (d : ℕ) where
  n : ℕ
  rows : Fin n → LocalPoly
  count : n ≤ (d+1)^21
  short : ∀ i, Storage.Short d d (rows i)
  span : Submodule.span ℚ (Set.range rows) = Submodule.span ℚ (shortRows q d)
  independent : LinearIndependent ℚ rows
  spec : ∀ x, zone q d x ↔ ∀ i, MvPolynomial.aeval x (rows i) = 0

def basis (q : Query) (d : ℕ) : BasisFor q d := Classical.choice (by
  have le : Submodule.span ℚ (shortRows q d) ≤ window d := by
    exact Submodule.span_le.mpr fun _ hp => ((fixed q q.T d d).1 hp.1).1
  have := Submodule.finiteDimensional_of_le le
  obtain ⟨g,mem,span,ind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (shortRows q d)
  refine ⟨⟨_,g,(Submodule.finrank_mono le).trans (round_bound d),fun i => (mem i).2,span,ind,?_⟩⟩
  intro x
  refine ⟨fun h i => h _ (mem i),fun h p hp => ?_⟩
  have sub : Submodule.span ℚ (Set.range g) ≤
      LinearMap.ker (MvPolynomial.aeval (R := ℚ) x).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  rw [span] at sub
  exact sub (Submodule.subset_span hp))

def mask (q : Query) (d : ℕ) := each (equations (basis q d).rows)

open Polynomial in
def maskCost :=
  let atom := Sized.signCost X (X+X+1)
  Sized.allCost (C 3) (Sized.allCost ((X+1)^21) (Sized.join atom atom))

open Polynomial in
theorem mask_size (q : Query) (d : ℕ) : wire.len (mask q d) ≤ maskCost.eval d := by
  change Sized d maskCost _
  unfold maskCost mask
  apply Sized.univ
  intro a
  unfold equations each
  apply Sized.all
  · simpa using (basis q d).count
  intro i _
  have s := ((basis q d).short i).renameTo (f := Prod.mk a) (fun _ _ h => (Prod.mk.inj h).2)
  have z : Storage.Short d d (0 : Poly) := by simpa using
    (Storage.Short.const (D := d) (ι := Var) (BlockLearn.Bits.zero d))
  apply Sized.both <;> apply Sized.sign
  · simpa using s.sub z
  · simpa using z.sub s

def restrict (a : Formula) (o : Solver) : Solver := fun xs =>
  o (wire.put (a.both (wire.get xs).1))

theorem ask (a f : Formula) (o : Solver) :
    askBit (restrict a o) f = askBit o (a.both f) := by
  have read : (wire.get (wire.put f)).1 = f := by
    simpa using congrArg Prod.fst (wire.parse f [])
  simp only [askBit,restrict,read]

theorem answers (ok : Answers o) (q : Query) (d : ℕ) :
    AnswersAt (points (zone q d)) (restrict (mask q d) o) := by
  intro f
  change askBit (restrict (mask q d) o) f = true ↔ _
  rw [ask,askBit,ok]
  simp only [Sat,mask,both_iff,each_iff,equations_iff,← (basis q d).spec]
  exact ⟨fun ⟨v,h,t⟩ => ⟨⟨v,h⟩,t⟩,fun ⟨v,h⟩ => ⟨v.val,v.property,h⟩⟩

theorem accepts (ok : Answers o) (q : Query) (d : ℕ) (e : Data) :
    askBit (restrict (mask q d) o) (violation q e) ≠ true ↔ Relative q e (zone q d) := by
  rw [ask,askBit,Ne,ok]
  exact check_iff _ _ (basis q d).spec (initial q d)

end ThreeBody.EndpointDiscovery.Restricted
