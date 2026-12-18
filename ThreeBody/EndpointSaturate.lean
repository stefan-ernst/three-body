module

public import ThreeBody.EndpointRules
import Mathlib.Data.List.ProdSigma

/-! Saturate all levels jointly, without a sample, an answer or
any hidden table. Every insertion is forced in every solution. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Patterns
open BlockArc BlockCheck Storage Signs EndpointDomain
open Request (Solver)

def Plan.keys (c : Plan) : List Key := List.range (c.m+1) ×ˢ [false,true]

theorem Plan.key_count (c : Plan) : c.keys.length = 2*(c.m+1) := by
  simp [Plan.keys,List.length_product,mul_comm]

@[simp] theorem key_iff (c : Plan) (k : Key) : k ∈ c.keys ↔ k.1 ≤ c.m := by
  obtain ⟨j,b⟩ := k
  cases b <;> simp [Plan.keys]

def Plan.find (c : Plan) (q : Query) (o : Solver) (s : Book) :=
  c.keys.find? fun k => askBit o (gap q (c.data s 0) k)

def learn (c : Plan) (q : Query) (o : Solver) : ℕ → Book → Book
  | 0,s => s
  | n+1,s =>
    match c.find q o s with
    | none => s
    | some k =>
      let r := extract o 0 (slot k) c.signs (gap q (c.data s 0) k)
      learn c q o n ((k,r)::s)

def possible (c : Plan) := c.keys.toFinset ×ˢ realized c.signs

def budget (c : Plan) := 2*(c.m+1)*(realized c.signs).card

theorem universe_bound (c : Plan) : (possible c).card ≤ budget c := by
  rw [possible,Finset.card_product,budget]
  apply Nat.mul_le_mul_right
  exact (List.toFinset_card_le c.keys).trans_eq c.key_count

structure Good (c : Plan) (q : Query) (s : Book) : Prop where
  unique : s.Nodup
  real : ∀ t ∈ s, t ∈ possible c
  forced : ∀ e, Fits c e → Pass q e → ∀ k r, (k,r) ∈ s →
    ∃ x y, r = pattern c.signs x y ∧ EndpointRelation.holds (field e k) x y

variable {c : Plan} {q : Query} {s : Book} {o : Solver}

theorem Good.bound (h : Good c q s) : s.length ≤ budget c := by
  classical
  rw [← List.toFinset_card_of_nodup h.unique]
  exact (Finset.card_le_card (show s.toFinset ⊆ possible c from
    fun t ht => h.real t (List.mem_toFinset.mp ht))).trans (universe_bound c)

theorem Good.fits (h : Good c q s) (a : Answer) : Fits c (c.data s a) := by
  classical
  refine ⟨depth ..,rfl,rfl,fun k le => ?_⟩
  rw [lookup c s a k le]
  intro r hr p hp
  have mem := (Finset.mem_product.mp (h.real _ ((row_iff ..).mp hr))).2
  obtain ⟨x,y,e⟩ := (Finset.mem_filter.mp mem).2
  change r = _ at e
  rw [e] at hp
  exact ((in_pattern ..).mp hp).1

theorem Good.least (h : Good c q s) (a : Answer) {e : Data}
    (fit : Fits c e) (ok : Pass q e) : Below (c.data s a) e := by
  have sub (k : Key) (le : k.1 ≤ c.m) (u w : Z)
      (got : EndpointRelation.holds (field (c.data s a) k) u w) :
      EndpointRelation.holds (field e k) u w := by
    rw [lookup c s a k le] at got
    obtain ⟨r,hr,hrow⟩ := got
    obtain ⟨x,y,eq,yes⟩ := h.forced e fit ok k r ((row_iff ..).mp hr)
    rw [eq] at hrow
    exact transfer (fit.2.2.2 k le) yes hrow
  constructor
  · intro j le x hx
    rw [depth] at le
    exact ⟨hx.1,sub (j,false) le x x hx.2⟩
  · intro j le x y hy
    rw [depth] at le
    exact ⟨hy.1,sub (j,true) le x y hy.2⟩

theorem Good.insert (h : Good c q s) {k : Key} (le : k.1 ≤ c.m)
    {v : Point} (miss : meaning v (gap q (c.data s 0) k)) :
    Good c q ((k,pattern c.signs (v 0) (v (slot k)))::s) := by
  obtain ⟨req,no⟩ := miss
  refine ⟨List.nodup_cons.mpr ⟨?_,h.unique⟩,?_,?_⟩
  · intro mem
    apply no
    rw [table_iff,lookup _ _ _ k le]
    exact ⟨_,(row_iff ..).mpr mem,fun p hp => ((in_pattern ..).mp hp).2⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | old
    · exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr ((key_iff ..).mpr le),mem_realized ..⟩
    · exact h.real t old
  · intro e fit ok j r hr
    rcases List.mem_cons.mp hr with eq | old
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨_,_,rfl,Patterns.forced (h.least 0 fit ok) ((depth ..).trans fit.1.symm)
        fit.2.1.symm fit.2.2.1.symm ok j (by simpa using le) v req⟩
    · exact h.forced e fit ok j r old

theorem saturation (ok : Answers o) (h : Good c q s) (n : ℕ) :
    let t := learn c q o n s
    Good c q t ∧ (Closed q (c.data t 0) ∨ s.length + n ≤ t.length) := by
  induction n generalizing s with
  | zero => exact ⟨h,Or.inr le_rfl⟩
  | succ n ih =>
    rw [learn]
    cases e : c.find q o s with
    | none =>
      refine ⟨h,Or.inl ?_⟩
      intro k le sat
      rw [depth] at le
      exact List.find?_eq_none.mp e k ((key_iff ..).mpr le) ((ok _).mpr sat)
    | some k =>
      have le := (key_iff ..).mp (List.mem_of_find?_eq_some e)
      have bit := List.find?_some e
      have hit : Sat (gap q (c.data s 0) k) := (ok _).mp bit
      obtain ⟨v,miss,eq⟩ := extract_spec ok 0 (slot k) c.signs hit
      simp only [eq]
      simpa only [List.length_cons,Nat.add_right_comm s.length 1 n,Nat.add_assoc]
        using ih (h.insert le miss)

def tables (c : Plan) (q : Query) (o : Solver) (fuel : ℕ) := learn c q o fuel []

theorem complete (ok : Answers o) {fuel : ℕ} (enough : budget c < fuel) :
    let s := tables c q o fuel
    Good c q s ∧ ∀ e, Fits c e → Pass q e → Pass q (c.data s e.answer) := by
  have init : Good c q [] := ⟨.nil,by simp,by simp⟩
  obtain ⟨g,stop⟩ := saturation ok init fuel
  have cl := stop.resolve_right (by simpa using (not_le.mpr (g.bound.trans_lt enough)))
  intro s
  refine ⟨g,fun e fit pass => ?_⟩
  have closed : Closed q (c.data s e.answer) := cl
  exact closed.pass (g.least _ fit pass) ((depth ..).trans fit.1.symm) fit.2.1.symm rfl pass

end ThreeBody.EndpointDiscovery.Patterns
