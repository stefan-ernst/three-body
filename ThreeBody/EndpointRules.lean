module

public import ThreeBody.EndpointPatterns

/-! Positive closure rules for the actual signed endpoint verifier.
Room and output are downward closed; they are checked at the end. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Patterns
open BlockArc BlockCheck Storage Signs EndpointDomain
open EndpointRelation (Form holds start)

abbrev Key := ℕ × Bool
abbrev Book := List (Key × Row)

structure Plan where
  m : ℕ
  R : ℚ
  order : ℕ
  signs : Row

def rows (s : Book) (k : Key) : Form := (s.filter fun t => t.1 == k).map Prod.snd

@[simp] theorem row_iff (s : Book) (k : Key) (r : Row) :
    r ∈ rows s k ↔ (k,r) ∈ s := by simp [rows]

def Plan.data (c : Plan) (s : Book) (a : Answer) : Data :=
  ⟨c.R,c.order,(List.range (c.m+1)).map fun j => (rows s (j,false),rows s (j,true)),a⟩

@[simp] theorem depth (c : Plan) (s : Book) (a) : top (c.data s a) = c.m := by
  simp [top,Plan.data]

def field (d : Data) (k : Key) : Form :=
  let t := d.stages[k.1]?.getD ([],[])
  if k.2 then t.2 else t.1

theorem lookup (c : Plan) (s : Book) (a) (k : Key) (le : k.1 ≤ c.m) :
    field (c.data s a) k = rows s k := by
  obtain ⟨j,b⟩ := k
  change j ≤ c.m at le
  cases b <;> simp [field,Plan.data,le]

def Fits (c : Plan) (d : Data) :=
  top d = c.m ∧ d.R = c.R ∧ d.order = c.order ∧
    ∀ k : Key, k.1 ≤ c.m → Uses c.signs (field d k)

structure Below (d e : Data) : Prop where
  dom : ∀ j ≤ top d, ∀ x, domain d j x → domain e j x
  rel : ∀ j ≤ top d, ∀ x y, link d j x y → link e j x y

def slot (k : Key) : Slot := if k.2 then 1 else 0

/-- `false` requests a domain at slot 0; `true` requests a link
from 0 to 1. The third slot supplies the interior join. -/
def need (q : Query) (d : Data) (k : Key) : Formula :=
  if k.2 then
    if k.1 = 0 then (dom d 0 0).both ((graphTest 1).both (near q d))
    else (dom d k.1 0).both ((rel d (k.1-1) 0 2).both (rel d (k.1-1) 2 1))
  else if k.1 = top d then pin q
    else either (dom d (k.1+1) 0) ((dom d (k.1+1) 1).both (rel d k.1 1 0))

def gap (q : Query) (d : Data) (k : Key) :=
  (need q d k).both (table 0 (slot k) (field d k)).neg

def Closed (q : Query) (d : Data) := ∀ k : Key, k.1 ≤ top d → ¬ Sat (gap q d k)

variable {q : Query} {d e : Data}

theorem forced (below : Below d e) (ht : top d = top e) (hr : d.R = e.R)
    (ho : d.order = e.order) (ok : Pass q e) (k : Key) (le : k.1 ≤ top d)
    (v : Point) (h : meaning v (need q d k)) :
    holds (field e k) (v 0) (v (slot k)) := by
  obtain ⟨j,b⟩ := k
  change j ≤ top d at le
  cases b
  · change holds _ (v 0) (v 0)
    by_cases eq : j = top d
    · simp only [need,eq,Bool.false_eq_true,↓reduceIte,pin_iff v ok.apart] at h
      rw [h]
      rw [eq,ht]
      exact ok.launch.2
    · have lt : j < top d := lt_of_le_of_ne le eq
      simp only [need,eq,Bool.false_eq_true,↓reduceIte,either_iff,dom_iff,both_iff,rel_iff] at h
      rcases h with hx | ⟨hy,hyx⟩
      · exact (ok.nest j (lt.trans_eq ht) _ (below.dom _ lt _ hx)).2
      · exact (ok.middle j (lt.trans_eq ht) _ _ (below.dom _ lt _ hy)
          (below.rel j le _ _ hyx)).2
  · change holds _ (v 0) (v 1)
    cases j with
    | zero =>
      simp only [need,↓reduceIte,both_iff,dom_iff,graphTest_iff,near_iff] at h
      have stepEq : step q d = step q e := by rw [step,step,ht]
      unfold jet at h
      rw [stepEq,ho,hr] at h
      exact (ok.base _ _ (below.dom _ le _ h.1) h.2.1 h.2.2).2
    | succ j =>
      simp only [need,↓reduceIte,Nat.succ_ne_zero,Nat.add_sub_cancel,both_iff,
        dom_iff,rel_iff] at h
      have lt : j < top d := le
      exact (ok.double j (lt.trans_eq ht) _ _ _ (below.dom _ le _ h.1)
        (below.rel _ lt.le _ _ h.2.1) (below.rel _ lt.le _ _ h.2.2)).2

theorem Closed.conclude (cl : Closed q d) (k : Key) (le : k.1 ≤ top d) (v : Point)
    (h : meaning v (need q d k)) : holds (field d k) (v 0) (v (slot k)) := by
  by_contra no
  exact cl k le ⟨v,h,fun ht => no ((table_iff ..).mp ht)⟩

theorem Closed.of_bounds (cl : Closed q d) (gateOk : gate q d = true)
    (space : ∀ x, domain d 0 x → ‖x‖ + 1 ≤ (d.R:ℝ))
    (out : ∀ y, link d (top d) (start q) y →
      ∀ i, |y (.inl i) - (d.answer i : ℝ)| ≤ 1/(10*2^q.p)) : Pass q d := by
  obtain ⟨mass,apart,small⟩ := (gate_iff ..).mp gateOk
  refine { mass, apart, small, room := space, last := out
           launch := ?_, nest := ?_, middle := ?_, double := ?_, base := ?_ }
  · have h := (pin_iff ![start q,0,0] apart).mpr rfl
    refine ⟨(graphTest_iff ..).mp h.1,cl.conclude (top d,false) le_rfl ![start q,0,0] ?_⟩
    simp only [need,Bool.false_eq_true,↓reduceIte]
    exact h
  · intro j lt x hx
    refine ⟨hx.1,cl.conclude (j,false) lt.le ![x,0,0] ?_⟩
    simp only [need,Bool.false_eq_true,↓reduceIte,lt.ne,either_iff,dom_iff]
    exact Or.inl hx
  · intro j lt x y hx hy
    refine ⟨hy.1,cl.conclude (j,false) lt.le ![y,x,0] ?_⟩
    simp only [need,Bool.false_eq_true,↓reduceIte,lt.ne,either_iff,both_iff,dom_iff,rel_iff]
    exact Or.inr ⟨hx,hy⟩
  · intro j lt x y z hx hy hz
    refine ⟨hz.1,cl.conclude (j+1,true) lt ![x,z,y] ?_⟩
    simp only [need,↓reduceIte,Nat.succ_ne_zero,Nat.add_sub_cancel,both_iff,dom_iff,rel_iff]
    exact ⟨hx,hy,hz⟩
  · intro x y hx hy near
    refine ⟨hy,cl.conclude (0,true) (Nat.zero_le _) ![x,y,0] ?_⟩
    simp only [need,↓reduceIte,both_iff,dom_iff,graphTest_iff,near_iff]
    exact ⟨hx,hy,near⟩

theorem Closed.pass (cl : Closed q d) (below : Below d e) (ht : top d = top e)
    (hr : d.R = e.R) (ha : d.answer = e.answer) (ok : Pass q e) : Pass q d := by
  apply cl.of_bounds
  · exact (gate_iff ..).mpr ⟨ok.mass,ok.apart,by rw [hr,step,ht]; exact ok.small⟩
  · intro x hx
    rw [hr]
    exact ok.room x (below.dom _ (Nat.zero_le _) x hx)
  · intro y hy
    have h := below.rel _ le_rfl _ _ hy
    rw [ht] at h
    rw [ha]
    exact ok.last y h

end ThreeBody.EndpointDiscovery.Patterns
