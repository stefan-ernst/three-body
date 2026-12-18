module
public import ThreeBody.BlockState

/-! TB-70. Compile one Taylor column from the shared trace. A split
allocates exactly one immutable row at its own height. At a hit the
entrance row already contains all the weights on earlier splits. -/
@[expose] public section
namespace ThreeBody.BlockLearn
open BlockArc BlockCheck
variable {b : ℕ} {L : Type}

def countAt : (n : ℕ) → Book b L n → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,(t,s),k => if n = k then t.used else countAt n s k

namespace Setup
variable {c : Setup}

abbrev cap (c : Setup) := c.b*c.b + c.a*c.b + 1
abbrev Graph (c : Setup) := ℕ → ℕ → Bool → Row c.cap
abbrev Output (c : Setup) := Fin (c.D+1) × Coord

def value (o : c.Output) (z : c.Label) (w : List Bool) := z (w,some o.1,o.2)

def enter (o : c.Output) : ℕ → Tree c.Label → Row c.cap
  | 0,t => Pi.single 0 (value o t.out [])
  | _+1,.stop _ _ edges => fun i => edges i.val
  | _+1,.fork _ _ id _ _ => fun i => if id = i.val then 1 else 0

def bank (o : c.Output) : ℕ → Tree c.Label → c.Graph
  | 0,_ | _+1,.stop .. => 0
  | n+1,.fork _ _ id l r => fun k j =>
      if n = k then
        if id = j then fun b => enter o n (if b then r else l) else 0
      else bank o n l k j + bank o n r k j

/-- At any given height, two successive calls write disjoint intervals
of the bank. The frame statement includes calls with no splits. -/
theorem frame (o : c.Output) (q : Query) (n : ℕ) (s : Book c.b c.Label n) (x : Start)
    (k : ℕ) (hk : k < n) :
    let result := (c.program q).run n s x
    countAt n s k ≤ countAt n result.2 k ∧
      ∀ i, (i < countAt n s k ∨ countAt n result.2 k ≤ i) → bank o n result.1 k i = 0 := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    obtain ⟨t,s⟩ := s
    dsimp only
    rw [Plan.run]
    dsimp only
    cases pick (t.solve ((c.program q).row x)) with
    | none => exact ⟨le_rfl,fun _ _ => rfl⟩
    | some j =>
      by_cases h : n = k
      · subst k
        simp only [countAt,bank,ite_true,Table.replace]
        exact ⟨Nat.le_succ _,fun i hi => ite_eq_right (by omega)⟩
      · have lt : k < n := by omega
        let l := (c.program q).run n s x
        obtain ⟨ml,hl⟩ := ih s x lt
        obtain ⟨mr,hr⟩ := ih l.2 ((c.program q).middle l.1.out) lt
        simp only [countAt,bank,ite_eq_right h]
        refine ⟨ml.trans mr,fun i hi => ?_⟩
        rw [hl i (hi.imp_right (mr.trans ·)),hr i (hi.imp_left (·.trans_le ml)),add_zero]

def dot {w : ℕ} (x y : Row w) := ∑ j, x j * y j

def read (G : c.Graph) : List Bool → Row c.cap
  | [] => fun _ => 1
  | b::w => fun i => dot (G w.length i.val b) (read G w)

def Tracks (o : c.Output) (G : c.Graph) (n : ℕ) (t : Table c.b c.Label) :=
  t.Valid c.a ∧ ∀ j, match t.stamp j with
    | none => ∀ w : List Bool, w.length = n → value o (t.saved j) w = 0
    | some i => ∃ r : Fin c.cap, r.val = i ∧
      ∀ w : List Bool, w.length = n → read G w r = value o (t.saved j) w

def Writes (o : c.Output) (G : c.Graph) (n : ℕ)
    (s : Book c.b c.Label n) (out : Tree c.Label × Book c.b c.Label n) :=
  ∀ k < n, ∀ i, countAt n s k ≤ i → i < countAt n out.2 k →
    G k i = bank o n out.1 k i

theorem hit_value (o : c.Output) (q : Query) (G : c.Graph) {n : ℕ} {t : Table c.b c.Label}
    (ok : Tracks o G n t) (v : Row c.b) (w : List Bool) (hw : w.length = n) :
    dot (fun i : Fin c.cap => (c.program q).edges t v i.val) (read G w) =
      value o ((c.program q).blend t v) w := by
  simp only [dot,Plan.edges,Finset.sum_mul,Plan.blend,BlockTrain.Net.tabulate_eq,
    program,cache_eq,value,interpolate,Option.isNone_some,Bool.false_eq_true,ite_false]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hj := ok.2 j
  cases e : t.stamp j with
  | none =>
    rw [e] at hj
    have z := hj w hw
    simp [value] at z
    simp [z]
  | some id =>
    rw [e] at hj
    obtain ⟨r,rfl,er⟩ := hj
    simp only [Option.some.injEq,Fin.val_inj,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,er w hw,value]

theorem compile (o : c.Output) (q : Query) (G : c.Graph) (n : ℕ) (s : Book c.b c.Label n)
    (x : Start) (ok : All (Tracks o G) n s)
    (write : Writes o G n s ((c.program q).run n s x)) :
    let result := (c.program q).run n s x
    All (Tracks o G) n result.2 ∧
      ∀ w : List Bool, w.length = n → dot (enter o n result.1) (read G w) = value o result.1.out w := by
  induction n generalizing x with
  | zero =>
    refine ⟨ok,fun w hw => ?_⟩
    obtain rfl := List.length_eq_zero_iff.mp hw
    simp [dot,enter,Pi.single_apply,read]
  | succ n ih =>
    obtain ⟨t,s⟩ := s
    rw [All] at ok
    dsimp only
    rw [Plan.run] at write ⊢
    dsimp only at write ⊢
    cases e : pick (t.solve ((c.program q).row x)) with
    | none => exact ⟨ok,hit_value o q G ok.1 _⟩
    | some j =>
      rw [e] at write
      let p := c.program q
      let l := p.run n s x
      let y := p.middle l.1.out
      let r := p.run n l.2 y
      have wl : Writes o G n s l := by
        intro k hk i lo hi
        have m := frame o q n l.2 y k hk
        have z : bank o n r.1 k i = 0 := m.2 i (.inl hi)
        have ne : n ≠ k := by omega
        have w := write k (by omega) i
        simp only [countAt,bank,ite_eq_right ne] at w
        exact (w lo (hi.trans_le m.1)).trans (congrArg (bank o n l.1 k i + ·) z |>.trans (add_zero _))
      obtain ⟨ol,hl⟩ := ih s x ok.2 wl
      have wr : Writes o G n l.2 r := by
        intro k hk i lo hi
        have m := frame o q n s x k hk
        have z := m.2 i (.inr lo)
        have ne : n ≠ k := by omega
        have w := write k (by omega) i
        simp only [countAt,bank,ite_eq_right ne] at w
        exact (w (m.1.trans lo) hi).trans (by rw [z,zero_add])
      obtain ⟨or',hr⟩ := ih l.2 y ol wr
      let id : Fin c.cap := ⟨t.used,Nat.lt_succ_of_le (Table.limit ok.1.1)⟩
      have root : G n t.used = fun b => enter o n (if b then r.1 else l.1) := by
        have w := write n (by omega) t.used
        simp only [countAt,ite_true,Table.replace,bank] at w
        exact w le_rfl (Nat.lt_succ_self _)
      have atRoot (w : List Bool) (hw : w.length = n+1) :
          read G w id = value o (p.join l.1.out r.1.out) w := by
        cases w with
        | nil => simp at hw
        | cons b w =>
          have len := Nat.succ.inj hw
          simp only [read,len,show id.val = t.used from rfl,root]
          cases b
          · exact hl _ len
          · exact hr _ len
      refine ⟨⟨⟨Table.valid_replace _ ok.1.1 (bounded _) e _,?_⟩,or'⟩,?_⟩
      · intro a
        by_cases ha : a = j
        · subst a
          simp only [Table.replace,Function.update_self]
          exact ⟨id,rfl,atRoot⟩
        · simp only [Table.replace,Function.update_of_ne ha]
          exact ok.1.2 a
      · intro w hw
        have eq (i : Fin c.cap) : t.used = i.val ↔ id = i :=
          (show id.val = i.val ↔ id = i from Fin.val_inj)
        simp only [enter,dot,eq,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq,Finset.mem_univ,
          ite_true]
        exact atRoot w hw

theorem read_build (o : c.Output) (q : Query) (x : Start) (w : List Bool) (hw : w.length = c.n) :
    let t := c.build q x
    dot (enter o c.n t) (read (bank o c.n t) w) = value o t.out w := by
  let G := bank o c.n (c.build q x)
  have init (k : ℕ) : Tracks o G (k+1) (Table.initial c.a (c.program q).zero) :=
    ⟨Table.start .., fun _ _ _ => rfl⟩
  exact (compile o q G c.n _ x (all_fresh _ _ _ init _) (fun _ _ _ _ _ => rfl)).2 w hw

end Setup
end ThreeBody.BlockLearn
