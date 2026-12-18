module
public import ThreeBody.BlockFrame

/-! TB-70. Dispatch leaf, hit and first-child calls. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Visit
open Wire Scope Cache BlockArc

def base (a : Seed) := a.input 0 []
def leaf (r : Coord) (a : Seed) :=
  a.answer r 0 (.stop a.z (a.plan.leaf a.z) 0) []
def bottom : Scope Seed := ⟨_,arg,si,base⟩
def upper : Scope Node := ⟨_,arg,si,Node.input⟩

theorem low (r : Coord) : Pass (fun a => arg.put (base a)) (fun a => false::ret.put (leaf r a)) := by
  have h : Ready bottom id (fun _ => 0) (fun _ => []) := bottom.start
  have b := h.data.leaf h.start (fun a => a.dy) (k := Seed.k) h.key r
  have entry := Graph.unit h.data.cap (bottom.constant unary 0) (b.tail state_scan)
  have g := entry.pair (bottom.constant Dense.panel.list [])
  have y := (b.head state_scan Scan.rat).pair (g.pair (bottom.constant store.list []))
  have a : bottom.Has ret (leaf r) := by
    refine y.congr ?_
    intro i
    refine Prod.ext rfl (Prod.ext (Prod.ext ?_ rfl) rfl)
    dsimp only [leaf,Seed.answer,Graph.encode]
    apply congrArg List.ofFn
    funext j
    simp only [Setup.enter,Pi.single_apply,Setup.value,Tree.out,Fin.ext_iff,Fin.val_zero,eq_comm]
    rfl
  exact a.flag false

theorem hit (r : Coord) : upper.Has ret (Node.hit · r) := by
  have h : At upper id := upper.start
  have b := h.stored.blend h.ready.data h.row
  have e := h.stored.edges h.ready.data h.row
  have m := Graph.blank (C := fun i : Node => i.a.c) h.ready.count h.ready.data.cap
  refine (b.pair ((e.pair m).pair h.ready.book)).congr ?_
  intro i
  simp only [Node.hit,Seed.answer,Graph.encode,Setup.enter,Setup.bank,Tree.out,id]

theorem flag : upper.Has bit (fun i => decide (0 < Node.pivotTag i)) := by
  have h : At upper id := upper.start
  exact (h.choice.map Fast.positive).congr fun i => by simp only [id,Node.pivotTag]; rfl

theorem decidePass {ι : Type} {s : Scope ι} {n : ι → ℕ} {u v : ι → Tape}
    (test : s.Has bit (fun i => decide (0 < n i)))
    (y : Pass s.word u) (z : Pass s.word v) :
    Pass s.word (Node.branch n u v) := by
  unfold Node.branch
  apply Scope.dispatch test
  · refine (y.pull Subtype.val).congr (fun _ => rfl) ?_
    intro i
    rw [ite_eq_left (of_decide_eq_true i.property)]
  · refine (z.pull Subtype.val).congr (fun _ => rfl) ?_
    intro i
    rw [ite_eq_right (of_decide_eq_false i.property)]

theorem pushChild : Pass upper.word (fun i => true::(arg.put i.child ++ arg.put i.input)) := by
  have h : At upper id := upper.start
  refine ((h.left.pair upper.start).flag true).congr (fun _ => rfl) ?_
  intro i; simp only [Trial.put_pair,upper,id]

theorem high (r : Coord) : Pass (fun u => arg.put (Node.input u)) (Node.down r) := by
  have g := decidePass (s := upper) (n := Node.pivotTag)
    (u := fun u => true::(arg.put u.child ++ arg.put u.input))
    (v := fun u => false::ret.put (u.hit r)) flag pushChild ((hit r).flag false)
  exact g.congr (fun i => by simp only [Scope.word,upper]) (fun _ => rfl)

def request : Seed ⊕ Node → In := Sum.elim base Node.input
def action (r : Coord) := Sum.elim (fun a => false::ret.put (leaf r a)) (Node.down r)
theorem descend (r : Coord) : Pass (fun i => arg.put (request i)) (action r) := by
  have d := Fast.positive.comp (Fast.fst Scan.unary s2)
  have test := Fast.ite si d (Fast.const si bit false) (Fast.const si bit true)
  exact Scope.separate (a := base) (b := Node.input)
    (u := fun a => false::ret.put (leaf r a)) (v := Node.down r) si test (fun _ => rfl)
    (fun i => by simp [Node.input,Seed.input]) (low r) (high r)
end ThreeBody.BlockLearn.Binary.Visit
