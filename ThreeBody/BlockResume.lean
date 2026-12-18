module
public import ThreeBody.BlockFrame

/-! TB-70. The second child receives the book returned by the first,
and its rounded endpoint. Replace only the parent's own pivot row. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Visit
open Wire Scope Cache BlockArc

structure Half where
  u : Node
  child : Tree u.a.Label
  rest : List Store

def Half.out (f : Half) (r : Coord) := f.u.a.answer r f.u.n f.child f.rest
def Half.right (f : Half) := (f.u.a.after f.child).input f.u.n f.rest
def Half.word (f : Half) (r : Coord) := ret.put (f.out r) ++ arg.put f.u.input
def paused (r : Coord) : Scope Half := ⟨_,ret.pair arg,so.pair si,fun f => (f.out r,f.u.input)⟩
theorem between (r : Coord) : Pass (fun f => Half.word f r)
    (fun f => arg.put f.right ++ f.word r) := by
  have h : At (paused r) Half.u := (paused r).start.map (Fast.snd so arg)
  have a := h.ready
  have g : Done (paused r) (fun f => f.u.a) r (fun f => f.u.n) Half.child Half.rest :=
    ((paused r).start.map (Fast.fst so si)).congr fun f => by simp only [paused,Half.out]
  have b := g.middle a.data
  have y : (paused r).Has arg Half.right :=
    (a.count.map Fast.pred).pair (a.data.pair (a.key.pair (b.pair g.book)))
  apply Pass.congr (y.pair (paused r).start)
  · intro f; simp only [Scope.word,paused,Trial.put_pair,Half.word]
  · intro f; simp only [paused,Trial.put_pair,Half.word]

structure BackOf (J : Half → Type) (P : ∀ f, J f → Prop) where
  f : Half
  tree : Tree f.u.a.Label
  tail : List Store
  j : J f
  choice : P f j

abbrev Back := BackOf (fun f => Fin f.u.a.c.b) (fun f j => pick f.u.weights = some j)

namespace Back
def out (p : Back) (r : Coord) := p.f.u.a.answer r p.f.u.n p.tree p.tail
def label (p : Back) := p.f.u.a.plan.join p.f.child.out p.tree.out
def treeAt (p : Back) : Tree p.f.u.a.Label :=
  .fork p.f.u.a.z p.label p.f.u.t.used p.f.child p.tree
def updated (p : Back) :=
  encode (c := p.f.u.a.c) (p.f.u.t.replace p.f.u.row p.j p.label)
def result (p : Back) (r : Coord) :=
  p.f.u.a.answer r (p.f.u.n+1) p.treeAt (p.updated::p.tail)
def src (r : Coord) : Scope Back :=
  ⟨_,ret.pair (ret.pair arg),so.pair (so.pair si),fun p => (p.out r,p.f.out r,p.f.u.input)⟩
theorem parent (r : Coord) : At (src r) (fun p => p.f.u) :=
  ((src r).start.map (Fast.snd so (ret.pair arg))).map (Fast.snd so arg)
theorem left (r : Coord) : Done (src r) (fun p => p.f.u.a) r (fun p => p.f.u.n)
    (fun p => p.f.child) (fun p => p.f.rest) :=
  (((src r).start.map (Fast.snd so (ret.pair arg))).map (Fast.fst so si)).congr
    fun p => by simp only [src,Half.out]
theorem right (r : Coord) : Done (src r) (fun p => p.f.u.a) r (fun p => p.f.u.n)
    (fun p => p.tree) (fun p => p.tail) :=
  ((src r).start.map (Fast.fst so (so.pair si))).congr fun p => by simp only [src,out]

theorem joined (p : Back) :
    endAt (c := p.f.u.a.c) p.label = endAt (c := p.f.u.a.c) p.tree.out := by
  funext i
  simp only [label,endAt,Seed.plan,Setup.program,Setup.join,List.headD_nil,List.tail_nil,↓reduceIte]

theorem index (r : Coord) : (src r).Has unary (fun p => p.j.val) := by
  refine ((parent r).choice.map Fast.pred).congr ?_
  intro p; rw [chosen,p.choice]; rfl

theorem changeRow (r : Coord) : (src r).Has store updated := by
  have a := parent r
  have b : (src r).Has state (fun p => endAt (c := p.f.u.a.c) p.label) := by
    refine (right r).endpt.congr ?_
    intro p; exact (joined p).symm
  have h := a.stored.replace a.ready.data a.row (j := fun p => p.j) (l := label) (index r) b
  unfold Stored at h
  exact h.congr fun p => by simp only [updated,Seed.c]

theorem graph (r : Coord) : (src r).Has Graph.part (fun p =>
    Graph.encode (c := p.f.u.a.c) (p.f.u.a.k,r) (p.f.u.n+1) p.treeAt) := by
  have h := parent r
  have w := h.ready.data.cap
  have id := h.stored.used
  have v := Graph.unit w id ((src r).constant rat 1)
  have a := (left r).part
  have b := (right r).part
  have l := a.head Dense.vs Dense.panelScan.list
  have t := b.head Dense.vs Dense.panelScan.list
  have m := Graph.new w id l t
  have z := (a.tail Dense.vs).apply₂ (b.tail Dense.vs)
    (Fast.zipWith Dense.panelScan Dense.panelScan Dense.panelScan Graph.plus_fast)
  have e := z.apply₂ (m.singleton Dense.panelScan) (Fast.joinList Dense.panelScan)
  refine (v.pair e).congr ?_
  intro p
  exact Prod.ext rfl (Graph.fork (c := p.f.u.a.c) (p.f.u.a.k,r) p.f.u.n p.f.u.t.used
    p.f.u.a.z p.label p.f.child p.tree).symm
end Back

theorem back (r : Coord) : Pass (fun p => ret.put (Back.out p r) ++ p.f.word r)
    (fun p => ret.put (p.result r)) := by
  have b := (Back.changeRow r).apply₂ (Back.right r).book (Fast.cons ss)
  have z := (Back.right r).endpt.pair ((Back.graph r).pair b)
  apply Pass.congr z
  · intro p; simp only [Scope.word,Back.src,Trial.put_pair,Half.word]
  · intro p; simp only [Back.result,Seed.answer,Back.treeAt,Tree.out,Back.joined,ret]
end ThreeBody.BlockLearn.Binary.Visit
