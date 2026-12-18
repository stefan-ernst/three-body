module
public import ThreeBody.BlockVisitSize
public import ThreeBody.BlockDescent
public import ThreeBody.BlockResume

/-! TB-70. On the exact adaptive path, local routines need only the
current frame and at most two child answers. The rest of the stack is
preserved by `Flow.execute`. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Visit
open Wire Cache BlockArc Polynomial

structure Routines (r : Coord) (a b c : Code) (p : ℕ[X]) : Prop where
  enter : ∀ i, Acts a (arg.put (request i)) (action r i) (p.eval (arg.len (request i)))
  turn : ∀ f : Half, Acts b (f.word r) (arg.put f.right ++ f.word r) (p.eval (f.word r).length)
  exit : ∀ v : Back, Acts c (ret.put (v.out r) ++ v.f.word r) (ret.put (v.result r))
    (p.eval (ret.put (v.out r) ++ v.f.word r).length)

theorem routines (r : Coord) : ∃ a b c p, Routines r a b c p := by
  obtain ⟨a,p,h⟩ := descend r
  obtain ⟨b,q,k⟩ := between r
  obtain ⟨c,t,g⟩ := back r
  refine ⟨a,b,c,p+q+t,fun i => (h i).2.mono ?_,fun f => (k f).2.mono ?_,
    fun v => (g v).2.mono ?_⟩ <;> simp only [eval_add,Wire.len] <;> omega

variable {r : Coord} {a b c : Code} {p : ℕ[X]}
theorem Seed.arg_limit (u : Seed) (L : ℕ) : u.argLen L ≤ limit u.x L := by
  simp only [argLen,limit,c,M]
  exact (Nat.le_add_left ..).trans (Nat.le_add_left ..)

theorem Seed.turn_limit (u : Seed) (L : ℕ) : u.retLen + u.argLen L ≤ limit u.x L := by
  simp only [argLen,retLen,limit,c,M]
  exact Nat.le_add_left ..

theorem Routines.walk (run : Routines r a b c p) (u : Seed) (n : ℕ) (s : Records u.c n)
    (hn : n ≤ u.c.n) (ok : Fit u.c u.M n s) {L : ℕ} (large : middleSize u.c u.M ≤ L)
    (start : state.len u.z ≤ L) :
    Flow a b c (p.eval (limit u.x L)) (u.send n s) (u.receive r n s) (u.calls n s) := by
  induction n generalizing u with
  | zero =>
    have e := (run.enter (.inl u)).mono (Engine.monotone p
      ((u.send_bound hn ok start).trans (u.arg_limit L)))
    simp only [request,action,Sum.elim_inl,base,leaf] at e
    simp only [Seed.send,Seed.receive,Seed.calls,Plan.run,Tree.calls,books]
    apply Flow.stop
    dsimp only [Seed.Label] at e
    exact e
  | succ n ih =>
    obtain ⟨t,s⟩ := s
    let node : Node := ⟨u,n,t,books (c := u.c) n s⟩
    have w : arg.len node.input ≤ u.argLen L := by
      simpa only [Wire.len,node,Node.input,Node.top,Seed.send,books] using u.send_bound hn ok start
    have enter := run.enter (.inr node)
    simp only [request,action,Sum.elim_inr] at enter
    have e := enter.mono (Engine.monotone p (w.trans (u.arg_limit L)))
    simp only [Seed.receive,Seed.calls,Plan.run]
    cases eq : pick (t.solve (u.plan.row u.z)) with
    | none =>
      have z : chosen node.weights = 0 := by
        simp only [chosen,Node.weights,node,Node.row,eq]; rfl
      simp only [Node.down,Node.branch,Node.pivotTag,z,ite_eq_right (lt_irrefl 0)] at e
      simp only [Node.hit,Node.input,Node.top,Node.row,node] at e
      dsimp only [Seed.Label] at e
      simp only [Seed.send,books,Tree.calls]
      exact Flow.stop e
    | some j =>
      have z : 0 < node.pivotTag := by
        simp only [Node.pivotTag,chosen,Node.weights,node,Node.row,eq]; exact Nat.succ_pos _
      simp only [Node.down,Node.branch,ite_eq_left z] at e
      have le := (Nat.le_succ n).trans hn
      let l := u.plan.run n s u.z
      let v := u.after l.1
      let y := v.plan.run n l.2 v.z
      let f : Half := ⟨node,l.1,books (c := u.c) n l.2⟩
      let g : Back := ⟨f,y.1,books (c := u.c) n y.2,j,eq⟩
      have hl := ih u s le ok.tail large start
      have fit := (Fit.run u n s ok.tail).2
      have hr := ih v l.2 le fit large ((u.after_bound le ok.tail).trans large)
      have size : (f.word r).length ≤ u.retLen + u.argLen L := by
        rw [Half.word,List.length_append]
        have bnd := u.receive_bound r le ok.tail
        dsimp only [Half.out,f,node,Seed.receive,l,Wire.len] at w bnd ⊢
        exact Nat.add_le_add bnd w
      have full : (ret.put (g.out r) ++ f.word r).length ≤ limit u.x L := by
        rw [List.length_append]
        have bnd := v.receive_bound r le fit
        dsimp only [Back.out,g,f,node,y,v,Seed.receive,Seed.after,Seed.retLen,Seed.argLen,limit,
          Seed.c,Seed.M,Seed.plan,Seed.Label,Seed.answer,l] at bnd size ⊢
        exact Nat.add_le_add bnd size
      have turn := (run.turn f).mono (Engine.monotone p (size.trans (u.turn_limit L)))
      have last := (run.exit g).mono (Engine.monotone p full)
      dsimp only [Back.out,Back.result,Back.treeAt,Back.updated,Back.label,Half.word,Half.out,
        Half.right,Node.input,Node.top,Node.child,Node.row,Seed.send,Seed.receive,Seed.calls,
        g,f,node,y,v,Seed.after,l,Seed.plan,Seed.c,Seed.Label,Tree.calls,books,Seed.answer,
        Seed.input] at e hl turn hr last ⊢
      exact Flow.fork e hl turn hr last
end ThreeBody.BlockLearn.Binary.Visit
