module
public import ThreeBody.BlockCacheRun
public import ThreeBody.BlockBankRun
public import ThreeBody.BlockDispatch

/-! TB-70. Call frames. No future labels are encoded. Waiting
frames are suffixes, preserved by every local prefix program. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Visit
open Wire Scope Cache BlockArc BlockTrain

abbrev In := ℕ × Trial.Data × ℕ × Start × List Store
abbrev Out := Start × Graph.Part × List Store
def arg := unary.pair (Trial.data.pair (unary.pair (state.pair store.list)))
def ret := state.pair (Graph.part.pair store.list)
theorem s0 : Scan (state.pair store.list) := state_scan.pair ss.list
theorem s1 : Scan (unary.pair (state.pair store.list)) := Scan.unary.pair s0
theorem s2 : Scan (Trial.data.pair (unary.pair (state.pair store.list))) := Trial.scan.pair s1
theorem si : Scan arg := Scan.unary.pair s2
theorem so : Scan ret := state_scan.pair (Graph.ps.pair ss.list)

structure Seed where
  x : Trial.Data
  k : Fin (x.1.1.D+1)
  z : Start
  dy : x.1.1.Dyadic z

namespace Seed
abbrev c (a : Seed) := a.x.1.1
abbrev plan (a : Seed) := a.c.program a.x.2
abbrev Label (a : Seed) := a.c.Label
def input (a : Seed) (n : ℕ) (l : List Store) : In := (n,a.x,a.k.val,a.z,l)
def answer (a : Seed) (i : Coord) (n : ℕ) (z : Tree a.Label) (l : List Store) : Out :=
  (endAt (c := a.c) z.out,Graph.encode (c := a.c) (a.k,i) n z,l)
def after (a : Seed) (z : Tree a.Label) : Seed where
  x := a.x
  k := a.k
  z := a.plan.middle z.out
  dy := by
    intro i; rw [Plan.middle,Net.tabulate_eq]
    exact (Grid.chop_den _ _).trans (Nat.pow_dvd_pow 2 (Nat.le_succ a.c.D))
end Seed

structure NodeOf (F : Seed → Type) where
  a : Seed
  n : ℕ
  t : F a
  l : List Store

abbrev Node := NodeOf (fun a => Dict a.c)

namespace Node
def top (u : Node) := encode (c := u.a.c) u.t
def input (u : Node) := u.a.input (u.n+1) (u.top::u.l)
def child (u : Node) := u.a.input u.n u.l
def row (u : Node) := u.a.plan.row u.a.z
def weights (u : Node) := u.t.solve u.row
def hit (u : Node) (i : Coord) := u.a.answer i (u.n+1)
  (.stop u.a.z (u.a.plan.blend u.t u.row) (u.a.plan.edges u.t u.row)) (u.top::u.l)
def branch {ι : Type} (n : ι → ℕ) (y z : ι → Tape) (u : ι) : Tape :=
  if 0 < n u then y u else z u
def pivotTag (u : Node) := chosen u.weights
def down (i : Coord) := branch pivotTag
  (fun u => true::(arg.put u.child ++ arg.put u.input)) (fun u => false::ret.put (u.hit i))
end Node

variable {ι : Type} {s : Scope ι} {a : ι → Seed} {n : ι → ℕ} {l : ι → List Store}
def Ready (s : Scope ι) (a : ι → Seed) (n : ι → ℕ) (l : ι → List Store) :=
  s.Has arg (fun i => (a i).input (n i) (l i))

namespace Ready
theorem count (h : Ready s a n l) : s.Has unary n := Has.head Scan.unary s2 h
theorem data (h : Ready s a n l) : s.Has Trial.data (fun i => (a i).x) :=
  (Has.tail Scan.unary h).head Trial.scan s1
theorem key (h : Ready s a n l) : s.Has unary (fun i => (a i).k.val) :=
  ((Has.tail Scan.unary h).tail Trial.scan).head Scan.unary s0
theorem start (h : Ready s a n l) : s.Has state (fun i => (a i).z) :=
  (((Has.tail Scan.unary h).tail Trial.scan).tail Scan.unary).head state_scan ss.list
theorem book (h : Ready s a n l) : s.Has store.list l :=
  (((Has.tail Scan.unary h).tail Trial.scan).tail Scan.unary).tail state_scan
end Ready

variable {u : ι → Node}
def At (s : Scope ι) (u : ι → Node) := s.Has arg (fun i => (u i).input)
namespace At
theorem ready (h : At s u) : Ready s (fun i => (u i).a) (fun i => (u i).n+1)
    (fun i => (u i).top::(u i).l) := h
theorem stored (h : At s u) :
    Stored s (fun i => (u i).a.x) (fun i => (u i).t) :=
  (h.ready.book.map (Fast.head ss default)).congr fun i => by simp only [List.headD_cons,Node.top]
theorem row (h : At s u) : s.Has Dense.vec (fun i => List.ofFn (u i).row) :=
  h.ready.data.row h.ready.start (fun _ => Seed.dy _)
theorem choice (h : At s u) : s.Has unary (fun i => chosen (u i).weights) :=
  Has.getChoice h.ready.data.width (h.stored.weights h.row)
theorem left (h : At s u) : s.Has arg (fun i => (u i).child) := by
  have a := h.ready
  exact (a.count.map Fast.pred).pair (a.data.pair (a.key.pair
    (a.start.pair (a.book.map (Fast.tail ss)))))
end At

variable {z : ∀ i, Tree (a i).Label} {r : Coord}
def Done (s : Scope ι) (a : ι → Seed) (r : Coord) (n : ι → ℕ)
    (z : ∀ i, Tree (a i).Label) (l : ι → List Store) :=
  s.Has ret (fun i => (a i).answer r (n i) (z i) (l i))
namespace Done
theorem endpt (h : Done s a r n z l) :
    s.Has state (fun i => endAt (c := (a i).c) (z i).out) :=
  (Has.head state_scan (Graph.ps.pair ss.list) h).congr fun _ => by simp only [Seed.answer]
theorem part (h : Done s a r n z l) :
    s.Has Graph.part (fun i => Graph.encode (c := (a i).c) ((a i).k,r) (n i) (z i)) :=
  ((Has.tail state_scan h).head Graph.ps ss.list).congr fun _ => by simp only [Seed.answer]
theorem book (h : Done s a r n z l) : s.Has store.list l :=
  (Has.tail state_scan h).tail Graph.ps
theorem middle (h : Done s a r n z l) (d : s.Has Trial.data (fun i => (a i).x)) :
    s.Has state (fun i => (a i).plan.middle (z i).out) := by
  apply Has.index number
  intro j
  refine ((d.map Trial.degree).apply₂ (h.endpt.coord j) Fraction.chopped).congr ?_
  intro i; rw [Plan.middle,Net.tabulate_eq]; rfl
end Done
end ThreeBody.BlockLearn.Binary.Visit
