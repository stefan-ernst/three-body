module
public import ThreeBody.BlockScope
public import ThreeBody.BlockSparse

/-! TB-70. Programs on the parsed candidate. The witnesses for
`Built` give actual lists of trains from the same input prefix. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Sites
open Wire BlockArc BlockColumns BlockTrain BlockCheck Tensor

abbrev Case := Query × Candidate
def fields (x : Case) : Info := ((x.2.r,x.2.δ,x.2.M,x.2.ε,x.2.B),x.2.answer)
def src : Scope Case := ⟨_,Trial.expanded,Trial.expandedScan,
  fun x => (Dense.unpack x.1 x.2,fields x)⟩
abbrev Spec := (x : Case) → Poly x.2.n
def Built (p : Spec) := ∃ f, src.Has series f ∧ ∀ x, Models (f x) (p x)

theorem frame : src.Has Dense.frame (fun x => Dense.unpack x.1 x.2) :=
  src.start.map (Fast.fst Trial.frameScan Report.infoScan)
theorem input : src.Has query Prod.fst :=
  frame.map (Fast.fst Scan.query (Snapshot.two.pair Dense.tablesScan))
theorem rest : src.Has (Budget.two.pair Dense.tables)
    (fun x => ((x.2.n,x.2.d),Dense.expandAll x.2.cores)) :=
  frame.map (Fast.snd Scan.query (Budget.two.pair Dense.tables))
theorem header : src.Has Budget.two (fun x => (x.2.n,x.2.d)) :=
  rest.map (Fast.fst Snapshot.two Dense.tablesScan)
theorem n : src.Has unary (fun x => x.2.n) := header.map (Fast.fst Scan.unary Scan.unary)
theorem rate : src.Has rat (fun x => x.2.rate) :=
  (header.map (Fast.snd Scan.unary unary)).map Fast.powTwo
theorem tables : src.Has Dense.tables (fun x => Dense.expandAll x.2.cores) :=
  rest.map (Fast.snd Snapshot.two Dense.tables)
theorem extra : src.Has Dense.extra (fun x => (Dense.expandAll x.2.cores).2) :=
  tables.map (Fast.snd Dense.stateScan Dense.extra)

theorem scalars : src.Has Budget.scalars (fun x => (fields x).1) := by
  have a := src.start.map (Fast.snd Trial.frameScan info)
  exact a.map (Fast.fst Report.scalarScan Report.answerScan)
theorem radius : src.Has rat (fun x => x.2.r) :=
  scalars.map (Fast.fst Scan.rat (Scan.rat.pair (Scan.rat.pair Fraction.scan)))
theorem last : src.Has (rat.pair Fraction.qq) (fun x => (x.2.M,x.2.ε,x.2.B)) :=
  (scalars.map (Fast.snd Scan.rat (rat.pair (rat.pair Fraction.qq)))).map
    (Fast.snd Scan.rat (rat.pair Fraction.qq))
theorem bound : src.Has rat (fun x => x.2.M) := last.map (Fast.fst Scan.rat Fraction.scan)
theorem epsilon : src.Has rat (fun x => x.2.ε) :=
  (last.map (Fast.snd Scan.rat Fraction.qq)).map Fraction.x
theorem defect : src.Has rat (fun x => x.2.B) :=
  (last.map (Fast.snd Scan.rat Fraction.qq)).map Fraction.y

namespace Built
variable {p q : Spec}
theorem Y (i : Coord) : Built (fun x => BlockColumns.line (x.2.cores.Y i)) := by
  have a := tables.map (Fast.fst Dense.stateScan Dense.extraScan)
  have b := a.map (Fast.atIndex Dense.ts number i)
  exact ⟨_,b.map line_fast,fun _ => line_eq _⟩

theorem A (i j : Coord) : Built (fun x => BlockColumns.line (x.2.cores.A i j)) := by
  have a := extra.map (Fast.fst (Fast.indexed_scan Dense.stateScan number)
    (Fast.indexed_scan (Fast.indexed_scan Dense.ks number) number))
  have b := (a.map (Fast.atIndex Dense.stateScan number i)).map (Fast.atIndex Dense.ts number j)
  exact ⟨_,b.map line_fast,fun _ => line_eq _⟩

theorem K (i j : Coord) : Built (fun x => BlockColumns.pair (x.2.cores.K i j)) := by
  have a := extra.map (Fast.snd (Fast.indexed_scan Dense.stateScan number)
    ((Dense.kernels.indexed number).indexed number))
  have b := (a.map (Fast.atIndex (Fast.indexed_scan Dense.ks number) number i)).map
    (Fast.atIndex Dense.ks number j)
  exact ⟨_,b.map pair_fast,fun _ => pair_eq _⟩

theorem single (e : Power) {r : Case → ℚ} (h : src.Has rat r) :
    Built (fun x => [(e,Net.single (r x))]) :=
  ⟨_,n.apply₂ h (atom_fast e),fun _ => .cons ⟨rfl,single_eq _⟩ .nil⟩
theorem const (r : ℚ) : Built (fun _ => Poly.const r) := single 0 (src.constant rat r)
theorem var (i : Coord) : Built (fun _ => Poly.varX i) :=
  single (0,0,Pi.single i 1) (src.constant rat 1)

theorem add (a : Built p) (b : Built q) : Built (fun x => p x ++ q x) := by
  obtain ⟨_,f,h⟩ := a; obtain ⟨_,g,k⟩ := b
  exact ⟨_,f.apply₂ g (Fast.joinList scanA),fun x => (h x).append (k x)⟩
theorem mul (a : Built p) (b : Built q) : Built (fun x => Poly.mul (p x) (q x)) := by
  obtain ⟨_,f,h⟩ := a; obtain ⟨_,g,k⟩ := b
  exact ⟨_,f.apply₂ g mul_fast,fun x => (h x).multiply (k x)⟩
theorem scale {r : Case → ℚ} (a : Built p) (h : src.Has rat r) :
    Built (fun x => Poly.scale (r x) (p x)) := (single 0 h).mul a
theorem sub (a : Built p) (b : Built q) : Built (fun x => Poly.sub (p x) (q x)) :=
  a.add (b.scale (src.constant rat (-1)))
theorem diag (a : Built p) : Built (fun x => Poly.diag (p x)) := by
  obtain ⟨_,f,h⟩ := a
  exact ⟨_,f.map diag_fast,fun x => (h x).diagonal⟩
theorem deriv (a : Built p) : Built (fun x => Poly.derivV (p x)) := by
  obtain ⟨_,f,h⟩ := a
  exact ⟨_,f.apply₂ n deriv_fast,fun x => (h x).derivative⟩
theorem boundary (a : Built p) (b : Bool) : Built (fun x => Poly.boundary (p x) b) := by
  obtain ⟨_,f,h⟩ := a
  exact ⟨_,f.apply₂ n (edge_fast b),fun x => (h x).boundary b⟩

theorem test {m : (x : Case) → Net x.2.n} {r : Case → ℚ} {v : Case → Train}
    (a : Built p) (h : src.Has train v) (k : ∀ x, Represents (v x) (m x))
    (b : src.Has rat r) : src.Checks (fun x => Poly.test (m x) (p x) (r x) = true) := by
  obtain ⟨_,f,g⟩ := a
  apply Scope.Checks.ofBool
  exact ((f.pair (h.pair b)).map test_fast).congr fun x => (g x).test_eq (k x) _

theorem orderTest {r : Case → ℚ} (a : Built p) (b : src.Has rat r) :
    src.Checks (fun x => Poly.test order (p x) (r x) = true) :=
  a.test (n.map (auto_fast leStep 0)) (fun _ => auto_eq _ _) b
theorem joinTest (a : Built p) : src.Checks (fun x => joins (p x) = true) := by
  have left := n.map (auto_fast leStep 0)
  have right := n.map (auto_fast nextStep 1)
  exact ((a.boundary true).sub (a.boundary false)).test (left.apply₂ right times_fast)
    (fun _ => (auto_eq _ _).mul (auto_eq _ _)) (src.constant rat 0)

end Built
end ThreeBody.BlockLearn.Binary.Sites
