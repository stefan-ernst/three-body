module
public import ThreeBody.BlockExpand

/-! TB-70. Read the exact dependent `arrays n` prefix. The context
for the matrices is (depth,width), both taken from that prefix. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Dense
open Wire Fast BlockCheck BlockArc BlockColumns

theorem readCore : Reads (β := Column) unary column core (fun _ => expand) := by
  have s := Scan.unary.pair Scan.unary
  have w := snd Scan.unary unary
  have n := fst Scan.unary Scan.unary
  have row := (Reads.plain s rat).table s Scan.rat w
  have square := row.table s vs w
  have bits := (square.fixed s ms 2).fixed s (ms.table 2) 2
  have body := bits.table s panelScan n
  have all := row.pair s vs (body.pair s panelScan.list row)
  have read := all.useAt (fun p : Sigma Column => (p.1,p.2.width))
    (fun p => (p.2.row,p.2.step,p.2.col))
  refine read.congr ?_ (fun _ => rfl)
  intro p
  rw [Trial.put_pair,List.append_assoc]
  rfl

theorem readLine : Reads (β := Line) unary Binary.line terms (fun _ => expandLine) :=
  ((Reads.plain Scan.unary unary).pair Scan.unary Scan.unary readCore).list
    Scan.unary (Scan.unary.pair cs)

abbrev Kernel := List (ℕ × ℕ × Core)
def kernels := (unary.pair (unary.pair core)).list
def expandKernel {n : ℕ} (l : Pair n) : Kernel :=
  l.map fun a => (a.1,a.2.1,expand a.2.2)
theorem ks : Scan kernels := (Scan.unary.pair (Scan.unary.pair cs)).list

theorem readKernel :
    Reads (β := Pair) unary kernel kernels (fun _ => expandKernel) := by
  have h := Reads.plain Scan.unary unary
  exact (h.pair Scan.unary Scan.unary (h.pair Scan.unary Scan.unary readCore)).list
    Scan.unary (Scan.unary.pair (Scan.unary.pair cs))

abbrev Tables := (Coord → Terms) × (Coord → Coord → Terms) × (Coord → Coord → Kernel)
def extra := (states.indexed number).pair ((kernels.indexed number).indexed number)
def tables := states.pair extra
def expandAll {n : ℕ} (a : Arrays n) : Tables :=
  (fun i => expandLine (a.Y i),fun i j => expandLine (a.A i j),fun i j => expandKernel (a.K i j))
theorem extraScan : Scan extra :=
  (indexed_scan stateScan number).pair (indexed_scan (indexed_scan ks number) number)
theorem tablesScan : Scan tables := stateScan.pair extraScan

theorem readArrays : Reads (β := Arrays) unary arrays tables (fun _ => expandAll) := by
  have y := readLine.indexed Scan.unary ts number
  have a := y.indexed Scan.unary stateScan number
  have k := (readKernel.indexed Scan.unary ks number).indexed
    Scan.unary (indexed_scan ks number) number
  have all := y.pair Scan.unary stateScan (a.pair Scan.unary (indexed_scan stateScan number) k)
  have a := all.useAt (fun p : Sigma Arrays => p.1) (fun p => (p.2.Y,p.2.A,p.2.K))
  apply a.congr
  · intro p; rw [arrays,Trial.via_put]
  · intro p; simp only [tables,extra,expandAll,states,expandLine,expandKernel]

abbrev Frame := Query × (ℕ × ℕ) × Tables
def frame := query.pair (Budget.two.pair tables)
def unpack (q : Query) (c : Candidate) : Frame := (q,(c.n,c.d),expandAll c.cores)
def compact (q : Query) (c : Candidate) :=
  query.put q ++ (Budget.two.put (c.n,c.d) ++ (arrays c.n).put c.cores)

theorem parse : Pass (fun p : Query × Candidate => compact p.1 p.2)
    (fun p => frame.put (unpack p.1 p.2)) := by
  have header := (identity Budget.two).pair (fst Scan.unary Scan.unary) Snapshot.two
  have a := (Pass.fast header (fun p : Query × Candidate => (p.2.n,p.2.d))).tail
    (fun p => (arrays p.2.n).put p.2.cores)
  have b := (readArrays.useAt (fun p : Query × Candidate => p.2.n) (fun p => p.2.cores)).under
    Snapshot.two (fun p => (p.2.n,p.2.d))
  have d := (a.seq (b.congr (by intro p; rw [Trial.put_pair,List.append_assoc])
    (fun _ => rfl))).under Scan.query Prod.fst
  apply d.congr
  · intro p; rfl
  · intro p; rw [frame,Trial.put_pair,Trial.put_pair,unpack]

theorem extract : Fast frame sheet (fun p => (p.1,p.2.1,p.2.2.1)) :=
  (((fst stateScan extraScan).right Snapshot.two).right Scan.query).congr fun _ => rfl

theorem readSamples : Pass (fun p : Query × Candidate => compact p.1 p.2)
    (fun p => snapshot.put (Snapshot.ofCandidate p.1 p.2)) := by
  refine (parse.finish (sample_fast.comp extract)).congr (fun _ => rfl) ?_
  intro p
  exact congrArg snapshot.put (sample_eq p.1 p.2)

end ThreeBody.BlockLearn.Binary.Dense
