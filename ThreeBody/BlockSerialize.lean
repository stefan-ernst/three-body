module
public import ThreeBody.BlockEmit

/-! TB-70. Remove the redundant counts and restore the TB-69 format. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Wire Fast BlockArc BlockColumns
namespace Dense

theorem emitCore : Emit (β := Column) core column (fun _ => expand) := by
  have row := (Emit.plain (ι := ℕ × ℕ) Emit.rational).table Scan.rat Prod.snd
  have square := row.table vs Prod.snd
  have bits := (square.fixed ms 2).fixed (ms.table 2) 2
  have body := bits.table panelScan Prod.fst
  obtain ⟨g,a,h⟩ := row.pair vs (body.pair panelScan.list row)
  have width := Emit.header.comp ((length Scan.rat).comp Tensor.rowFast)
  refine ⟨_,(joinList Scan.bit).comp (width.pair a cs),?_⟩
  intro n c
  have e := h (n,c.width) (c.row,c.step,c.col)
  change unary.put (List.ofFn c.row).length ++ g (expand c) = _
  rw [List.length_ofFn]
  exact congrArg (unary.put c.width ++ ·) e

theorem emitLine : Emit (β := Line) terms Binary.line (fun _ => expandLine) :=
  ((Emit.plain Emit.header).pair Scan.unary emitCore).list es

theorem emitKernel : Emit (β := Pair) kernels kernel (fun _ => expandKernel) := by
  have u := Emit.plain (ι := ℕ) Emit.header
  exact (u.pair Scan.unary (u.pair Scan.unary emitCore)).list (Scan.unary.pair es)

theorem emitAll : Emit (β := Arrays) tables arrays (fun _ => expandAll) := by
  have y := emitLine.indexed ts number
  have a := y.indexed stateScan number
  have k := (emitKernel.indexed ks number).indexed (indexed_scan ks number) number
  obtain ⟨g,h,e⟩ := y.pair stateScan (a.pair (indexed_scan stateScan number) k)
  refine ⟨g,h,fun n c => ?_⟩
  rw [arrays,Trial.via_put]
  exact e n (c.Y,c.A,c.K)
end Dense

namespace Trial
def source : Scope Data := ⟨_,data,scan,id⟩
theorem serialize (h : source.Has Dense.tables (fun x => Dense.expandAll (x.1.1.arrays x.2))) :
    Columns := by
  obtain ⟨g,a,b⟩ := Dense.emitAll
  have out : source.Has bit.list columns := (h.map a).congr fun _ => b _ _
  have drop := Pass.ignore Scan.unary (fun x => (columns x).length) columns
  obtain ⟨c,p,t⟩ := Pass.seq out (drop.congr (fun _ => (bit_list _).symm) (fun _ => rfl))
  exact ⟨c,p,fun x => (t x).2⟩
end Trial
end ThreeBody.BlockLearn.Binary
