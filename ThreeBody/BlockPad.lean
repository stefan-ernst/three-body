module
public import ThreeBody.BlockNetworks

/-! TB-70. Addition in the constructor uses concatenated boundaries
and block diagonal panels, with no rounding or rank truncation. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Dense
open Wire Fast BlockTrain BlockColumns

def block (a b : Mat) : Mat :=
  a.map (fun r => r ++ List.replicate b.length 0) ++
  b.map (fun r => List.replicate a.length 0 ++ r)
def combine (a b : Panel) : Panel := fun i j => block (a i j) (b i j)
def plus (a b : Core) : Core :=
  (a.1++b.1,List.zipWith combine a.2.1 b.2.1,a.2.2++b.2.2)

theorem zeros_fast : Fast mat vec (fun a => List.replicate a.length 0) :=
  (repeatList Scan.rat).comp ((length vs).pair (const ms rat 0) ms)
theorem block_fast : Fast (mat.pair mat) mat (fun p => block p.1 p.2) := by
  have a := (mapWith vs vs vs (joinList Scan.rat)).comp (zeros_fast.right ms)
  have b := (mapWith vs vs vs ((joinList Scan.rat).comp (Pass.swap vs vs))).comp
    ((zeros_fast.right ms).comp (Pass.swap ms ms))
  exact ((joinList vs).comp (a.pair b (ms.pair ms))).congr fun _ => rfl

theorem combine_fast : Fast (panel.pair panel) panel (fun p => combine p.1 p.2) := by
  have s := panelScan.pair panelScan
  apply tab s; intro i; apply tab s; intro j
  have a := Tensor.getPanel i j
  exact (block_fast.comp (a.parallel a panelScan)).congr fun _ => rfl

theorem plus_fast : Fast (core.pair core) core (fun p => plus p.1 p.2) := by
  have s := cs.pair cs
  have a := (joinList Scan.rat).comp (Tensor.rowFast.parallel Tensor.rowFast cs)
  have b := (joinList Scan.rat).comp (Tensor.colFast.parallel Tensor.colFast cs)
  have m := (zipWith panelScan panelScan panelScan combine_fast).comp
    (Tensor.panelsFast.parallel Tensor.panelsFast cs)
  exact (a.pair (m.pair b s) s).congr fun _ => rfl

theorem splitSum {m n : ℕ} {α : Type} (f : Fin m ⊕ Fin n → α) :
    List.ofFn (fun i => f (finSumFinEquiv.symm i)) =
      List.ofFn (fun i => f (.inl i)) ++ List.ofFn (fun i => f (.inr i)) := by
  rw [List.ofFn_add]
  change (List.ofFn (fun i : Fin m => f (finSumFinEquiv.symm (i.castAdd n)))) ++ _ = _
  simp only [finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd]

theorem block_eq {m n : ℕ} (a : Fin m → Fin m → ℚ) (b : Fin n → Fin n → ℚ) :
    block (rows a) (rows b) = rows (fun i j =>
      Sum.elim (fun k => Sum.elim (a k) (fun _ => 0))
        (fun k => Sum.elim (fun _ => 0) (b k)) (finSumFinEquiv.symm i)
          (finSumFinEquiv.symm j)) := by
  let f : Fin m ⊕ Fin n → Fin m ⊕ Fin n → ℚ :=
    Sum.elim (fun k => Sum.elim (a k) (fun _ => 0)) (fun k => Sum.elim (fun _ => 0) (b k))
  change _ = List.ofFn (fun i => List.ofFn (fun j =>
    f (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)))
  rw [splitSum (fun i => List.ofFn (fun j => f i (finSumFinEquiv.symm j)))]
  simp only [splitSum,block,rows,List.map_ofFn,Function.comp_def,List.length_ofFn,
    f,Sum.elim_inl,Sum.elim_inr,List.ofFn_const]

theorem plus_eq {n : ℕ} (a b : Column n) :
    plus (expand a) (expand b) = expand (Flat.add a b) := by
  simp only [plus,expand,Flat.add,Flat.pack,Net.plus,Column.net,Function.comp_def,
    zipOfFn,Fin.rev_rev]
  refine Prod.ext (splitSum (Sum.elim a.row b.row)).symm
    (Prod.ext ?_ (splitSum (Sum.elim a.col b.col)).symm)
  dsimp only
  apply congrArg List.ofFn
  funext l i j
  rw [combine,block_eq]
  apply congrArg rows
  funext u v
  cases finSumFinEquiv.symm u <;> cases finSumFinEquiv.symm v <;> rfl

end ThreeBody.BlockLearn.Binary.Dense
