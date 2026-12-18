module
public import ThreeBody.BlockGram

/-! TB-70. Convert expanded state and kernel columns into full digit
trains. Use the inverse conversion for products in the constructor. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Tensor
open Wire Fast Binary.Dense BlockTrain BlockColumns

theorem reverseOfFn {α : Type} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).reverse = List.ofFn (fun i => f i.rev) := by
  apply List.ext_getElem (by simp)
  intro i h k
  rw [List.getElem_reverse,List.getElem_ofFn,List.getElem_ofFn]
  apply congrArg f
  apply Fin.ext
  rw [Fin.val_rev]; simp only [List.length_ofFn]; omega

theorem rowFast : Fast core vec Prod.fst := fst vs (panelScan.list.pair vs)
theorem colFast : Fast core vec (fun p => p.2.2) :=
  (snd panelScan.list vec).comp (snd vs (panel.list.pair vec))
theorem panelsFast : Fast core panel.list (fun p => p.2.1) :=
  (fst panelScan.list vs).comp (snd vs (panel.list.pair vec))
theorem getPanel (i j : Bit) : Fast panel mat (fun p => p i j) :=
  (atFin ms j).comp (atFin (ms.table 2) i)

def fromPanel (p : Panel × ℕ) : Layer := fun d => transpose (p.2,p.1 d.1 d.2.1)
def ofCore (x : Core) : Train :=
  (x.2.2,x.2.1.reverse.map (fun p => fromPanel (p,x.1.length)),x.1)
def toPanel (p : Layer × ℕ) : Panel := fun i j => transpose (p.2,p.1 (i,j,0))
def pack (x : Train) : Core :=
  (x.2.2,x.2.1.reverse.map (fun p => toPanel (p,x.1.length)),x.1)

theorem ofCore_fast : Fast core train ofCore := by
  have s := panelScan.pair Scan.unary
  have a : Fast (panel.pair unary) Tensor.layer fromPanel := by
    apply tabIndex s index
    intro d
    exact (transpose_fast.comp ((snd panelScan unary).pair
      ((getPanel d.1 d.2.1).comp (fst panelScan Scan.unary)) s)).congr fun _ => rfl
  have b := (mapWith panelScan Scan.unary scanL a).comp
    (((Fast.reverse panelScan).comp panelsFast).pair ((length Scan.rat).comp rowFast) cs)
  exact (colFast.pair (b.pair rowFast cs) cs).congr fun _ => rfl

theorem pack_fast : Fast train core pack := by
  have s := scanL.pair Scan.unary
  have a : Fast (Tensor.layer.pair unary) panel toPanel := by
    apply tab s; intro i; apply tab s; intro j
    exact (transpose_fast.comp ((snd scanL unary).pair
      ((digit (i,j,0)).comp (fst scanL Scan.unary)) s)).congr fun _ => rfl
  have b := (mapWith scanL Scan.unary panelScan a).comp
    (((Fast.reverse scanL).comp middle).pair ((length Scan.rat).comp first) scanT)
  exact (last.pair (b.pair first scanT) scanT).congr fun _ => rfl

variable {n w : ℕ}
theorem ofCore_eq (c : Column n) :
    ofCore (expand c) = encode c.net (Equiv.refl (Fin c.width)) := by
  unfold ofCore fromPanel
  simp only [expand,reverseOfFn,List.map_ofFn,Function.comp_def,
    List.length_ofFn,transpose_rows]; rfl

theorem pack_eq (a : Net n) (e : Fin w ≃ a.ι) :
    pack (encode a e) = expand (Flat.pack a e) := by
  have eq (l : Fin n) (d : Digit) : matrix e (a.step l d) =
      rows (fun i j => a.step l d (e i) (e j)) := rfl
  unfold pack toPanel
  simp only [encode,reverseOfFn,List.map_ofFn,Function.comp_def,
    row,List.length_ofFn,eq,transpose_rows]; rfl

def readLine (l : Terms) : Series := l.map fun t =>
  ((0,t.1,0),relabel (fun d => (0,d.2.1,0)) (ofCore t.2))
def readPair (l : Kernel) : Series := l.map fun t =>
  ((t.1,t.2.1,0),relabel (fun d => (d.1,d.2.1,0)) (ofCore t.2.2))

theorem line_fast : Fast terms series readLine := by
  have s := Scan.unary.pair cs
  have e := (const s unary 0).pair ((fst Scan.unary cs).pair (const s exps 0) s) s
  have m := (relabel_fast (fun d => (0,d.2.1,0))).comp (ofCore_fast.comp (snd Scan.unary core))
  exact (mapList s scanA (e.pair m s)).congr fun _ => rfl

theorem pair_fast : Fast kernels series readPair := by
  have t := Scan.unary.pair cs
  have s := Scan.unary.pair t
  have a := snd Scan.unary (unary.pair core)
  have e := (fst Scan.unary t).pair (((fst Scan.unary cs).comp a).pair (const s exps 0) s) s
  have m := (relabel_fast (fun d => (d.1,d.2.1,0))).comp
    (ofCore_fast.comp ((snd Scan.unary core).comp a))
  exact (mapList s scanA (e.pair m s)).congr fun _ => rfl

theorem line_eq (p : Line n) : Models (readLine (expandLine p)) (BlockColumns.line p) := by
  induction p with
  | nil => exact .nil
  | cons a p ih =>
    exact .cons ⟨rfl,Represents.map (x := ofCore (expand a.2)) (a := a.2.net)
      ⟨_,_,ofCore_eq _⟩ _⟩ ih

theorem pair_eq (p : Pair n) : Models (readPair (expandKernel p)) (BlockColumns.pair p) := by
  induction p with
  | nil => exact .nil
  | cons a p ih =>
    exact .cons ⟨rfl,Represents.map (x := ofCore (expand a.2.2)) (a := a.2.2.net)
      ⟨_,_,ofCore_eq _⟩ _⟩ ih

end ThreeBody.BlockLearn.Binary.Tensor
