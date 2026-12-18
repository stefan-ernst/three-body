module
public import ThreeBody.BlockIndex

/-! TB-70. Select one binary word of a state column. Address bits
are read low first, reversing the step index and transposing each
selected matrix exactly as in `Column.net`. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Dense
open Wire Fast BlockTrain BlockColumns

abbrev Panel := Bit → Bit → Mat
abbrev Core := Vec × List Panel × Vec
def panel := (mat.table 2).table 2
def core := vec.pair (panel.list.pair vec)
theorem panelScan : Scan panel := (ms.table _).table _
theorem cs : Scan core := vs.pair (panelScan.list.pair vs)

def expand {n : ℕ} (c : Column n) : Core :=
  (List.ofFn c.row,List.ofFn (fun l b t => rows (c.step l b t)),List.ofFn c.col)

abbrev Request := Core × ℕ
def request := core.pair nat
theorem rs : Scan request := cs.pair Scan.nat

def choose (p : Panel) (b : Bool) : Mat := if b then p 0 1 else p 0 0

def layer (i : ℕ) (x : Request) :=
  let steps := x.1.2.1
  let p := steps[steps.length-(i+1)]?.getD default
  transpose (x.1.1.length,choose p (x.2.bits[i]?.getD false))

def eval (x : Request) := run (x.1.2.2,
  List.ofFn (fun i : Fin x.1.2.1.length => layer i.val x),x.1.1)

theorem left : Fast request vec (fun x => x.1.1) :=
  (fst vs (panelScan.list.pair vs)).comp (fst cs Scan.nat)
theorem rest : Fast request (panel.list.pair vec) (fun x => x.1.2) :=
  (snd vs (panel.list.pair vec)).comp (fst cs Scan.nat)
theorem steps : Fast request panel.list (fun x => x.1.2.1) :=
  (fst panelScan.list vs).comp rest
theorem right : Fast request vec (fun x => x.1.2.2) :=
  (snd panelScan.list vec).comp rest
theorem depth : Fast request unary (fun x => x.1.2.1.length) := (length panelScan).comp steps

theorem layer_fast : Fast (unary.pair request) mat (fun p => layer p.1 p.2) := by
  have s := Scan.unary.pair rs
  have i := fst Scan.unary rs
  have x := snd Scan.unary request
  have index := sub.comp ((succ.comp i).pair (depth.comp x) s)
  have p := fetch s panelScan default index (steps.comp x)
  have b := address.comp (i.pair ((snd cs nat).comp x) s)
  have zero := (atFin (ms.table 2) (0 : Fin 2)).comp p
  have a := Fast.ite s b ((atFin ms (1 : Fin 2)).comp zero) ((atFin ms (0 : Fin 2)).comp zero)
  have w := (length Scan.rat).comp (left.comp x)
  exact (transpose_fast.comp (w.pair a s)).congr fun _ => rfl

theorem eval_fast : Fast request rat eval := by
  have body := generate rs ms depth layer_fast
  exact (run_fast.comp (right.pair (body.pair left rs) rs)).congr fun _ => rfl

variable {n : ℕ}
theorem layer_eq (c : Column n) (j : ℕ) (i : Fin n) :
    layer i.val (expand c,j) =
      rows (fun u v => c.step i.rev 0 (binary n j i) v u) := by
  have e : choose (fun b t => rows (c.step i.rev b t)) (j.bits[i.val]?.getD false) =
      rows (c.step i.rev 0 (binary n j i)) := by
    have h := binary_val j i
    cases b : j.bits[i.val]?.getD false <;> rw [b] at h
    · rw [show binary n j i = 0 from Fin.ext h]; rfl
    · rw [show binary n j i = 1 from Fin.ext h]; rfl
  simp only [layer,expand,List.length_ofFn,← Fin.val_rev,lookup_eq,e,transpose_rows]

theorem eval_eq (c : Column n) (j : ℕ) :
    eval (expand c,j) =
      (c.net.map (fun d => (0,d.2.1,0))).atWord (word n 0 j 0) := by
  rw [← atWord _ (Equiv.refl (Fin c.width))]
  have e (x : Request) : eval x = run (x.1.2.2,
      List.ofFn (fun i : Fin x.1.2.1.length => layer i.val x),x.1.1) := rfl
  rw [e,List.ofFn_congr (show (expand c,j).1.2.1.length = n from List.length_ofFn)]
  simp only [Fin.val_cast,layer_eq]
  rfl

end ThreeBody.BlockLearn.Binary.Dense
