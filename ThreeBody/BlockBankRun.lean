module
public import ThreeBody.BlockLeafRun

/-! TB-70. Finite restriction of the entrance and transition bank for
one output. A fork sums the lower layers and appends its new layer. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Graph
open Wire BlockTrain Binary.Dense Scope

abbrev Part := Dense.Vec × List Panel
def part := vec.pair panel.list
theorem ps : Scan part := vs.pair panelScan.list
def layersAt {c : Setup} (n : ℕ) (a : c.Graph) :=
  List.ofFn fun k : Fin n => fun (_ : Bit) (b : Bit) =>
    rows (fun j : Fin c.cap => a k.val j.val (decide (b = 1)))
def encode {c : Setup} (o : c.Output) (n : ℕ) (z : Tree c.Label) : Part :=
  (List.ofFn (Setup.enter o n z),layersAt (c := c) n (Setup.bank o n z))

def plusPanel (a b : Panel) : Panel := fun i j => Tensor.addMat (a i j) (b i j)
theorem plus_fast : Fast (panel.pair panel) panel (fun p => plusPanel p.1 p.2) := by
  have s := panelScan.pair panelScan
  apply Fast.tab s; intro i; apply Fast.tab s; intro j
  have e := Tensor.getPanel i j
  exact Tensor.add_fast.comp (e.parallel e panelScan)

variable {c : Setup}
theorem lower (n : ℕ) (a b : c.Graph) :
    List.zipWith plusPanel (layersAt (c := c) n a) (layersAt (c := c) n b) =
      layersAt (c := c) n (a+b) := by
  unfold layersAt
  rw [Fast.zipOfFn]
  apply congrArg List.ofFn
  funext i j k
  simp only [plusPanel,Tensor.addMat,rows,Fast.zipOfFn,Pi.add_apply]
  rfl

def newPanel (slot : ℕ) (l r : Dense.Vec) (w : ℕ) : Panel :=
  fun _ b => List.ofFn fun j : Fin w =>
    if slot = j.val then (if b = 1 then r else l) else List.replicate w 0

theorem fork (o : c.Output) (n id : ℕ) (x : Start) (z : c.Label) (l r : Tree c.Label) :
    (encode o (n+1) (.fork x z id l r)).2 =
      List.zipWith plusPanel (encode o n l).2 (encode o n r).2 ++
        [newPanel id (encode o n l).1 (encode o n r).1 c.cap] := by
  simp only [encode,lower]
  unfold layersAt
  rw [List.ofFn_succ',List.concat_eq_append]
  apply congrArg₂ (· ++ ·)
  · apply congrArg List.ofFn; funext k i b
    apply congrArg rows; funext j
    simp only [Setup.bank,Fin.val_castSucc,ite_eq_right k.isLt.ne',Pi.add_apply]
  · apply congrArg (fun p : Panel => [p])
    funext i b
    unfold newPanel rows
    apply congrArg List.ofFn
    funext j
    by_cases e : id = j.val
    · by_cases g : b = 1 <;> simp [Setup.bank,e,g]
    · simp only [Setup.bank,Fin.val_last,ite_true,ite_eq_right e,Pi.zero_def,
        List.ofFn_const]

theorem finish (o : c.Output) (z : Tree c.Label) :
    ((encode o c.n z).1,(encode o c.n z).2.reverse,List.replicate c.cap (1:ℚ)) =
      expand (Setup.column o z) := by
  simp only [encode,layersAt,Tensor.reverseOfFn,expand,Setup.column,List.ofFn_const]

variable {ι : Type} {s : Scope ι} {w id : ι → ℕ}
theorem zeros (a : s.Has unary w) : s.Has vec (fun i => List.replicate (w i) 0) :=
  a.apply₂ (s.constant rat 0) (Fast.repeatList Scan.rat)
theorem blank {n : ι → ℕ} {C : ι → Setup} (k : s.Has unary n)
    (a : s.Has unary (fun i => (C i).cap)) :
    s.Has panel.list (fun i => layersAt (c := C i) (n i) 0) := by
  have z := a.apply₂ (zeros a) (Fast.repeatList vs)
  have m : s.Has panel (fun i _ _ => List.replicate (C i).cap (List.replicate (C i).cap 0)) :=
    Has.tab fun _ => Has.tab fun _ => z
  refine (k.apply₂ m (Fast.repeatList panelScan)).congr ?_
  intro i; simp only [layersAt,rows,Pi.zero_apply,Pi.zero_def,List.ofFn_const]

theorem unit {r : ι → ℚ} (a : s.Has unary w) (b : s.Has unary id) (v : s.Has rat r) :
    s.Has vec (fun i => List.ofFn fun j : Fin (w i) => if id i = j.val then r i else 0) := by
  apply Has.gen Scan.rat a
  exact Has.ifThen Scan.rat ((b.up w).eq (s.counter w)) (v.up w) ((s.each w).constant rat 0)

theorem new {l r : ι → Dense.Vec} (a : s.Has unary w) (b : s.Has unary id)
    (p : s.Has vec l) (q : s.Has vec r) :
    s.Has panel (fun i => newPanel (id i) (l i) (r i) (w i)) := by
  unfold newPanel
  apply Has.tab; intro u; apply Has.tab; intro k
  apply Has.gen vs a
  have v : s.Has vec (fun i => if k = 1 then r i else l i) := by
    by_cases e : k = 1
    · simpa only [e,↓reduceIte] using q
    · simpa only [e,↓reduceIte] using p
  exact Has.ifThen vs ((b.up w).eq (s.counter w)) (v.up w) ((zeros a).up w)
end ThreeBody.BlockLearn.Binary.Graph
