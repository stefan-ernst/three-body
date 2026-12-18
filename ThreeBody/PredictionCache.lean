module
public import ThreeBody.PredictionDictionary

/-! TB-73 / TB-70. The executable dictionary needs only a dual,
split numbers, cached endpoints and the next free number. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Dictionary
open Wire Fast Binary.Dense BlockArc BlockCheck

abbrev Slot := ℕ × Start
abbrev Store := Mat × List Slot × ℕ
def slot := unary.pair state
def store := mat.pair (slot.list.pair unary)
theorem ss : Scan slot := Scan.unary.pair state_scan
theorem ts : Scan store := ms.pair (ss.list.pair Scan.unary)
theorem dual : Fast store mat Prod.fst := fst ms (ss.list.pair Scan.unary)
theorem saved : Fast store slot.list (fun x => x.2.1) :=
  (fst ss.list Scan.unary).comp (snd ms (slot.list.pair unary))
theorem used : Fast store unary (fun x => x.2.2) :=
  (snd ss.list unary).comp (snd ms (slot.list.pair unary))

variable {b : ℕ} {L : Type}

def encode (out : L → Start) (t : Table b L) : Store :=
  (rows t.dual,List.ofFn fun j => (((t.stamp j).map Nat.succ).getD 0,
    out (t.saved j)),t.used)

def init (b a : ℕ) : Store :=
  (List.ofFn (fun i : Fin b => List.ofFn fun j : Fin b =>
    if j.val = i.val then (2:ℚ)^a else 0),List.replicate b (0,0),0)

def probe (s : Store) (v : Dense.Vec) :=
  let x := solve s.1 v
  (select x,x)

def overwrite (l : List Slot) (j : ℕ) (z : Slot) :=
  List.ofFn fun i : Fin l.length => if i.val = j then z else l[i.val]?.getD (0,0)

def save (s : Store) (j : ℕ) (x : Dense.Vec) (z : Start) : Store :=
  (exchange s.1 j x,overwrite s.2.1 j (s.2.2+1,z),s.2.2+1)

theorem init_fast : Fast (unary.pair unary) store (fun p => init p.1 p.2) := by
  have u := Scan.unary
  have t := u.pair u
  have r := u.pair t
  have s := u.pair r
  have i := fst u t
  have p := snd u (unary.pair unary)
  have arg := snd u (unary.pair (unary.pair unary))
  have diag := unaryEq.comp ((fst u r).pair (i.comp arg) s)
  have scale := powTwo.comp (((snd u unary).comp p).comp arg)
  have row := generate r Scan.rat ((fst u u).comp p) (Fast.ite s diag scale (const s rat 0))
  have a := generate t vs (fst u u) row
  have b := (repeatList ss).comp ((fst u u).pair (const t slot (0,0)) t)
  refine (a.pair (b.pair (const t unary 0) t) t).congr ?_
  intro p; simp only [init,decide_eq_true_eq]

theorem probe_fast : Fast (store.pair vec) (unary.pair vec) (fun p => probe p.1 p.2) :=
  ((select_fast.pair (identity vec) vs).comp (solve_fast.comp (dual.left vec)))

theorem overwrite_fast : Fast (slot.list.pair (unary.pair slot)) slot.list
    (fun p => overwrite p.1 p.2.1 p.2.2) := by
  have t := Scan.unary.pair ss
  have r := ss.list.pair t
  have s := Scan.unary.pair r
  have i := fst Scan.unary r
  have p := snd Scan.unary (slot.list.pair (unary.pair slot))
  have a := fst ss.list t
  have b := (snd ss.list (unary.pair slot)).comp p
  have eq := unaryEq.comp (i.pair ((fst Scan.unary ss).comp b) s)
  have get := fetch s ss (0,0) i (a.comp p)
  refine (generate r ss ((length ss).comp a)
    (Fast.ite s eq ((snd Scan.unary slot).comp b) get)).congr ?_
  intro p; simp only [overwrite,decide_eq_true_eq]

theorem save_fast : Fast (store.pair ((unary.pair vec).pair state)) store
    (fun p => save p.1 p.2.1.1 p.2.1.2 p.2.2) := by
  have r := Scan.unary.pair vs
  have t := r.pair state_scan
  have s := ts.pair t
  have x := fst ts t
  have y := snd ts ((unary.pair vec).pair state)
  have pair := (fst r state_scan).comp y
  have a := exchange_fast.comp ((dual.comp x).pair pair s)
  have n := succ.comp (used.comp x)
  have z := n.pair ((snd r state).comp y) s
  have b := overwrite_fast.comp ((saved.comp x).pair
    (((fst Scan.unary vs).comp pair).pair z s) s)
  exact a.pair (b.pair n s) s

variable (out : L → Start)

theorem init_eq (a b : ℕ) (z : L) (hz : out z = 0) :
    init b a = encode out (Table.initial (b := b) a z) := by
  simp only [init,encode,Table.initial,rows,hz,Option.map_none,Option.getD_none,
    List.ofFn_const,Prod.mk.injEq,and_true]
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  simp [Matrix.one_apply,eq_comm,Fin.val_inj]

theorem probe_eq (t : Table b L) (v : Row b) :
    probe (encode out t) (List.ofFn v) =
      (((pick (t.solve v)).map (fun j => j.val+1)).getD 0,List.ofFn (t.solve v)) := by
  simp only [probe,encode,solve_eq,select_eq]

theorem overwrite_eq {b : ℕ} (f : Fin b → Slot) (j : Fin b) (z : Slot) :
    overwrite (List.ofFn f) j.val z = List.ofFn (Function.update f j z) := by
  rw [overwrite,List.length_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Fin.val_inj,lookup_eq,Function.update_apply]

theorem save_eq (t : Table b L) (v : Row b) (j : Fin b) (z : L) :
    save (encode out t) j.val (List.ofFn (t.solve v)) (out z) =
      encode out (t.replace v j z) := by
  simp only [save,encode,exchange_eq t v j z,overwrite_eq]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  apply congrArg List.ofFn
  funext i
  by_cases h : i = j <;> simp [Table.replace,h]

end ThreeBody.BlockLearn.Binary.Dictionary
