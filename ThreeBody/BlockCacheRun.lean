module
public import ThreeBody.BlockPivotRun

/-! TB-70. Encoded height-local dictionary. Only the dual, right
endpoints, immutable split stamps and allocation counter are needed. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Cache
open Wire BlockTrain Scope

abbrev Store := Dense.Mat × List Start × List ℕ × ℕ
def marks := unary.list.pair unary
def labels := state.list.pair marks
def store := Dense.mat.pair labels
theorem ms : Scan marks := Scan.unary.list.pair Scan.unary
theorem ls : Scan labels := state_scan.list.pair ms
theorem ss : Scan store := Dense.ms.pair ls

abbrev Dict (c : Setup) := Table c.b c.Label
def endAt {c : Setup} (l : c.Label) : Start := fun j => l ([],none,j)
def encode {c : Setup} {n : ℕ} (t : Table n c.Label) : Store :=
  (Dense.rows t.dual,List.ofFn (fun j => endAt (c := c) (t.saved j)),
    List.ofFn (fun j => tag (t.stamp j)),t.used)
def books {c : Setup} : (n : ℕ) → Book c.b c.Label n → List Store
  | 0,_ => []
  | n+1,(t,s) => encode (c := c) t :: books (c := c) n s

variable {ι : Type} {s : Scope ι} {x : ι → Trial.Data}
  {t : ∀ i, Dict (x i).1.1} {v : ∀ i, Row (x i).1.1.b}

def Stored (s : Scope ι) (x : ι → Trial.Data) (t : ∀ i, Dict (x i).1.1) :=
  s.Has store (fun i => encode (c := (x i).1.1) (t i))
namespace Stored
theorem dual (h : Stored s x t) : s.Has Dense.mat (fun i => Dense.rows (t i).dual) :=
  (Has.head Dense.ms ls h).congr fun i => by simp only [encode]
theorem saved (h : Stored s x t) : s.Has state.list
    (fun i => List.ofFn fun j => endAt (c := (x i).1.1) ((t i).saved j)) :=
  ((Has.tail Dense.ms h).head state_scan.list ms).congr fun i => by simp only [encode]
theorem stamps (h : Stored s x t) :
    s.Has unary.list (fun i => List.ofFn fun j => tag ((t i).stamp j)) :=
  (((Has.tail Dense.ms h).tail state_scan.list).head Scan.unary.list Scan.unary).congr
    fun i => by simp only [encode]
theorem used (h : Stored s x t) : s.Has unary (fun i => (t i).used) :=
  (((Has.tail Dense.ms h).tail state_scan.list).tail Scan.unary.list).congr
    fun i => by simp only [encode]
theorem weights (h : Stored s x t) (a : s.Has Dense.vec (fun i => List.ofFn (v i))) :
    s.Has Dense.vec (fun i => List.ofFn ((t i).solve (v i))) := Has.solve h.dual a

theorem updated {C : ι → Setup} {n : ι → ℕ} {T : ∀ i, Table (n i) (C i).Label}
    {V : ∀ i, Row (n i)} {j : ∀ i, Fin (n i)} {l : ∀ i, (C i).Label}
    (d : s.Has unary n)
    (a : s.Has Dense.vec (fun i => List.ofFn (V i))) (k : s.Has unary (fun i => (j i).val))
    (b : s.Has state (fun i => endAt (c := C i) (l i)))
    (matrix : s.Has Dense.mat (fun i => Dense.rows (T i).dual))
    (saved : s.Has state.list (fun i => List.ofFn fun j => endAt (c := C i) ((T i).saved j)))
    (stamps : s.Has unary.list (fun i => List.ofFn fun j => tag ((T i).stamp j)))
    (used : s.Has unary (fun i => (T i).used)) :
    s.Has store (fun i => encode (c := C i) ((T i).replace (V i) (j i) (l i))) := by
  have z := Has.pivotMatrix (t := T) (v := V) d a matrix (j := j) k l
  have r := Has.update state_scan d saved (j := j) k b
  have m := Has.update Scan.unary d stamps (j := j) k (used.map Fast.succ)
  refine (z.pair (r.pair (m.pair (used.map Fast.succ)))).congr ?_
  intro i
  simp only [encode,Table.replace]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · apply congrArg List.ofFn; funext u
    simp only [Function.update_apply,apply_ite (endAt (c := C i))]
  · apply congrArg List.ofFn; funext u
    simp only [Function.update_apply,apply_ite tag]; rfl

theorem replace {j : ∀ i, Fin (x i).1.1.b} {l : ∀ i, (x i).1.1.Label}
    (h : Stored s x t) (d : s.Has Trial.data x)
    (a : s.Has Dense.vec (fun i => List.ofFn (v i))) (k : s.Has unary (fun i => (j i).val))
    (b : s.Has state (fun i => endAt (c := (x i).1.1) (l i))) :
    Stored s x (fun i => (t i).replace (v i) (j i) (l i)) :=
  updated (C := fun i => (x i).1.1) (T := t) (V := v) (j := j) (l := l)
    d.width a k b h.dual h.saved h.stamps h.used

theorem mixEnd {n p : ι → ℕ} {u : ∀ i, Row (n i)} {z : ∀ i, Fin (n i) → Start}
    (size : s.Has unary n) (bits : s.Has unary p)
    (w : s.Has Dense.vec (fun i => List.ofFn (u i)))
    (saved : s.Has state.list (fun i => List.ofFn (z i))) :
    s.Has state (fun i k => chop (p i) (∑ j, chop (p i) (u i j)*z i j k)) := by
  have r := (bits.up n).apply₂ ((w.up n).atFn Scan.rat (j := fun q => q.2)
    (s.counter n)) Fraction.chopped
  have l := (saved.up n).atFn state_scan (j := fun q => q.2) (s.counter n)
  apply Has.index number; intro k
  exact bits.apply₂ (Has.sum size (a := fun i j => chop (p i) (u i j) * z i j k)
    (r.qmul (l.coord k))) Fraction.chopped

theorem blend (h : Stored s x t) (d : s.Has Trial.data x)
    (a : s.Has Dense.vec (fun i => List.ofFn (v i))) :
    s.Has state (fun i => endAt (c := (x i).1.1)
      (((x i).1.1.program (x i).2).blend (t i) (v i))) := by
  refine (mixEnd d.width (d.map Trial.degree) (h.weights a) h.saved).congr ?_
  intro i
  funext k
  simp only [endAt,Plan.blend,Setup.program,Net.tabulate_eq,Setup.cache_eq,
    interpolate,Option.isNone_none,ite_true]

theorem edges (h : Stored s x t) (d : s.Has Trial.data x)
    (a : s.Has Dense.vec (fun i => List.ofFn (v i))) :
    s.Has Dense.vec (fun i => List.ofFn fun k : Fin (x i).1.1.cap =>
      ((x i).1.1.program (x i).2).edges (t i) (v i) k.val) := by
  let M (i : ι) := (x i).1.1.cap
  let N (p : Σ i, Fin (M i)) := (x p.1).1.1.b
  have j := (s.each M).counter N
  have w := ((h.weights a).up M).up N
  have l := ((h.stamps.up M).up N).atFn Scan.unary (j := fun p => p.2) j
  have k := ((s.counter M).map Fast.succ).up N
  have r := (((d.map Trial.degree).up M).up N).apply₂
    (w.atFn Scan.rat (j := fun p => p.2) j) Fraction.chopped
  apply Has.gen Scan.rat d.cap
  unfold Plan.edges
  apply Has.sum (d.width.up M)
  refine (Has.ifThen Scan.rat (l.eq k) r (((s.each M).each N).constant rat 0)).congr ?_
  intro p
  cases e : (t p.1.1).stamp p.2 <;> simp [tag,Setup.program]
end Stored

theorem initial (d : s.Has Trial.data x) :
    Stored s x (fun i => Table.initial (x i).1.1.a (((x i).1.1.program (x i).2).zero)) := by
  let N (i : ι) := (x i).1.1.b
  have n := d.width
  have z := n.apply₂ (s.constant state 0) (Fast.repeatList state_scan)
  have l := n.apply₂ (s.constant unary 0) (Fast.repeatList Scan.unary)
  have m : s.Has Dense.mat (fun i => Dense.rows (Table.initial (b := N i) (x i).1.1.a
      (((x i).1.1.program (x i).2).zero)).dual) := by
    unfold Dense.rows
    apply Has.gen Dense.vs n
    apply Has.gen Scan.rat (n.up N)
    let B (p : Σ i, Fin (N i)) := N p.1
    have j := (s.counter N).up B
    have k := (s.each N).counter B
    have a := ((d.dummy.map Fast.powTwo).up N).up B
    refine (Has.ifThen Scan.rat (j.eq k) a (((s.each N).each B).constant rat 0)).congr ?_
    intro p
    simp [Table.initial,Matrix.one_apply,Fin.val_inj]
  refine (m.pair (z.pair (l.pair (s.constant unary 0)))).congr ?_
  intro i; simp only [encode,Table.initial,List.ofFn_const]; rfl

theorem freshBooks (d : s.Has Trial.data x) :
    s.Has store.list (fun i => books (c := (x i).1.1) (x i).1.1.n
      (fresh (x i).1.1.a (((x i).1.1.program (x i).2).zero) (x i).1.1.n)) := by
  have n := d.map ((Fast.fst Scan.unary Scan.unary).comp Trial.header)
  refine (n.apply₂ (initial d) (Fast.repeatList ss)).congr ?_
  intro i
  generalize (x i).1.1.n = k
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,fresh,books,ih]
end ThreeBody.BlockLearn.Binary.Cache
