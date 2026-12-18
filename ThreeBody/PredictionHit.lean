module
public import ThreeBody.PredictionCache

/-! TB-73 / TB-70. Compute just the right endpoint and immutable
split weights on a hit. A label function is never serialized. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Dictionary
open Wire Fast Binary.Dense BlockArc BlockCheck

def rounded (d : ℕ) (x : Dense.Vec) := x.map (chop d)
def mask (id : ℕ) (l : List Slot) : Dense.Vec :=
  l.map fun a => if a.1 = id+1 then 1 else 0
def edge (x : Dense.Vec) (l : List Slot) (id : ℕ) := Dense.dot x (mask id l)
def endpoint (d : ℕ) (x : Dense.Vec) (l : List Slot) : Start :=
  fun i => chop d (Dense.dot x (l.map fun a => a.2 i))
def hit (cap d : ℕ) (s : Store) (x : Dense.Vec) :=
  let w := rounded d x
  (endpoint d w s.2.1,List.ofFn fun i : Fin cap => edge w s.2.1 i.val)

theorem rounded_fast : Fast (unary.pair vec) vec (fun p => rounded p.1 p.2) :=
  ((mapWith Scan.rat Scan.unary Scan.rat
    (Fraction.chopped.comp (Pass.swap Scan.rat Scan.unary))).comp
      (Pass.swap Scan.unary vs)).congr fun _ => rfl

theorem mask_fast : Fast (slot.list.pair unary) vec (fun p => mask p.2 p.1) := by
  have s := ss.pair Scan.unary
  have j := (fst Scan.unary state_scan).comp (fst ss Scan.unary)
  have k := succ.comp (snd ss unary)
  have test := unaryEq.comp (j.pair k s)
  refine (mapWith ss Scan.unary Scan.rat
    (Fast.ite s test (const s rat 1) (const s rat 0))).congr ?_
  intro p; simp only [mask,decide_eq_true_eq]

theorem edges_fast : Fast (unary.pair (vec.pair slot.list)) vec
    (fun p => List.ofFn fun i : Fin p.1 => edge p.2.1 p.2.2 i.val) := by
  have t := vs.pair ss.list
  have r := Scan.unary.pair t
  have s := Scan.unary.pair r
  have p := (snd Scan.unary (vec.pair slot.list)).comp (snd Scan.unary (unary.pair (vec.pair slot.list)))
  have l := (snd vs slot.list).comp p
  have m := mask_fast.comp (l.pair (fst Scan.unary r) s)
  exact generate r Scan.rat (fst Scan.unary t) (dot_fast.comp (((fst vs ss.list).comp p).pair m s))

theorem endpoint_fast : Fast (unary.pair (vec.pair slot.list)) state
    (fun p => endpoint p.1 p.2.1 p.2.2) := by
  have t := vs.pair ss.list
  have s := Scan.unary.pair t
  have p := snd Scan.unary (vec.pair slot.list)
  apply tabIndex s number
  intro i
  have read := (atIndex Scan.rat number i).comp (snd Scan.unary state)
  have l := (mapList ss Scan.rat read).comp ((snd vs slot.list).comp p)
  have v := dot_fast.comp (((fst vs ss.list).comp p).pair l s)
  exact (Fraction.chopped.comp ((fst Scan.unary t).pair v s)).congr fun _ => rfl

theorem hit_fast : Fast ((unary.pair unary).pair (store.pair vec)) (state.pair vec)
    (fun p => hit p.1.1 p.1.2 p.2.1 p.2.2) := by
  have u := Scan.unary
  have t := u.pair u
  have r := ts.pair vs
  have s := t.pair r
  have a := fst t r
  have b := snd t (store.pair vec)
  have d := (snd u unary).comp a
  have x := rounded_fast.comp (d.pair ((snd ts vec).comp b) s)
  have w := x.pair (saved.comp ((fst ts vs).comp b)) s
  exact ((endpoint_fast.comp (d.pair w s)).pair
    (edges_fast.comp (((fst u u).comp a).pair w s)) s).congr fun _ => rfl

variable {b : ℕ} {L : Type}

theorem edge_eq (p : Plan b L) (t : Table b L) (v : Row b) (id : ℕ) :
    edge (rounded p.bits (List.ofFn (t.solve v))) (encode p.finish t).2.1 id = p.edges t v id := by
  simp only [edge,rounded,mask,encode,List.map_ofFn,dot_ofFn,Function.comp_def,Plan.edges]
  apply Finset.sum_congr rfl
  intro i _
  cases t.stamp i <;> simp [mul_ite]

theorem endpoint_eq (c : Setup) (q : Query) (t : Table c.b c.Label) (v : Row c.b) :
    let p := c.program q
    endpoint p.bits (rounded p.bits (List.ofFn (t.solve v))) (encode p.finish t).2.1 =
      p.finish (p.blend t v) := by
  funext i
  simp only [endpoint,rounded,encode,List.map_ofFn,dot_ofFn,Function.comp_def,
    Plan.blend,Setup.program,BlockTrain.Net.tabulate_eq,Setup.cache_eq,interpolate,
    Option.isNone_none,ite_true]

theorem hit_eq (c : Setup) (q : Query) (t : Table c.b c.Label) (v : Row c.b) (cap : ℕ) :
    let p := c.program q
    hit cap p.bits (encode p.finish t) (List.ofFn (t.solve v)) =
      (p.finish (p.blend t v),List.ofFn fun i : Fin cap => p.edges t v i.val) := by
  exact Prod.ext (endpoint_eq c q t v)
    (congrArg List.ofFn (funext fun i => edge_eq (c.program q) t v i.val))

end ThreeBody.BlockLearn.Binary.Dictionary
