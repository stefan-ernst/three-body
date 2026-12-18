module
public import ThreeBody.BlockCoreOps

/-! TB-70. Exact line products and both endpoint corrections. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Dense
open Wire Fast BlockColumns

abbrev Entry := ℕ × Core
def entry := unary.pair core
theorem es : Scan entry := Scan.unary.pair cs
theorem exponent : Fast entry unary Prod.fst := fst Scan.unary cs
theorem payload : Fast entry core Prod.snd := snd Scan.unary core

def prod (a b : Entry) : Entry := (a.1+b.1,multiply a.2 b.2)
def outer (a b : Entry) := (a.1,b.1,multiply (subst (fun d => (0,d.1,0)) a.2)
  (subst (fun d => (0,d.2.1,0)) b.2))
def collect (v : ℚ) (n : ℕ) (l : Terms) :=
  (l.map fun a => scale (v^a.1) a.2).foldr plus (fixed n 0)
def correction (n : ℕ) (l : Terms) :=
  plus (prev (collect 1 n l)) (scale (-1) (multiply (prev (fixed n 1)) (collect 0 n l)))
def repair (n : ℕ) (l : Terms) : Terms :=
  let d := correction n l
  (0,d)::(1,scale (-1) d)::l

theorem prod_fast : Fast (terms.pair terms) terms (fun p => Fast.cross prod p.1 p.2) := by
  have a := Fast.add.comp (exponent.parallel exponent es)
  have b := multiply_fast.comp (payload.parallel payload es)
  apply crossWith es es es
  exact (a.pair b (es.pair es)).congr fun _ => Prod.ext (add_comm ..) rfl

theorem outer_fast : Fast (terms.pair terms) kernels (fun p => Fast.cross outer p.1 p.2) := by
  have s := es.pair es
  have a := (subst_fast (fun d => (0,d.1,0))).comp payload
  have b := (subst_fast (fun d => (0,d.2.1,0))).comp payload
  have c := multiply_fast.comp (a.parallel b es)
  apply crossWith es es (Scan.unary.pair es)
  exact ((exponent.comp (fst es es)).pair ((exponent.comp (snd es entry)).pair c s) s).congr
    fun _ => rfl

theorem collect_fast (v : ℚ) : Fast (unary.pair terms) core
    (fun p => collect v p.1 p.2) := by
  have s := Scan.unary.pair ts
  have q := Fraction.power.comp (exponent.pair (const es rat v) es)
  have l := (mapList es cs (scale_fast.comp (q.pair payload es))).comp (snd Scan.unary terms)
  have a := fixed_fast.comp ((fst Scan.unary ts).pair (const s rat 0) s)
  exact (sums_fast.comp (l.pair a s)).congr fun _ => rfl

theorem repair_fast : Fast (unary.pair terms) terms (fun p => repair p.1 p.2) := by
  have s := Scan.unary.pair ts
  have a := prev_fast.comp (fixed_fast.comp ((fst Scan.unary ts).pair (const s rat 1) s))
  have b := multiply_fast.comp (a.pair (collect_fast 0) s)
  have neg := const s rat (-1)
  have d := plus_fast.comp ((prev_fast.comp (collect_fast 1)).pair
    (scale_fast.comp (neg.pair b s)) s)
  have h := (const s unary 1).pair (scale_fast.comp (neg.pair d s)) s
  have l := (cons es).comp (h.pair (snd Scan.unary terms) s)
  exact ((cons es).comp (((const s unary 0).pair d s).pair l s)).congr fun _ => rfl

variable {n : ℕ}
theorem prod_eq (p q : Line n) :
    Fast.cross prod (expandLine p) (expandLine q) = expandLine (Flat.times p q) := by
  simp only [Fast.cross,prod,expandLine,Flat.times,List.flatMap_map,List.map_flatMap,
    List.map_map,Function.comp_def,multiply_eq]
theorem outer_eq (p q : Line n) :
    Fast.cross outer (expandLine p) (expandLine q) = expandKernel (Flat.outer p q) := by
  simp only [Fast.cross,outer,expandLine,expandKernel,Flat.outer,List.flatMap_map,List.map_flatMap,
    List.map_map,Function.comp_def,subst_eq,multiply_eq,Flat.target,Flat.source]
theorem collect_eq (v : ℚ) (p : Line n) : collect v n (expandLine p) = expand (Flat.collect v p) := by
  induction p with
  | nil => exact fixed_eq _
  | cons a l ih =>
    change plus (scale (v^a.1) (expand a.2)) (collect v n (expandLine l)) = _
    rw [ih,scale_eq,plus_eq,Flat.collect]
theorem repair_eq (p : Line n) : repair n (expandLine p) = expandLine (Flat.repair p) := by
  have h : correction n (expandLine p) = expand (Flat.correction p) := by
    rw [correction,collect_eq,collect_eq,fixed_eq,prev_eq,prev_eq,multiply_eq,scale_eq,plus_eq]; rfl
  simp only [repair,h,scale_eq]; rfl

end ThreeBody.BlockLearn.Binary.Dense
