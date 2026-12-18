module
public import ThreeBody.BlockInner
public import ThreeBody.BlockFilter

/-! TB-70. Sparse keys and lookup of all terms at a key. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Tensor
open Wire Fast BlockTrain BlockArc

abbrev Term := Power × Train
abbrev Series := List Term
def exps := unary.indexed number
def power := unary.pair (unary.pair exps)
def term := power.pair train
def series := term.list
theorem scanE : Scan exps := indexed_scan Scan.unary number
theorem scanP : Scan power := Scan.unary.pair (Scan.unary.pair scanE)
theorem scanA : Scan term := scanP.pair scanT
theorem scanS : Scan series := scanA.list

theorem u : Fast power unary Prod.fst := fst Scan.unary (Scan.unary.pair scanE)
theorem v : Fast power unary (fun e => e.2.1) :=
  (fst Scan.unary scanE).comp (snd Scan.unary (unary.pair exps))
theorem ex : Fast power exps (fun e => e.2.2) :=
  (snd Scan.unary exps).comp (snd Scan.unary (unary.pair exps))
theorem coord (i : Coord) : Fast power unary (fun e => e.2.2 i) :=
  (atIndex Scan.unary number i).comp ex
theorem key : Fast term power Prod.fst := fst scanP scanT
theorem network : Fast term train Prod.snd := snd scanP train

theorem powerPlus : Fast (power.pair power) power (fun p => p.1+p.2) := by
  have s := scanP.pair scanP
  have inc {f : Power → ℕ} (h : Fast power unary f) :
      Fast (power.pair power) unary (fun p => f p.1 + f p.2) :=
    (Fast.add.comp (h.parallel h scanP)).congr fun _ => add_comm ..
  have z := tabIndex (f := fun p : Power × Power => fun i => p.1.2.2 i+p.2.2.2 i)
    s number (fun i => inc (coord i))
  exact ((inc u).pair ((inc v).pair z s) s).congr fun _ => rfl

theorem powerEq : Fast (power.pair power) bit (fun p => decide (p.1 = p.2)) := by
  have s := scanP.pair scanP
  have eq {f : Power → ℕ} (h : Fast power unary f) :
      Fast (power.pair power) bit (fun p => decide (f p.1 = f p.2)) :=
    unaryEq.comp (h.parallel h scanP)
  have z := Fast.all (P := fun p : Power × Power => fun i => p.1.2.2 i = p.2.2.2 i)
    s (fun i => eq (coord i))
  refine (both (eq u) (both (eq v) z s) s).congr ?_
  intro p; exact decide_eq_decide.mpr (by simp only [Prod.ext_iff,funext_iff])

def keys (p : Series) := (p.map Prod.fst).dedup
def select (p : Series) (e : Power) :=
  (p.filter (fun t => decide (e = t.1))).map Prod.snd
theorem keys_fast : Fast series power.list keys :=
  (dedup scanP powerEq).comp (mapList scanA scanP key)
theorem select_fast : Fast (series.pair power) train.list (fun p => select p.1 p.2) := by
  have eq := powerEq.comp ((Pass.swap scanP scanP).comp (key.left power))
  exact ((mapList scanA scanT network).comp (filterWith scanA scanP eq)).congr fun _ => rfl

def masked (m : Train) (p : Series) (e : Power) :=
  (select p e).map (fun x => times m x)
def gram (l : List Train) := (Fast.cross inner l l).sum

theorem masked_fast : Fast ((series.pair power).pair train) train.list
    (fun p => masked p.2 p.1.1 p.1.2) :=
  ((mapWith scanT scanT scanT (times_fast.comp (Pass.swap scanT scanT))).comp
    (select_fast.left train)).congr fun _ => rfl
theorem gram_fast : Fast train.list rat gram := by
  have a := crossWith scanT scanT Scan.rat inner_fast
  exact (Dense.sum_fast.comp (a.comp (dup scanT.list))).congr fun _ => rfl

end ThreeBody.BlockLearn.Binary.Tensor
