module
public import ThreeBody.PredictionDigits

/-! TB-73 / TB-70. Enumerate precisely the learner's clipped feature
row from the trial input and the current start, including bad budgets. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Dictionary
open Wire Fast Binary.Dense BlockArc BlockCheck Trial

theorem box_fast : Fast data unary (fun x => x.1.1.box) :=
  (snd Scan.unary unary).comp ((snd twice Budget.two).comp pairFields)

theorem budgets : Fast data Budget.four
    (fun x => ((x.1.1.d,x.1.1.A),(x.1.1.l,x.1.1.B))) := by
  have f : Fast Budget.setup Budget.four (fun c => ((c.d,c.A),(c.l,c.B))) := by
    obtain ⟨a,p,h⟩ := snd (twice.pair twice) Budget.four
    exact ⟨a,p,fun c => h (((c.n,c.u),(c.depth,c.box)),((c.d,c.A),(c.l,c.B)))⟩
  exact f.comp Trial.setup

theorem deg_fast : Fast data unary (fun x => x.1.1.deg) := by
  have d := (fst Scan.unary Scan.unary).comp ((fst twice twice).comp budgets)
  have l := (fst Scan.unary Scan.unary).comp ((snd twice Budget.two).comp budgets)
  exact plus scan d (times scan l d)

theorem width_fast : Fast data unary (fun x => x.1.1.b) :=
  power scan (succ.comp deg_fast) 21

theorem dummy_fast : Fast data unary (fun x => x.1.1.a) := by
  have a := (fst twice twice).comp budgets
  have b := (snd twice Budget.two).comp budgets
  have d := (fst Scan.unary Scan.unary).comp a
  have A := (snd Scan.unary unary).comp a
  have l := (fst Scan.unary Scan.unary).comp b
  have B := (snd Scan.unary unary).comp b
  have k := const scan unary 21
  have h := plus scan (plus scan (plus scan A B)
    (times scan l (plus scan A (times scan k (succ.comp d))))) (times scan k (succ.comp l))
  exact plus scan h (times scan (const scan unary 6) (times scan (const scan unary 2) precision))

theorem cap_fast : Fast data unary (fun x => x.1.1.cap) :=
  succ.comp (plus scan (times scan width_fast width_fast) (times scan dummy_fast width_fast))

theorem first_store : Fast data store (fun x =>
    let c := x.1.1
    let p := c.program x.2
    encode p.finish (Table.initial (b := c.b) c.a p.zero)) := by
  refine (init_fast.comp (width_fast.pair dummy_fast scan)).congr fun x => ?_
  exact init_eq _ _ _ _ rfl

theorem product {α ι : Type} {w : Wire α} (s : Scan w) (t : Finset ι) {u : α → ι → ℚ}
    (h : ∀ i, Fast w rat (fun x => u x i)) : Fast w rat (fun x => ∏ i ∈ t, u x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using const s rat 1
  | @insert i t hi ih =>
    exact ((h i).qmul ih s).congr fun x => (Finset.prod_insert hi).symm

def monomial (c : Setup) (x : Start) (j : ℕ) :=
  ∏ i : Coord, (c.clip x i / 2^c.box)^(j/(c.deg+1)^(number i).val % (c.deg+1))

theorem monomial_eq (c : Setup) (x : Start) (j : Fin c.b) :
    monomial c x j.val = features c.box c.deg (c.clip x) j := rfl

theorem monomial_fast : Fast (unary.pair (data.pair state)) rat
    (fun p => monomial p.2.1.1.1 p.2.2 p.1) := by
  have r := scan.pair state_scan
  have s := Scan.unary.pair r
  have p := snd Scan.unary (data.pair state)
  have a := (fst scan state_scan).comp p
  have scale := powTwo.comp (box_fast.comp a)
  have radix := succ.comp (deg_fast.comp a)
  unfold monomial
  apply product s
  intro i
  have e := digit s (fst Scan.unary r) radix (number i).val
  have z := (atIndex Scan.rat number i).comp (Trial.clip.comp p)
  exact (Fraction.power.comp (e.pair (z.qdiv scale s) s)).congr fun _ => rfl

theorem row_fast : Fast (data.pair state) vec (fun x =>
    List.ofFn ((x.1.1.1.program x.1.2).row x.2)) := by
  have s := scan.pair state_scan
  have a := const (Scan.unary.pair s) rat 1
  have b := const (Scan.unary.pair s) rat (-1)
  have step := b.qmax (a.qmin monomial_fast (Scan.unary.pair s)) (Scan.unary.pair s)
  refine (generate s Scan.rat (width_fast.comp (fst scan state_scan)) step).congr ?_
  intro p
  simp only [Plan.row,Setup.program,unitRow,BlockTrain.Net.tabulate_eq,monomial_eq]

end ThreeBody.BlockLearn.Binary.Dictionary
