module
public import ThreeBody.BlockCombinators

/-! TB-70. Filter and remove duplicates with charged equality tests.
The folded list is always a sublist of the original input. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Fast
open Wire Polynomial
variable {α β : Type} {w : Wire α} {v : Wire β}

theorem sublistLen {a b : List α} (h : a.Sublist b) (w : Wire α) :
    w.list.len a ≤ w.list.len b := by
  rw [list_len,list_len]
  exact Nat.add_le_add (Nat.succ_le_succ h.length_le)
    ((h.map w.len).sum_le_sum (fun _ _ => Nat.zero_le _))

theorem retain [Inhabited α] (s : Scan w) (t : Scan v)
    {keep : (α × β) × List α → Bool}
    (h : Fast ((w.pair v).pair w.list) bit keep)
    {f : List α × β → List α} (nil : ∀ y, f ([],y) = [])
    (step : ∀ a l y, f (a::l,y) =
      if keep ((a,y),f (l,y)) then a::f (l,y) else f (l,y)) :
    Fast (w.list.pair v) w.list f := by
  have r := s.pair t
  have b := Fast.ite (r.pair s.list) h ((cons s).comp ((fst s t).left w.list)) (snd r w.list)
  refine onList s t s.list (identity _) (fun _ => le_rfl) (const t w.list []) b
    (fun y => (nil y).symm) (fun a l y => (step a l y).symm) X ?_
  intro l y
  rw [eval_X,pair_len]
  refine (sublistLen ?_ w).trans (Nat.le_add_right ..)
  induction l with
  | nil => rw [nil]
  | cons a l ih => rw [step]; split
                   · exact .cons_cons a ih
                   · exact .cons a ih

theorem filterWith [Inhabited α] (s : Scan w) (t : Scan v) {f : α × β → Bool}
    (h : Fast (w.pair v) bit f) :
    Fast (w.list.pair v) w.list (fun p => p.1.filter (fun a => f (a,p.2))) := by
  refine retain s t (h.comp (fst (s.pair t) s.list)) (fun _ => rfl) ?_
  intros; rw [List.filter_cons]

theorem filterList [Inhabited α] (s : Scan w) {f : α → Bool} (h : Fast w bit f) :
    Fast w.list w.list (List.filter f) :=
  (filterWith s Scan.bit (h.comp (fst s Scan.bit))).comp
    ((identity w.list).pair (const s.list bit true) s.list)

theorem allBits : Fast bit.list bit (fun l => l.all id) := by
  have b := branch (identity bit) (const Scan.bit bit false)
  have r := onList (f := fun p : List Bool × Bool => p.1.all id) Scan.bit Scan.bit Scan.bit
    (identity bit) (fun _ => le_rfl) (const Scan.bit bit true)
    (b.comp ((fst Scan.bit Scan.bit).left bit)) (fun _ => rfl)
    (by rintro (_|_) l y <;> simp) 1 (fun _ _ => by rw [eval_one]; exact le_rfl)
  exact r.comp ((identity bit.list).pair (const Scan.bit.list bit true) Scan.bit.list)

theorem allWith [Inhabited α] (s : Scan w) (t : Scan v) {f : α × β → Bool}
    (h : Fast (w.pair v) bit f) :
    Fast (w.list.pair v) bit (fun p => p.1.all (fun a => f (a,p.2))) := by
  refine (allBits.comp (mapWith s t Scan.bit h)).congr ?_
  intro p; simp

theorem dedup [Inhabited α] [DecidableEq α] (s : Scan w)
    (eq : Fast (w.pair w) bit (fun p => decide (p.1 = p.2))) :
    Fast w.list w.list List.dedup := by
  have ne := Fast.ite (s.pair s) eq (const (s.pair s) bit false) (const (s.pair s) bit true)
  have test := allWith s s ne
  have r := s.pair Scan.bit
  have u := r.pair s.list
  have check := test.comp ((snd r w.list).pair ((fst s Scan.bit).comp (fst r s.list)) u)
  have d : Fast (w.list.pair bit) w.list (fun p => p.1.dedup) := by
    refine retain s Scan.bit check (fun _ => rfl) ?_
    intro a l _
    dsimp only
    rw [List.dedup_cons']
    by_cases e : a ∈ l
    · simp [e,List.all_eq_true]
    · simp [e,List.all_eq_true]
  exact d.comp ((identity w.list).pair (const s.list bit true) s.list)

theorem unaryEq : Fast (unary.pair unary) bit (fun p => decide (p.1 = p.2)) := by
  have s := Scan.unary.pair Scan.unary
  have x := fst Scan.unary Scan.unary
  have y := snd Scan.unary unary
  have no := const s bit false
  refine (Fast.ite s (lt s x y) no (Fast.ite s (lt s y x) no (const s bit true))).congr ?_
  intro p
  simp only [decide_eq_true_eq]
  split_ifs
  · exact (decide_eq_false (by omega)).symm
  · exact (decide_eq_false (by omega)).symm
  · exact (decide_eq_true (by omega)).symm

theorem castUnary : Fast unary rat (fun n => (n : ℚ)) := by
  have h : Fast unary nat (fun n => n) := by
    refine recur Scan.unary (identity _) pred (const Scan.unary nat 0)
      (Mag.inc.comp (fst Scan.nat Scan.unary)) ?_ ?_ ?_ (2*X) ?_
    · intro n h; simp only [unary_len,Nat.pred_eq_sub_one]; omega
    · intro n h; exact h.symm
    · intro n h; dsimp only; rw [Nat.pred_eq_sub_one]; omega
    · intro n; rw [nat_len,eval_mul,eval_ofNat,eval_X,unary_len]
      have : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
      omega
  exact asRat Scan.unary h

end ThreeBody.BlockLearn.Binary.Fast
