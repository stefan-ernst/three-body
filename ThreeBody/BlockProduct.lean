module
public import ThreeBody.BlockCompile
public import ThreeBody.BlockDifference
import Mathlib.Tactic.Ring

/-! Bridge the MSB-first learned trace to the exact columns consumed by
TB-69. The transpose and reversal inside `Column.net` are significant. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Setup
open BlockArc BlockCheck BlockTrain BlockColumns
variable {c : Setup} {n w : ℕ}

theorem snoc (A : Fin (n+1) → Fin w → Fin w → ℚ) (v : Row w) :
    Net.fold A v = Net.fold (fun i : Fin n => A i.castSucc)
      (fun j => dot (A (Fin.last n) j) v) := by
  induction n with
  | zero =>
    simp only [Net.fold,Net.tabulate_eq]
    rfl
  | succ n ih =>
    rw [Net.fold,Net.tabulate_eq,ih,Net.fold,Net.tabulate_eq]
    rfl

def digits (s : Fin n → Bit) := List.ofFn fun i => decide (s i.rev = 1)

def layers (G : c.Graph) (s : Fin n → Bit) :=
  fun i : Fin n => fun a b : Fin c.cap => G i.val b.val (decide (s i = 1)) a

theorem reversed (G : c.Graph) (v : Row c.cap) (s : Fin n → Bit) :
    (∑ i, Net.fold (layers G s) v i) = dot v (read G (digits s)) := by
  induction n generalizing v with
  | zero => simp [Net.fold,dot,digits,read]
  | succ n ih =>
    have eq : digits s = decide (s (Fin.last n) = 1) ::
        digits (fun i : Fin n => s i.castSucc) := by
      rw [digits,List.ofFn_succ]
      simp only [Fin.rev_zero,Fin.rev_succ,digits]
    rw [snoc,eq,read,show (digits (fun i : Fin n => s i.castSucc)).length = n from
      List.length_ofFn]
    change (∑ i, Net.fold (layers G (fun j : Fin n => s j.castSucc))
      (fun j => dot (layers G s (Fin.last n) j) v) i) = _
    rw [ih]
    simp only [layers,dot,Fin.val_last,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

def column (o : c.Output) (t : Tree c.Label) : Column c.n where
  width := c.cap
  row := enter o c.n t
  step := fun i _ bit a b => bank o c.n t i.rev.val a.val (decide (bit = 1)) b
  col := fun _ => 1

theorem column_eq (o : c.Output) (t : Tree c.Label) (w : Word c.n) :
    (column o t).net.read w =
      dot (enter o c.n t) (read (bank o c.n t) (digits fun i => (w i).2.1)) := by
  rw [← Net.atWord_eq,← reversed]
  simp only [Net.atWord,Column.net,column,Fin.rev_rev,one_mul]
  rfl

def address (n i : ℕ) := digits (binary n i)

theorem address_succ (i : ℕ) :
    address (n+1) i = address n (i/2) ++ [decide (i%2 = 1)] := by
  rw [address,digits,List.ofFn_succ',List.concat_eq_append]
  simp only [Fin.rev_castSucc,Fin.rev_last,binary,Fin.cons_succ,Fin.cons_zero,address,digits]
  have eq : (⟨i%2,by omega⟩ : Bit) = 1 ↔ i%2 = 1 := by rw [← Fin.val_inj]; rfl
  simp [eq]

theorem append_tick (w : List Bool) (b : Bool) (h : w.length = n) :
    ticks 0 (n+1) (w ++ [b]) = 2*ticks 0 n w + (if b then 1 else 0) := by
  induction w generalizing n with
  | nil =>
    obtain rfl := h.symm
    cases b <;> simp [ticks]
  | cons a w ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have e := ih (Nat.succ.inj h)
      conv_rhs => rw [ticks]
      rw [List.cons_append,ticks,List.tail_cons,e]
      cases a <;> simp [pow_succ]
      omega

theorem address_tick (i : ℕ) (hi : i < 2^n) : ticks 0 n (address n i) = i := by
  induction n generalizing i with
  | zero => simp [ticks]; omega
  | succ n ih =>
    rw [pow_succ] at hi
    rw [address_succ,append_tick _ _ (show (address n (i/2)).length = n from List.length_ofFn),
      ih _ (by omega)]
    simp only [decide_eq_true_eq]
    split <;> omega

theorem compiled (o : c.Output) (q : Query) (x : Start) (i : ℕ) :
    (column o (c.build q x)).net.read (word c.n 0 i 0) =
      (c.build q x).out (address c.n i, some o.1, o.2) := by
  rw [column_eq]
  exact read_build o q x _ List.length_ofFn

theorem state_column {F : c.Data} {q : Query} (h : F.Bounds q) (hu : 0 < c.u)
    (apart : ∀ i j, i ≠ j → 0 < q.square i j) (o : c.Output) (i : ℕ) (hi : i < 2^c.n) :
    |((column o (c.batch q).center).net.read (word c.n 0 i 0):ℝ) -
      MvPolynomial.eval (F.mesh i) (F.localPoly o.1 o.2)| ≤ 2 * ulp (10*c.u) := by
  have e := Data.state h hu apart (address c.n i,some o.1,o.2)
  have m := h.along 0 i (by simpa using hi.le)
  rw [zero_add] at m
  simp only [Data.label,extra,Option.isSome_some,ite_true,address_tick i hi,m,Data.observe] at e
  unfold batch at *
  rw [compiled]
  exact e

end ThreeBody.BlockLearn.Setup
