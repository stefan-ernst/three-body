module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Reflection
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Rational word products for TB-69. Scan from the least significant
end (transpose the constructor's cores and swap boundaries). Only the
correctness theorem sums over words. -/
@[expose] public section
namespace ThreeBody.BlockTrain

abbrev Bit := Fin 2
abbrev Digit := Bit × Bit × Bit
abbrev Word (n : ℕ) := Fin n → Digit

structure Net (n : ℕ) where
  ι : Type
  [finite : Fintype ι]
  [eq : DecidableEq ι]
  row : ι → ℚ
  step : Fin n → Digit → ι → ι → ℚ
  col : ι → ℚ

attribute [instance] Net.finite Net.eq
variable {n : ℕ}

namespace Net

def tail (a : Net (n+1)) (i : a.ι) (d : Digit) : Net n :=
  ⟨a.ι,a.step 0 d i,Fin.tail a.step,a.col⟩

def read : {n : ℕ} → Net n → Word n → ℚ
  | 0, a, _ => ∑ i, a.row i * a.col i
  | _+1, a, w => ∑ i, a.row i * read (a.tail i (w 0)) (Fin.tail w)

/-- Materialize each suffix vector. Returning a lambda over a recursive
call here would recompute an entire suffix for each incoming edge. -/
@[noinline] def tabulate {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℚ) : ι → ℚ :=
  let table := (Finset.univ : Finset ι).val.map (fun i => (i,v i))
  fun j => (table.map fun p => if p.1 = j then p.2 else 0).sum

theorem tabulate_eq {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℚ) :
    tabulate v = v := by
  funext j
  unfold tabulate
  rw [Multiset.map_map]
  change (∑ i, if i = j then v i else 0) = v j
  simp

def fold {ι : Type} [Fintype ι] [DecidableEq ι] : {n : ℕ} →
    (Fin n → ι → ι → ℚ) → (ι → ℚ) → (ι → ℚ)
  | 0, _, v => v
  | _+1, A, v =>
    let u := fold (Fin.tail A) v
    tabulate fun i => ∑ j, A 0 i j * u j

def atWord (a : Net n) (w : Word n) : ℚ :=
  let v := fold (fun l => a.step l (w l)) a.col
  ∑ i, a.row i * v i

theorem atWord_eq (a : Net n) (w : Word n) : a.atWord w = a.read w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [read]
    simp_rw [← ih]
    simp only [atWord,fold,tabulate_eq,tail,Fin.tail_def]
    rfl

def contract (a : Net n) : ℚ :=
  let v := fold (fun l i j => ∑ d, a.step l d i j) a.col
  ∑ i, a.row i * v i

theorem contract_eq (a : Net n) : a.contract = ∑ w, a.read w := by
  induction n with
  | zero => simp [contract,fold,read]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Digit)),
      Fintype.sum_prod_type]
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,read,Fin.cons_zero,Fin.tail_cons]
    simp_rw [← Finset.sum_comm (s := Finset.univ (α := a.ι)) (t := Finset.univ (α := Word n)),
      ← Finset.mul_sum,← ih]
    rw [Finset.sum_comm]
    unfold contract
    simp only [fold,tabulate_eq,tail,Fin.tail_def,Finset.sum_mul,← Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    rfl

def single (q : ℚ) : Net n := ⟨Unit,fun _ => q,fun _ _ _ _ => 1,fun _ => 1⟩
def plus (a b : Net n) : Net n :=
  ⟨a.ι ⊕ b.ι, Sum.elim a.row b.row,
    fun l d => Sum.elim (fun i => Sum.elim (a.step l d i) (fun _ => 0))
      (fun i => Sum.elim (fun _ => 0) (b.step l d i)), Sum.elim a.col b.col⟩
def times (a b : Net n) : Net n :=
  ⟨a.ι × b.ι,fun i => a.row i.1 * b.row i.2,
    fun l d i j => a.step l d i.1 j.1 * b.step l d i.2 j.2,
    fun i => a.col i.1 * b.col i.2⟩
def map (a : Net n) (f : Digit → Digit) : Net n :=
  ⟨a.ι,a.row,fun i d => a.step i (f d),a.col⟩

@[simp] theorem read_single (q : ℚ) (w : Word n) : (single q).read w = q := by
  induction n generalizing q with
  | zero =>
    rw [read]
    change (∑ _ : Unit, q * 1) = q
    simp
  | succ n ih =>
    rw [read]
    change (∑ _ : Unit, q * (single 1).read (Fin.tail w)) = q
    simp [ih]

theorem read_zero (a : Net n) (h : ∀ i, a.row i = 0) (w : Word n) : a.read w = 0 := by
  cases n <;> simp [read,h]

def skip (a : Net (n+1)) : Net n := ⟨a.ι,fun _ => 0,Fin.tail a.step,a.col⟩

@[simp] theorem read_plus (a b : Net n) (w : Word n) :
    (a.plus b).read w = a.read w + b.read w := by
  induction n with
  | zero =>
    simp only [read]
    change (∑ i : a.ι ⊕ b.ι, Sum.elim a.row b.row i * Sum.elim a.col b.col i) = _
    rw [Fintype.sum_sum_type]
    rfl
  | succ n ih =>
    simp only [read]
    change (∑ i : a.ι ⊕ b.ι, Sum.elim a.row b.row i *
      ((a.plus b).tail i (w 0)).read (Fin.tail w)) = _
    rw [Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      change a.row i * ((a.tail i (w 0)).plus b.skip).read (Fin.tail w) = _
      rw [ih, read_zero b.skip (fun _ => rfl),add_zero]
    · refine Finset.sum_congr rfl fun i _ => ?_
      change b.row i * (a.skip.plus (b.tail i (w 0))).read (Fin.tail w) = _
      rw [ih, read_zero a.skip (fun _ => rfl),zero_add]

@[simp] theorem read_times (a b : Net n) (w : Word n) :
    (a.times b).read w = a.read w * b.read w := by
  induction n with
  | zero =>
    simp only [read]
    change (∑ i : a.ι × b.ι, a.row i.1 * b.row i.2 * (a.col i.1 * b.col i.2)) = _
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_mul_mul_comm ..
  | succ n ih =>
    simp only [read]
    change (∑ i : a.ι × b.ι, a.row i.1 * b.row i.2 *
      ((a.times b).tail i (w 0)).read (Fin.tail w)) = _
    rw [Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change a.row i * b.row j *
      ((a.tail i (w 0)).times (b.tail j (w 0))).read (Fin.tail w) = _
    rw [ih,mul_mul_mul_comm]

@[simp] theorem read_map (a : Net n) (f : Digit → Digit) (w : Word n) :
    (a.map f).read w = a.read (f ∘ w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [read]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (a.row i * ·) (ih (a.tail i (f (w 0))) (Fin.tail w))

def energy (a : Net n) := (a.times a).contract

theorem energy_eq (a : Net n) : a.energy = ∑ w, a.read w ^ 2 := by
  simp [energy,contract_eq,sq]

theorem pointwise (a : Net n) (w : Word n) : a.read w ^ 2 ≤ a.energy := by
  rw [energy_eq]
  exact Finset.single_le_sum (f := fun w => a.read w ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ w)

end Net

def binary : (n i : ℕ) → Fin n → Bit
  | 0, _ => Fin.elim0
  | n+1, i => Fin.cons ⟨i%2,by omega⟩ (binary n (i/2))

def word (n i j k : ℕ) : Word n :=
  fun l => (binary n i l,binary n j l,binary n k l)

def machine (step : Digit → Bit → Bit → ℚ) (start : Bit) : Net n :=
  ⟨Bit,fun i => if i = start then 1 else 0,fun _ => step,fun i => if i = 0 then 1 else 0⟩

theorem read_empty (step : Digit → Bit → Bit → ℚ) (c : Bit) (w : Word 0) :
    (machine step c).read w = if c = 0 then 1 else 0 := by
  rw [Net.read]
  change (∑ i : Bit, (if i = c then (1:ℚ) else 0) * (if i = 0 then 1 else 0)) = _
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem read_first (step : Digit → Bit → Bit → ℚ) (start : Bit) (w : Word (n+1)) :
    (machine step start).read w =
      ((machine step start).tail start (w 0)).read (Fin.tail w) := by
  rw [Net.read]
  change (∑ i : Bit, (if i = start then (1:ℚ) else 0) *
    ((machine step start).tail i (w 0)).read (Fin.tail w)) = _
  simp

theorem read_step (step : Digit → Bit → Bit → ℚ) (start : Bit) (w : Word (n+1)) :
    (machine step start).read w = ∑ j, step (w 0) start j *
      (machine step j).read (Fin.tail w) := by
  rw [read_first]
  cases n with
  | zero => simp_rw [read_empty]; rw [Net.read]; rfl
  | succ n =>
    simp_rw [read_first]
    rw [Net.read]
    rfl

def leStep (d : Digit) (c j : Bit) : ℚ :=
  if j = (if d.1.val < d.2.1.val + c.val then 1 else 0) then 1 else 0

def nextStep (d : Digit) (c j : Bit) : ℚ :=
  if d.2.1.val = (d.2.2.val + c.val)%2 then
    if j = (if 2 ≤ d.2.2.val + c.val then 1 else 0) then 1 else 0
  else 0

theorem read_le (i j k : ℕ) (hi : i < 2^n) (hj : j < 2^n) (c : Bit) :
    (machine leStep c).read (word n i j k) = if j + c.val ≤ i then 1 else 0 := by
  induction n generalizing i j k c with
  | zero =>
    have : i = 0 := by simpa using hi
    have : j = 0 := by simpa using hj
    subst i j
    simp [read_empty]
  | succ n ih =>
    rw [pow_succ] at hi hj
    rw [read_step]
    have e : Fin.tail (word (n+1) i j k) = word n (i/2) (j/2) (k/2) := by
      funext l; simp [Fin.tail_def,word,binary]
    rw [e]
    simp only [leStep,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [ih _ _ _ (by omega) (by omega)]
    simp only [word,binary,Fin.cons_zero]
    split <;> split <;> split <;> first | rfl | omega

theorem read_next (i j k : ℕ) (hj : j < 2^n) (hk : k < 2^n) (c : Bit) :
    (machine nextStep c).read (word n i j k) = if k + c.val = j then 1 else 0 := by
  induction n generalizing i j k c with
  | zero =>
    have : j = 0 := by simpa using hj
    have : k = 0 := by simpa using hk
    subst j k
    simp [read_empty]
  | succ n ih =>
    rw [pow_succ] at hj hk
    rw [read_step]
    have e : Fin.tail (word (n+1) i j k) = word n (i/2) (j/2) (k/2) := by
      funext l; simp [Fin.tail_def,word,binary]
    rw [e]
    simp only [nextStep,word,binary,Fin.cons_zero]
    split
    · simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      rw [ih (i/2) (j/2) (k/2) (by omega) (by omega)]
      split <;> split <;> split <;> first | rfl | omega
    · simp [show k + c.val ≠ j by omega]

end ThreeBody.BlockTrain
