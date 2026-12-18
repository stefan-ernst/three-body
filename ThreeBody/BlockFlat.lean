module
public import ThreeBody.BlockProduct
public import ThreeBody.BlockSlack
import Mathlib.Tactic.Ring

/-! TB-70. Product arithmetic returning actual finite `Column`s.
Eliminate the auxiliary predecessor address one binary layer at a
time. This operation never queries the previous cell by recursion. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Flat
open BlockTrain BlockColumns
variable {n w : ℕ}

def reindex (a : Net n) (e : Fin w ≃ a.ι) : Net n :=
  ⟨Fin w,a.row ∘ e,fun l d i j => a.step l d (e i) (e j),a.col ∘ e⟩

theorem reindex_eq (a : Net n) (e : Fin w ≃ a.ι) (s : Word n) :
    (reindex a e).read s = a.read s := by
  induction n with
  | zero =>
    rw [Net.read,Net.read]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  | succ n ih =>
    rw [Net.read,Net.read]
    refine Fintype.sum_equiv e _ _ fun i => ?_
    exact congrArg (a.row (e i) * ·) (ih (a.tail (e i) (s 0)) e (Fin.tail s))

def pack (a : Net n) (e : Fin w ≃ a.ι) : Column n :=
  ⟨w,a.col ∘ e,fun l x y i j => a.step l.rev (x,y,0) (e j) (e i),a.row ∘ e⟩

def dropThird (s : Word n) : Word n := fun l => ((s l).1,(s l).2.1,0)

theorem pack_eq (a : Net n) (e : Fin w ≃ a.ι) (s : Word n) :
    (pack a e).net.read s = a.read (dropThird s) := by
  rw [← reindex_eq a e]
  have eq : (pack a e).net = (reindex a e).map (fun d => (d.1,d.2.1,0)) := by
    simp only [pack,Column.net,Net.map,reindex,Fin.rev_rev]
    rfl
  rw [eq,Net.read_map]
  rfl

def val (a : Column n) (i j : ℕ) := a.net.read (word n i j 0)

theorem zero_bit (k : Fin n) : binary n 0 k = 0 := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    cases k using Fin.cases with
    | zero => rfl
    | succ k => simpa [binary] using ih k

theorem pack_val (a : Net n) (e : Fin w ≃ a.ι) (i j : ℕ) :
    val (pack a e) i j = a.read (word n i j 0) := by
  rw [val,pack_eq,show dropThird (word n i j 0) = word n i j 0 by
    funext l; simp [dropThird,word,zero_bit]]

def const (r : ℚ) : Column n := pack (Net.single r) finOneEquiv
def add (a b : Column n) := pack (a.net.plus b.net) (finSumFinEquiv (m := a.width) (n := b.width)).symm
def mul (a b : Column n) := pack (a.net.times b.net) (finProdFinEquiv (m := a.width) (n := b.width)).symm
def scale (r : ℚ) (a : Column n) := mul (const r) a
def target (a : Column n) :=
  pack (a.net.map (fun d => (0,d.1,0))) (Equiv.refl (Fin a.width))
def source (a : Column n) :=
  pack (a.net.map (fun d => (0,d.2.1,0))) (Equiv.refl (Fin a.width))

variable (i j : ℕ) (a b : Column n)

@[simp] theorem val_const (r : ℚ) : val (const (n := n) r) i j = r := by
  erw [const,pack_val,Net.read_single]
@[simp] theorem val_add : val (add a b) i j = val a i j + val b i j := by
  erw [add,pack_val,Net.read_plus]; rfl
@[simp] theorem val_mul : val (mul a b) i j = val a i j * val b i j := by
  erw [mul,pack_val,Net.read_times]; rfl
@[simp] theorem val_scale (r : ℚ) : val (scale r a) i j = r * val a i j := by
  simp [scale]

@[simp] theorem val_target : val (target a) i j = val a 0 i := by
  erw [target,pack_val,Net.read_map,val]
  congr 1
  funext k
  simp [word,zero_bit]
@[simp] theorem val_source : val (source a) i j = val a 0 j := by
  erw [source,pack_val,Net.read_map,val]
  congr 1
  funext k
  simp [word,zero_bit]

def eliminate (N : Net n) : Net n :=
  ⟨N.ι,N.row,fun l d i j => ∑ k : Bit, N.step l (d.1,d.2.1,k) i j,N.col⟩

def third (s : Word n) (u : Fin n → Bit) : Word n :=
  fun l => ((s l).1,(s l).2.1,u l)

theorem eliminate_tail (N : Net (n+1)) (v : N.ι) (d : Digit) (s : Word n) :
    ((eliminate N).tail v d).read s =
      ∑ k : Bit, (eliminate (N.tail v (d.1,d.2.1,k))).read s := by
  cases n <;> simp only [Net.read,Net.tail,eliminate,Finset.sum_mul] <;>
    rw [Finset.sum_comm] <;> rfl

theorem eliminate_eq (N : Net n) (s : Word n) :
    (eliminate N).read s = ∑ u, N.read (third s u) := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique]
    rfl
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bit)),Fintype.sum_prod_type]
    simp only [Net.read]
    change (∑ v : N.ι, N.row v * ((eliminate N).tail v (s 0)).read (Fin.tail s)) = _
    simp_rw [eliminate_tail,ih,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp [third,Fin.consEquiv,Fin.tail_def]
    exact Or.inl rfl

def previous (a : Column n) : Column n :=
  pack (eliminate ((machine nextStep 1).times (a.net.map fun d => (0,d.2.2,0))))
    (finProdFinEquiv (m := 2) (n := a.width)).symm

theorem previous_eq (hj : j < 2^n) :
    val (previous a) i j = if j = 0 then 0 else val a 0 (j-1) := by
  erw [previous,pack_val,eliminate_eq]
  have eval (k : ℕ) (hk : k < 2^n) :
      ((machine nextStep 1).times (a.net.map fun d => (0,d.2.2,0))).read
        (third (word n i j 0) (binary n k)) =
      if k+1 = j then val a 0 k else 0 := by
    rw [show third (word n i j 0) (binary n k) = word n i j k from rfl,
      Net.read_times,read_next _ _ _ hj hk,Net.read_map]
    have e : (fun d : Digit => (0,d.2.2,0)) ∘ word n i j k = word n 0 k 0 := by
      funext l; simp [word,zero_bit]
    rw [e]
    simp [val]
  by_cases hz : j = 0
  · rw [ite_eq_left hz]
    refine Finset.sum_eq_zero fun u _ => ?_
    obtain ⟨k,hk,rfl⟩ := BlockCheck.encode u
    rw [eval _ hk,ite_eq_right (by omega)]
  rw [ite_eq_right hz,Finset.sum_eq_single (binary n (j-1)),eval _ (by omega),
    ite_eq_left (by omega)]
  · intro u _ ne
    obtain ⟨k,hk,rfl⟩ := BlockCheck.encode u
    rw [eval _ hk,ite_eq_right (by intro e; exact ne (by rw [show j-1 = k by omega]))]
  · simp

end ThreeBody.BlockLearn.Flat
