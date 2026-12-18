module
public import ThreeBody.BlockBits
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-70. Rational height through the verifier's tabulated fold.
Clear denominators once across the input entries. Each subsequent
contraction increases the grid exponent by just one, independently
of the number of summands. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Fold
open BlockTrain
variable {ι : Type} [Fintype ι] {n h k d : ℕ}

theorem clear (f : ι → ℚ) (hf : ∀ i, Bits h (f i)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2^(h*Fintype.card ι) ∧ ∀ i, Grid d h (f i) := by
  refine ⟨∏ i, (f i).den,Finset.prod_pos fun _ _ => Rat.den_pos _,?_,
    fun i => ⟨Finset.dvd_prod_of_mem _ (Finset.mem_univ i),(hf i).mag⟩⟩
  rw [pow_mul]
  simpa only [Finset.card_univ] using Finset.prod_le_pow_card Finset.univ
    (fun i => (f i).den) (2^h) (fun i _ => (hf i).den)

def cost (w h n : ℕ) := (w+h)*n+h

theorem dot {x y : ι → ℚ} (hx : ∀ i, Grid d h (x i))
    (hy : ∀ i, Grid (d^(n+1)) (cost (Fintype.card ι) h n) (y i))
    (s : Finset ι) :
    Grid (d^(n+1+1)) (cost (Fintype.card ι) h (n+1)) (∑ i ∈ s, x i * y i) := by
  rw [pow_succ']
  refine (Grid.sum s _ (fun i _ => (hx i).mul (hy i))).weaken dvd_rfl ?_
  unfold cost
  rw [Nat.mul_succ]
  have := Finset.card_le_univ s
  omega

variable [DecidableEq ι]

theorem suffix (A : Fin n → ι → ι → ℚ) (v : ι → ℚ)
    (ha : ∀ l i j, Grid d h (A l i j)) (hv : ∀ i, Grid d h (v i)) (i : ι) :
    Grid (d^(n+1)) (cost (Fintype.card ι) h n) (Net.fold A v i) := by
  induction n generalizing i with
  | zero => simpa [cost,Net.fold] using hv i
  | succ n ih =>
    rw [Net.fold,Net.tabulate_eq]
    exact dot (ha 0 i) (ih (Fin.tail A) (fun l => ha l.succ)) _

theorem partial_dot (A : Fin n → ι → ι → ℚ) (v x : ι → ℚ)
    (ha : ∀ l i j, Grid d h (A l i j)) (hv : ∀ i, Grid d h (v i))
    (hx : ∀ i, Grid d h (x i)) (hd : 0 < d) (le : d ≤ 2^k) (s : Finset ι) :
    Bits (cost (Fintype.card ι) h (n+1)+k*(n+2)) (∑ i ∈ s, x i * Net.fold A v i) := by
  refine (dot hx (suffix A v ha hv) s).bits (by positivity) ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left le _

structure Entries (a : Net n) (h : ℕ) : Prop where
  row : ∀ i, Bits h (a.row i)
  col : ∀ i, Bits h (a.col i)
  step : ∀ l t i j, Bits h (a.step l t i j)

def count (n w : ℕ) := w+(w+n*(8*(w*w)))

theorem Entries.grid {a : Net n} (e : Entries a h) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2^(h*count n (Fintype.card a.ι)) ∧
      (∀ i, Grid d h (a.row i)) ∧ (∀ i, Grid d h (a.col i)) ∧
      (∀ l t i j, Grid d h (a.step l t i j)) := by
  let I := a.ι ⊕ a.ι ⊕ (Fin n × Digit × a.ι × a.ι)
  let f : I → ℚ := Sum.elim a.row (Sum.elim a.col (fun p => a.step p.1 p.2.1 p.2.2.1 p.2.2.2))
  have bits : ∀ i, Bits h (f i) := by
    rintro (i|i|⟨l,t,i,j⟩)
    · exact e.row _
    · exact e.col _
    · exact e.step _ _ _ _
  obtain ⟨d,hd,le,g⟩ := clear f bits
  have card : Fintype.card I = count n (Fintype.card a.ι) := by
    simp only [I,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Digit,Bit,count]
  rw [card] at le
  exact ⟨d,hd,le,fun i => g (.inl i),fun i => g (.inr (.inl i)),
    fun l t i j => g (.inr (.inr (l,t,i,j)))⟩

def bound (n w h : ℕ) := cost w (8+h) (n+1)+h*count n w*(n+2)

variable {a : Net n}

theorem Entries.atWord (e : Entries a h) (w : Word n) :
    Bits (bound n (Fintype.card a.ι) h) (a.atWord w) := by
  obtain ⟨d,hd,le,r,c,t⟩ := e.grid
  have high := Nat.le_add_left h 8
  exact partial_dot (fun l => a.step l (w l)) a.col a.row
    (fun l i j => (t _ _ _ _).weaken dvd_rfl high)
    (fun i => (c i).weaken dvd_rfl high) (fun i => (r i).weaken dvd_rfl high)
    hd le Finset.univ

theorem Entries.contract (e : Entries a h) :
    Bits (bound n (Fintype.card a.ι) h) a.contract := by
  obtain ⟨d,hd,le,r,c,t⟩ := e.grid
  have high := Nat.le_add_left h 8
  refine partial_dot (fun l i j => ∑ b, a.step l b i j) a.col a.row ?_
    (fun i => (c i).weaken dvd_rfl high) (fun i => (r i).weaken dvd_rfl high)
    hd le Finset.univ
  intro l i j
  exact (Grid.sum Finset.univ _ (fun b _ => t l b i j)).weaken dvd_rfl
    (Nat.add_le_add_right (by decide) _)

theorem Entries.times {b : Net n} (e : Entries a h) (f : Entries b k) :
    Entries (a.times b) (h+k) :=
  ⟨fun i => (e.row i.1).mul (f.row i.2),fun i => (e.col i.1).mul (f.col i.2),
   fun l t i j => (e.step l t i.1 j.1).mul (f.step l t i.2 j.2)⟩

theorem Entries.energy (e : Entries a h) :
    Bits (bound n (Fintype.card a.ι * Fintype.card a.ι) (h+h)) a.energy := by
  have eq : Fintype.card (a.times a).ι = Fintype.card a.ι * Fintype.card a.ι :=
    Fintype.card_prod _ _
  rw [← eq]
  exact (e.times e).contract

end ThreeBody.BlockLearn.Fold
