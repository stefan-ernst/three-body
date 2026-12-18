module

public import ThreeBody.EndpointResample
public import ThreeBody.BlockTaylorBits
public import ThreeBody.BlockInputBits
import Mathlib.Tactic.Positivity

/-! TB-117. Size of the serialized tables. No stability or successful
test is required. In particular the polynomial at a nonphysical node
need not stay inside a safe box. -/
@[expose] public section
namespace ThreeBody.EndpointTensor
open BlockArc BlockLearn BlockLearn.Binary Finset

variable {D H K : ℕ}

def Bounded (H : ℕ) (x : Pair) :=
  (∀ i, Bits H (x.1 i)) ∧ (∀ i, Bits H (x.2 i))

theorem table_bound {t : Table D} (b : ∀ j, Bounded H (t j)) :
    (wire D).len t ≤ width D * (21*(4*H+7) + 21*(4*H+7)) := by
  apply Wire.index_bound
  intro j
  rw [Wire.pair_len]
  exact Nat.add_le_add (Wire.index_bound number fun i => Wire.rat_bound ((b j).1 i))
    (Wire.index_bound number fun i => Wire.rat_bound ((b j).2 i))

private theorem product {ι : Type} (s : Finset ι) (f : ι → ℚ)
    (b : ∀ i ∈ s, Bits H (f i)) : Bits (s.card*H) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact Bits.one _
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.succ_mul,add_comm]
    exact (b i (by simp)).mul (ih fun j hj => b j (mem_insert_of_mem hj))

theorem node_bits (i : Fin (D+1)) : Bits (D+1) (node i) := by
  have h : i.val+1 ≤ 2^(D+1) := le_trans i.isLt Nat.lt_two_pow_self.le
  simpa [node] using (Bits.nat h).neg

def factor (D K : ℕ) := (D+1+(D+1)+1) + (K+(D+1)+1)
def cost (D H K : ℕ) := width D * (H + 21*(D * factor D K) + 1)

theorem read_bits {t : Table D} {x : Start} (b : ∀ j, Bounded H (t j))
    (a : ∀ i, Bits K (x i)) : Bounded (cost D H K) (read t x) := by
  have w (j : Node D) : Bits (21*(D * factor D K)) (weight j x) := by
    have row (i : Coord) : Bits (D * factor D K) (basis (j i) (x i)) := by
      have count : (univ.erase (j i)).card = D := by simp
      simpa only [count,factor,basis] using product (univ.erase (j i)) _ fun l _ =>
        ((node_bits (j i)).sub (node_bits l)).inv.mul ((a i).sub (node_bits l))
    have card : Fintype.card Coord = 21 := (Fintype.card_congr number).trans (Fintype.card_fin _)
    simpa only [card_univ,card,weight] using product univ _ (fun i _ => row i)
  have card : Fintype.card (Node D) = width D :=
    (Fintype.card_congr (index D)).trans (Fintype.card_fin _)
  simp only [read,BlockTrain.Net.tabulate_eq,Bounded]
  constructor
  · intro i
    simpa only [card_univ,card,cost] using Bits.sum univ _ (fun j _ => ((b j).1 i).mul (w j))
  · intro i
    simpa only [card_univ,card,cost] using Bits.sum univ _ (fun j _ => ((b j).2 i).mul (w j))

def merge (D H K : ℕ) := cost D H K + cost D H (cost D H K) + 1

theorem twice_bits {t : Table D} {x : Start} (b : ∀ j, Bounded H (t j))
    (a : ∀ i, Bits K (x i)) : Bounded (merge D H K) (twice (read t) x) := by
  have left := read_bits b a
  have right := read_bits b left.1
  exact ⟨fun i => (right.1 i).mono (by unfold merge; omega),
    fun i => (left.2 i).add (right.2 i)⟩

variable (m : Body → ℚ) (h : ℚ) (d e : ℕ)

def den := h.den * ∏ i, (m i).den
def scale := (den m h).size + ∑ i, (m i).num.natAbs.size

def baseBits (L d e : ℕ) :=
  let K := order d e 0 + 1
  let M := L + K
  d+1+(Cell.growth M d*d+M)+(d*d+L*(7*d+1)) + K*e

def height (L d e : ℕ) : ℕ → ℕ
  | 0 => baseBits L d e
  | j+1 => merge (order d e j) (height L d e j) (order d e (j+1) + 1)

theorem leaf_grid (unit : |h| ≤ 1) (j : Node (order d e 0)) :
    let L := scale m h
    let M := L + (order d e 0 + 1)
    0 < den m h ∧ den m h ≤ 2^L ∧ (∀ i, Grid (den m h) M (m i)) ∧
      Grid (den m h) 0 h ∧ ∀ i, Grid (den m h) M (site j i) := by
  let L := scale m h
  let M := L + (order d e 0 + 1)
  have pos : 0 < den m h := Nat.mul_pos h.den_pos (Finset.prod_pos fun _ _ => Rat.den_pos _)
  have small : den m h ≤ 2^L := (Nat.lt_size_self _).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  have hm (i) : Grid (den m h) M (m i) := by
    have dvd : (m i).den ∣ den m h :=
      dvd_mul_of_dvd_right (dvd_prod_of_mem (fun k => (m k).den) (mem_univ i)) _
    have mag : Bits L (m i) := by
      refine ⟨(Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) ?_),
        (Nat.le_of_dvd pos dvd).trans small⟩
      exact le_trans (single_le_sum (f := fun k => (m k).num.natAbs.size)
        (fun _ _ => Nat.zero_le _) (mem_univ i)) (Nat.le_add_left ..)
    exact ⟨dvd,(mag.mono (Nat.le_add_right L _)).mag⟩
  have step : Grid (den m h) 0 h := ⟨Nat.dvd_mul_right ..,by simpa using unit⟩
  have hx (i) : Grid (den m h) M (site j i) := by
    refine ⟨?_,((node_bits (j i)).mono (Nat.le_add_left _ L)).mag⟩
    rw [site,node,← Nat.cast_add_one,Rat.neg_den,Rat.den_natCast]
    exact one_dvd _
  exact ⟨pos,small,hm,step,hx⟩

theorem leaf_bits (unit : |h| ≤ 1) (j : Node (order d e 0)) :
    Bounded (baseBits (scale m h) d e) (leaf m h d e (site j)) := by
  obtain ⟨pos,small,hm,step,hx⟩ := leaf_grid m h d e unit j
  simp only [leaf,BlockTrain.Net.tabulate_eq,Bounded]
  constructor
  · intro i
    have g := Cell.endpoint_grid (D := d) hm step hx i _ (Finset.Subset.refl _)
    exact (g.bits (Nat.mul_pos (Nat.factorial_pos _) (by positivity))
      (Cell.denom_bound small)).mono (Nat.le_add_right ..)
  · exact fun i => ((node_bits (j i)).pow e).mono (Nat.le_add_left ..)

theorem compile_bits (unit : |h| ≤ 1) (n : ℕ) (j : Node (order d e n)) :
    Bounded (height (scale m h) d e n) (compile m h d e n j) := by
  induction n with
  | zero => rw [compile,sample_eq]; exact leaf_bits m h d e unit j
  | succ n ih =>
    rw [compile,sample_eq]
    exact twice_bits ih (fun i => node_bits (j i))

def space (L d e n : ℕ) :=
  let H := height L d e n
  width (order d e n) * (21*(4*H+7) + 21*(4*H+7))

theorem serialized (unit : |h| ≤ 1) (n : ℕ) :
    (wire _).len (compile m h d e n) ≤ space (scale m h) d e n :=
  table_bound (compile_bits m h d e unit n)

end ThreeBody.EndpointTensor
