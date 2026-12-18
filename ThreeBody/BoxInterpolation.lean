module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-67. Rational tensor nodes, with the conditioning loss measured
in collected monomial coefficients rather than pointwise values. -/
@[expose] public noncomputable section
namespace ThreeBody.BoxInterpolation
open Polynomial Finset

def node (L i : ℕ) : ℝ := i / (L:ℝ)
def row (L i k : ℕ) := (Lagrange.basis (range (L+1)) (node L) i).coeff k

theorem denominator (L i : ℕ) (hi : i ≤ L) :
    ∏ j ∈ (range (L+1)).erase i, |(i:ℝ)-j| = (i.factorial:ℝ) * (L-i).factorial := by
  induction L, hi using Nat.le_induction with
  | base =>
    rw [range_add_one,erase_insert notMem_range_self,Nat.sub_self,Nat.factorial_zero,
      Nat.cast_one,mul_one,Nat.factorial_eq_prod_range_add_one,Nat.cast_prod,
      ← prod_range_reflect (fun j : ℕ => ((j+1:ℕ):ℝ)) i]
    refine prod_congr rfl fun j hj => ?_
    have h := mem_range.mp hj
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le : (j:ℝ) ≤ i)),
      ← Nat.cast_sub h.le,show i-1-j+1 = i-j by omega]
  | succ L hi ih =>
    rw [range_add_one,erase_insert_of_ne (by omega : L+1 ≠ i),prod_insert,
      ih,show L+1-i = (L-i)+1 by omega,Nat.factorial_succ,Nat.cast_mul]
    · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast show i ≤ L+1 by omega)),
        Nat.cast_add,Nat.cast_add,Nat.cast_one,Nat.cast_sub hi]
      ring
    · simp

theorem numerator (L : ℕ) (s : Finset ℕ) (h : ∀ j ∈ s, j ≤ L) (k : ℕ) :
    |(∏ j ∈ s, (X - C (node L j))).coeff k| ≤ (2:ℝ)^s.card := by
  induction s using Finset.induction_on generalizing k with
  | empty => simp [coeff_one]; split <;> simp
  | @insert a s ha ih =>
    rw [prod_insert ha,card_insert_of_notMem ha,pow_succ]
    have sub := ih (fun j hj => h _ (mem_insert_of_mem hj))
    have unit : |node L a| ≤ 1 := by
      unfold node
      rw [abs_of_nonneg (by positivity)]
      by_cases zero : L = 0
      · simp [zero]
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast h a (mem_insert_self _ _))
    have term (d : ℕ) (p : ℝ[X]) (hp : |p.coeff d| ≤ 2^s.card) :
        |node L a * p.coeff d| ≤ 2^s.card := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) unit).trans hp
    cases k with
    | zero =>
      rw [sub_mul,coeff_sub,coeff_X_mul_zero,zero_sub,abs_neg,coeff_C_mul]
      exact (term 0 _ (sub 0)).trans (by linarith [show (0:ℝ) ≤ 2^s.card by positivity])
    | succ k =>
      rw [coeff_X_sub_C_mul,mul_two]
      exact (abs_sub _ _).trans (add_le_add (sub k) (term _ _ (sub _)))

theorem row_bound {L : ℕ} (pos : 0 < L) (i : ℕ) (hi : i ≤ L) (k : ℕ) :
    |row L i k| ≤ (16:ℝ)^L := by
  let s := (range (L+1)).erase i
  have mem : i ∈ range (L+1) := mem_range.mpr (by omega)
  have card : s.card = L := by simp [s,card_erase_of_mem mem]
  have num := numerator L s (fun j hj => Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hj).2)) k
  rw [card] at num
  have den : |∏ j ∈ s, (node L i - node L j)| =
      ((i.factorial:ℝ) * (L-i).factorial) / (L:ℝ)^L := by
    simp only [node,← sub_div,prod_div_distrib,prod_const,card,abs_div,abs_pow,
      abs_of_nonneg (Nat.cast_nonneg L : (0:ℝ) ≤ L),abs_prod]
    rw [show s = _ from rfl,denominator L i hi]
  have ratio : (L:ℝ)^L/(L.factorial:ℝ) ≤ 4^L := by
    apply (Real.pow_div_factorial_le_exp L (by positivity) L).trans
    rw [← mul_one (L:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have choose : (L.choose i:ℝ) ≤ 2^L := by exact_mod_cast Nat.choose_le_two_pow L i
  have prod : (L.choose i:ℝ) * i.factorial * (L-i).factorial = L.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  unfold row Lagrange.basis Lagrange.basisDivisor
  rw [prod_mul_distrib,← map_prod,coeff_C_mul,abs_mul,prod_inv_distrib,abs_inv,den]
  refine (mul_le_mul_of_nonneg_left num (by positivity)).trans ?_
  have fact (n : ℕ) : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  calc
    _ = ((L:ℝ)^L/L.factorial) * L.choose i * 2^L := by
      have := fact i
      have := fact (L-i)
      have := fact L
      field_simp
      rw [← prod]
      ring
    _ ≤ (4:ℝ)^L * 2^L * 2^L := by gcongr
    _ = _ := by rw [← mul_pow,← mul_pow]; norm_num

theorem row_exact {L : ℕ} (pos : 0 < L) (m : ℕ) (hm : m ≤ L) (k : ℕ) :
    ∑ i ∈ range (L+1), node L i ^ m * row L i k = if k = m then 1 else 0 := by
  have inj : Set.InjOn (node L) (range (L+1)) := by
    intro i _ j _ eq
    unfold node at eq
    rw [div_eq_mul_inv,div_eq_mul_inv] at eq
    exact_mod_cast mul_right_cancel₀ (by positivity : (L:ℝ)⁻¹ ≠ 0) eq
  have deg : (X^m : ℝ[X]).degree < (range (L+1)).card := by
    rw [degree_X_pow,card_range]
    exact_mod_cast Nat.lt_succ_of_le hm
  have h := congrArg (fun p : ℝ[X] => p.coeff k) (Lagrange.eq_interpolate inj deg)
  simpa only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul,coeff_X_pow,
    eval_pow,eval_X,row,eq_comm] using h.symm

abbrev Multi := Fin 12 → ℕ
def grid (L : ℕ) := Fintype.piFinset fun _ : Fin 12 => range (L+1)
def transform (L : ℕ) (f : Multi → ℝ) (k : Multi) :=
  ∑ i ∈ grid L, f i * ∏ j, row L (i j) (k j)
def samples (L : ℕ) (a : Multi → ℝ) (i : Multi) :=
  ∑ m ∈ grid L, a m * ∏ j, node L (i j) ^ m j

theorem exact_tensor {L : ℕ} (pos : 0 < L) (a : Multi → ℝ) (k : Multi) (hk : k ∈ grid L) :
    transform L (samples L a) k = a k := by
  unfold transform samples
  simp only [sum_mul]
  rw [sum_comm,← sum_ite_eq' (grid L) k a |>.trans (ite_eq_left hk)]
  refine sum_congr rfl fun m hm => ?_
  simp_rw [mul_assoc,← prod_mul_distrib,← mul_sum]
  have h (j) := Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hm j))
  rw [grid,sum_prod_piFinset _ (fun j i => node L i ^ m j * row L i (k j))]
  simp_rw [fun j => row_exact pos _ (h j) (k j)]
  by_cases e : k = m
  · simp [e]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp e
  rw [prod_eq_zero (mem_univ j) (ite_eq_right hj),mul_zero,ite_eq_right (Ne.symm e)]

/-- `E` includes both node noise and the tail of the rectangular
Taylor truncation. This is the *total* launch coefficient loss. -/
theorem stability {L : ℕ} (pos : 0 < L) (a f : Multi → ℝ) {E : ℝ}
    (h : ∀ i ∈ grid L, |f i - samples L a i| ≤ E) :
    ∑ k ∈ grid L, |transform L f k - a k| ≤ (2:ℝ)^(72*L) * E := by
  have size : ((grid L).card:ℝ) ≤ 2^(12*L) := by
    simp only [grid,Fintype.card_piFinset,card_range,prod_const,card_univ,Fintype.card_fin]
    rw [mul_comm 12,pow_mul]
    exact_mod_cast Nat.pow_le_pow_left (show L+1 ≤ 2^L from Nat.lt_two_pow_self) 12
  have nonneg := (abs_nonneg _).trans (h 0 (by simp [grid,Fintype.mem_piFinset]))
  have bound (k : Multi) (hk : k ∈ grid L) :
      |transform L f k - a k| ≤ (grid L).card * (E * (16^L)^12) := by
    rw [← exact_tensor pos a k hk,transform,transform,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ _ ?_).trans_eq (nsmul_eq_mul ..))
    intro i hi
    rw [← sub_mul,abs_mul,abs_prod]
    apply mul_le_mul (h i hi) _ (by positivity) nonneg
    simpa using prod_le_prod₀ (s := univ) (f := fun j => |row L (i j) (k j)|)
      (fun _ _ => abs_nonneg _) (fun j _ => row_bound pos _
        (Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hi j))) _)
  refine (sum_le_card_nsmul _ _ _ bound).trans ?_
  rw [nsmul_eq_mul]
  calc
    _ ≤ (2:ℝ)^(12*L) * (2^(12*L) * (E * (16^L)^12)) := by gcongr
    _ = _ := by
      rw [show (16:ℝ) = 2^4 by norm_num,← pow_mul,← pow_mul,
        show 72*L = 12*L+(12*L+4*L*12) by omega,pow_add,pow_add]
      ring

end ThreeBody.BoxInterpolation
