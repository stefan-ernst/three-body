module
public import ThreeBody.BlockRun
public import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-70. Canonical rational heights and common-denominator grids.
All bounds include zero. Keep the size of the shared grid separate
from the magnitude of a value on it. -/
@[expose] public section
namespace ThreeBody.BlockLearn

structure Bits (h : ℕ) (x : ℚ) : Prop where
  num : x.num.natAbs ≤ 2^h
  den : x.den ≤ 2^h

variable {h k d e : ℕ} {x y : ℚ}
namespace Bits

theorem binary (a : Bits h x) : x.num.natAbs.size ≤ h+1 ∧ x.den.size ≤ h+1 := by
  have lt : (2:ℕ)^h < 2^(h+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact ⟨Nat.size_le.mpr (a.num.trans_lt lt),Nat.size_le.mpr (a.den.trans_lt lt)⟩

theorem mono (a : Bits h x) (le : h ≤ k) : Bits k x :=
  ⟨a.num.trans (Nat.pow_le_pow_right (by decide) le),
    a.den.trans (Nat.pow_le_pow_right (by decide) le)⟩

theorem zero (h : ℕ) : Bits h 0 := by
  constructor <;> simp [Nat.one_le_two_pow]
theorem one (h : ℕ) : Bits h 1 := by
  constructor <;> simp [Nat.one_le_two_pow]

theorem reduce {a b : ℤ} (ha : a.natAbs ≤ 2^h) (hb : b.natAbs ≤ 2^h) :
    Bits h (Rat.divInt a b) := by
  by_cases z : b = 0
  · simpa [z] using zero h
  constructor
  · by_cases u : a = 0
    · simp [u]
    exact (Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd _ z) u).trans ha
  · simpa using (Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd a b) z).trans hb

theorem mul (a : Bits h x) (b : Bits k y) : Bits (h+k) (x*y) := by
  rw [Rat.mul_eq_mkRat,Rat.mkRat_eq_divInt]
  apply reduce
  · rw [Int.natAbs_mul,pow_add]; exact Nat.mul_le_mul a.num b.num
  · rw [Int.natAbs_natCast,pow_add]; exact Nat.mul_le_mul a.den b.den

theorem div (a : Bits h x) (b : Bits k y) : Bits (h+k) (x/y) := by
  rw [← Rat.num_divInt_den x,← Rat.num_divInt_den y,Rat.divInt_div_divInt]
  apply reduce
  · rw [Int.natAbs_mul,Int.natAbs_natCast,pow_add]; exact Nat.mul_le_mul a.num b.den
  · rw [Int.natAbs_mul,Int.natAbs_natCast,pow_add]; exact Nat.mul_le_mul a.den b.num

theorem add (a : Bits h x) (b : Bits k y) : Bits (h+k+1) (x+y) := by
  rw [Rat.add_num_den]
  apply reduce
  · rw [pow_succ,mul_two,pow_add]
    refine (Int.natAbs_add_le ..).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    exact Nat.add_le_add (Nat.mul_le_mul a.num b.den) (Nat.mul_le_mul a.den b.num)
  · rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    refine (Nat.mul_le_mul a.den b.den).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_succ _)

theorem neg (a : Bits h x) : Bits h (-x) := by
  exact ⟨by simpa [Rat.neg_num] using a.num,by simpa [Rat.neg_den] using a.den⟩
theorem sub (a : Bits h x) (b : Bits k y) : Bits (h+k+1) (x-y) := by
  rw [sub_eq_add_neg]; exact a.add b.neg

theorem mag (a : Bits h x) : |x| ≤ 2^h := by
  have hn : |(x.num:ℚ)| ≤ (2:ℚ)^h := by
    have hi := (Int.ofNat_le.mpr a.num)
    rw [Int.natCast_natAbs] at hi
    exact_mod_cast hi
  calc
    _ ≤ |x| * x.den := le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast x.den_pos)
    _ = |(x.num:ℚ)| := by
      rw [← Rat.mul_den_eq_num,abs_mul,abs_of_nonneg (show (0:ℚ) ≤ x.den by positivity)]
    _ ≤ _ := hn

theorem sum {ι : Type} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, Bits h (f i)) : Bits (s.card*(h+1)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi]
    refine ((hf i (by simp)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))).mono ?_
    rw [Nat.succ_mul]; omega

end Bits

structure Grid (d h : ℕ) (x : ℚ) : Prop where
  den : x.den ∣ d
  mag : |x| ≤ 2^h

namespace Grid
theorem bits (a : Grid d h x) (hd : 0 < d) (le : d ≤ 2^k) : Bits (h+k) x := by
  have den := (Nat.le_of_dvd hd a.den).trans le
  constructor
  · have bd : |(x.num:ℚ)| ≤ 2^(h+k) := by
      rw [← Rat.mul_den_eq_num,abs_mul,abs_of_nonneg (show (0:ℚ) ≤ x.den by positivity),pow_add]
      exact mul_le_mul a.mag (by exact_mod_cast den) (by positivity) (by positivity)
    have hi : |x.num| ≤ ((2:ℕ)^(h+k):ℤ) := by exact_mod_cast bd
    rw [← Int.natCast_natAbs] at hi
    exact_mod_cast hi
  · exact den.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem zero (d h : ℕ) : Grid d h 0 := ⟨by simp,by rw [abs_zero]; positivity⟩
theorem one (d h : ℕ) : Grid d h 1 := ⟨by simp,by rw [abs_one]; exact one_le_pow₀ (by norm_num)⟩
theorem weaken (a : Grid d h x) (hd : d ∣ e) (le : h ≤ k) : Grid e k x :=
  ⟨a.den.trans hd,a.mag.trans (pow_le_pow_right₀ (by norm_num) le)⟩
theorem mul (a : Grid d h x) (b : Grid e k y) : Grid (d*e) (h+k) (x*y) := by
  refine ⟨(Rat.mul_den_dvd ..).trans (Nat.mul_dvd_mul a.den b.den),?_⟩
  rw [abs_mul,pow_add]; exact mul_le_mul a.mag b.mag (abs_nonneg _) (by positivity)

theorem sum {ι : Type} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, Grid d h (f i)) : Grid d (s.card+h) (∑ i ∈ s, f i) := by
  classical
  constructor
  · induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (Rat.add_den_dvd_lcm ..).trans (Nat.lcm_dvd (hf i (by simp)).den
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))
  · refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (2^h)
      (fun i hi => (hf i hi).mag)).trans ?_)
    rw [nsmul_eq_mul,pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_two_pow_self.le) (by positivity)

theorem prod {ι : Type} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, Grid d h (f i)) : Grid (d^s.card) (h*s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one _ _
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,pow_succ',Nat.mul_succ,add_comm]
    exact (hf i (by simp)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem pow (a : Grid d h x) (m : ℕ) : Grid (d^m) (h*m) (x^m) := by
  constructor
  · rw [Rat.den_pow]; exact pow_dvd_pow_of_dvd a.den _
  · rw [abs_pow,pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) a.mag _

theorem chop_den (p : ℕ) (x : ℚ) : (chop p x).den ∣ 2^p := by
  have h := Rat.den_dvd ⌊x * 2^p⌋ ((2:ℤ)^p)
  rw [Rat.divInt_eq_div] at h
  apply Int.natCast_dvd_natCast.mp
  simpa [chop] using h

end Grid
end ThreeBody.BlockLearn
