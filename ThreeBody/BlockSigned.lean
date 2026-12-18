module
public import ThreeBody.BlockDivide

/-! TB-70. Signed binary arithmetic. In particular division of a
negative integer by a positive natural rounds down, not toward zero. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Wire Fast

theorem Fast.view {α β : Type} {w : Wire α} {v : Wire β} {f : α → β}
    (e : ∀ x, w.put x = v.put (f x)) : Fast w v f :=
  (identity w).recode e

namespace Signed

theorem parts : Fast int (bit.pair nat) (fun n => (decide (n < 0),n.natAbs)) :=
  view fun _ => rfl

theorem negative : Fast int bit (fun n => decide (n < 0)) :=
  (fst Scan.bit Scan.nat).comp parts

theorem magnitude : Fast int nat Int.natAbs := (snd Scan.bit nat).comp parts

theorem ofNat : Fast nat int (fun n => (n : ℤ)) := by
  refine ((const Scan.nat bit false).pair (identity nat) Scan.nat).recode ?_
  intro n
  change bit.put false ++ nat.put n =
    bit.put (decide ((n : ℤ) < 0)) ++ nat.put (n : ℤ).natAbs
  rw [decide_eq_false (not_lt.mpr (Int.natCast_nonneg n)),Int.natAbs_natCast]

theorem negNat : Fast nat int (fun n => -(n : ℤ)) := by
  refine (pos.pair (identity nat) Scan.nat).recode ?_
  intro n
  change bit.put (decide (0 < n)) ++ nat.put n =
    bit.put (decide (-(n : ℤ) < 0)) ++ nat.put (-(n : ℤ)).natAbs
  simp

theorem neg : Fast int int (fun n => -n) := by
  refine (Fast.ite Scan.int negative (ofNat.comp magnitude) (negNat.comp magnitude)).congr ?_
  intro n
  simp only [decide_eq_true_eq,Int.natCast_natAbs]
  split
  · exact abs_of_neg (by assumption)
  · rw [abs_of_nonneg (by omega)]

theorem toNat : Fast int nat Int.toNat := by
  refine (Fast.ite Scan.int negative (const Scan.int nat 0) magnitude).congr ?_
  intro n
  simp only [decide_eq_true_eq]
  split <;> omega

theorem balance : Fast Mag.nn int (fun p => (p.1 : ℤ)-p.2) := by
  have r := Mag.y.comp Mag.differences
  refine (Fast.ite Mag.scan Mag.less (negNat.comp r) (ofNat.comp Mag.minus)).congr ?_
  intro p
  simp only [decide_eq_true_eq]
  split <;> omega

def zz := int.pair int
theorem scan : Scan zz := Scan.int.pair Scan.int
theorem x : Fast zz int Prod.fst := fst Scan.int Scan.int
theorem y : Fast zz int Prod.snd := snd Scan.int int

theorem plus : Fast zz int (fun p => p.1+p.2) := by
  have a := Mag.plus.comp ((toNat.comp x).pair (toNat.comp y) scan)
  have b := Mag.plus.comp ((toNat.comp (neg.comp x)).pair (toNat.comp (neg.comp y)) scan)
  refine (balance.comp (a.pair b scan)).congr ?_
  intro p
  dsimp only
  omega

theorem times : Fast zz int (fun p => p.1*p.2) := by
  have m := Mag.times.comp ((magnitude.comp x).pair (magnitude.comp y) scan)
  have a := ofNat.comp m
  have b := negNat.comp m
  refine (Fast.ite scan (negative.comp x) (Fast.ite scan (negative.comp y) a b)
    (Fast.ite scan (negative.comp y) b a)).congr ?_
  intro p
  simp only [decide_eq_true_eq,Nat.cast_mul,Int.natCast_natAbs]
  split_ifs with h k k
  · simp [abs_of_neg h,abs_of_neg k]
  · simp [abs_of_neg h,abs_of_nonneg (not_lt.mp k)]
  · simp [abs_of_nonneg (not_lt.mp h),abs_of_neg k]
  · simp [abs_of_nonneg (not_lt.mp h),abs_of_nonneg (not_lt.mp k)]

def zn := int.pair nat
theorem scanZN : Scan zn := Scan.int.pair Scan.nat
theorem top : Fast zn int Prod.fst := fst Scan.int Scan.nat
theorem bottom : Fast zn nat Prod.snd := snd Scan.int nat

theorem floorDiv : Fast zn int (fun p => p.1 / (p.2:ℤ)) := by
  have a := magnitude.comp top
  have h := Mag.quotient.comp (a.pair bottom scanZN)
  have k := Mag.quotient.comp ((Mag.dec.comp a).pair bottom scanZN)
  have r := Fast.ite scanZN (negative.comp top) (negNat.comp (Mag.inc.comp k)) (ofNat.comp h)
  refine (Fast.ite scanZN (pos.comp bottom) r (const scanZN int 0)).congr ?_
  rintro ⟨z,n⟩
  simp only [decide_eq_true_eq]
  by_cases e : 0 < n
  · rw [ite_eq_left e]
    cases z with
    | ofNat m =>
      rw [ite_eq_right (show ¬Int.ofNat m < 0 from not_lt.mpr (Int.natCast_nonneg m)),
        Int.natCast_ediv]
      rfl
    | negSucc m =>
      rw [ite_eq_left (show Int.negSucc m < 0 by omega),
        Int.negSucc_ediv _ (by exact_mod_cast e)]
      change -((↑(m/n) : ℤ)+1) = _
      rw [Int.natCast_ediv]; rfl
  · simp [show n = 0 by omega]

end Signed
end ThreeBody.BlockLearn.Binary
