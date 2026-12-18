module
public import ThreeBody.BlockReduce
import Mathlib.Tactic.Ring

/-! TB-70. Integer square root, rational powers with a unary exponent,
and the two exact rounding maps used at launch and in the learner. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Wire Fast Polynomial
namespace Mag

/-- Remove two bits to bound the root between consecutive even
integers. The odd candidate is chosen by one exact comparison. -/
theorem next_root (a : ℕ) :
    let b := a.div2.div2.sqrt
    (if decide (a < (2*b+1)*(2*b+1)) then 2*b else 2*b+1) = a.sqrt := by
  let b := a.div2.div2.sqrt
  have e : a.div2.div2 = a/4 := by rw [Nat.div2_val,Nat.div2_val,Nat.div_div_eq_div_mul]
  have h : b*b ≤ a/4 := e ▸ Nat.sqrt_le a.div2.div2
  have k : a/4 < (b+1)*(b+1) := by rw [← e]; exact Nat.lt_succ_sqrt _
  have lo : 2*b ≤ a.sqrt := Nat.le_sqrt.mpr (by
    rw [show 2*b*(2*b) = 4*(b*b) by ring]; omega)
  have hi : a.sqrt < 2*b+2 := Nat.sqrt_lt.mpr (by
    rw [show (2*b+2)*(2*b+2) = 4*((b+1)*(b+1)) by ring]; omega)
  change (if decide (a < (2*b+1)*(2*b+1)) then 2*b else 2*b+1) = _
  split
  · rename_i lt; have := Nat.sqrt_lt.mpr (of_decide_eq_true lt); omega
  · rename_i ge; have := mt Nat.sqrt_lt.mp (mt decide_eq_true ge); omega

theorem rootPair : Fast nat nn (fun n => (n.sqrt,n.div2.sqrt)) := by
  have s := scan.pair Scan.nat
  have a := snd scan nat
  have r := fst scan Scan.nat
  have b := y.comp r
  have odd := (digit true).comp b
  have t := times.comp (odd.pair odd s)
  have u := Fast.ite s (less.comp (a.pair t s)) ((digit false).comp b) odd
  refine recur Scan.nat size half (const Scan.nat nn (0,0)) (u.pair (x.comp r) s)
    (fun n h => ⟨half_le n,half_size n h⟩) ?_ ?_ (2*X) ?_
  · intro n h; rw [Nat.size_eq_zero.mp h]; simp
  · intro n _
    dsimp only
    simp only [Nat.bit_true_apply,Nat.bit_false_apply]
    exact Prod.ext (next_root n) rfl
  · intro n
    simp only [nn,eval_mul,eval_ofNat,eval_X,pair_len,nat_len]
    have := Nat.size_le_size (Nat.sqrt_le_self n)
    have := Nat.size_le_size ((Nat.sqrt_le_self n.div2).trans (Nat.div_le_self n 2))
    omega

theorem root : Fast nat nat Nat.sqrt := (x.comp rootPair).congr fun _ => rfl

end Mag
namespace Fraction

theorem height (x : ℚ) : Bits (rat.len x) x := by
  rw [rat_len]
  constructor <;> exact (Nat.size_le.mp (by omega)).le

def scalar := unary.pair rat
theorem scalar_scan : Scan scalar := Scan.unary.pair Scan.rat
theorem precision : Fast scalar unary Prod.fst := fst Scan.unary Scan.rat
theorem operand : Fast scalar rat Prod.snd := snd Scan.unary rat
theorem scale : Fast scalar rat (fun p => 2^p.1) := powTwo.comp precision

theorem power : Fast scalar rat (fun p => p.2^p.1) := by
  have init := precision.pair ((const scalar_scan rat 1).pair operand scalar_scan) scalar_scan
  have run : Fast scalar qq (fun p => (p.2^p.1,p.2)) := by
    refine Fast.iterate (N := Prod.fst) (w := scalar) (v := qq)
      (fun p i => (p.2^i,p.2)) ?_ (times.pair y scan) ?_ (4*(X*X)+7+X) ?_
    · simpa only [pow_zero,qq] using init
    · intro p i _; simp only [pow_succ]
    · intro p i h
      simp only [qq,scalar,pair_len,unary_len,eval_add,eval_mul,eval_ofNat,eval_X]
      have k := rat_bound ((height p.2).pow i)
      have := Nat.mul_le_mul (Nat.le_add_left (rat.len p.2) (p.1+1))
        (show i ≤ p.1+1+rat.len p.2 by omega)
      omega
  exact (x.comp run).congr fun _ => rfl

theorem square : Fast rat rat (fun a => a^2) :=
  (times.comp (dup Scan.rat)).congr fun a => (pow_two a).symm

theorem chopped : Fast scalar rat (fun p => chop p.1 p.2) := by
  have v := times.comp (operand.pair scale scalar_scan)
  refine (divide.comp ((integer.comp (floor.comp v)).pair scale scalar_scan)).congr ?_
  intro p; simp only [chop]

theorem inverseRoot : Fast scalar rat (fun p => radical p.1 p.2) := by
  have v := times.comp ((square.comp scale).pair (inv.comp operand) scalar_scan)
  have r := Mag.root.comp (floorNat.comp v)
  refine (divide.comp ((natural.comp r).pair scale scalar_scan)).congr ?_
  intro p; simp only [radical]

end Fraction
end ThreeBody.BlockLearn.Binary
