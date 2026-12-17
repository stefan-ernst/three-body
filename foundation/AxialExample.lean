module

public import Axial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Two separated dyadic intervals of width 2⁻⁴¹. The certificates
reduce each large argument to an interval of length at most 0.001. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.Axial.Demo
open Real Set

def b : ℝ := 1/2^18

private lemma root : 1.41421356237 ≤ √2 ∧ √2 ≤ 1.41421356238 := by
  rw [Real.le_sqrt (by norm_num) (by norm_num),Real.sqrt_le_iff]
  norm_num

private lemma phase {x l u : ℝ} (n : ℕ) (hl : 0 ≤ l) (hu : u ≤ 1)
    (near : l ≤ |x-n*π| ∧ |x-n*π| ≤ u) :
    1-u^2/2-u^4*(5/96) ≤ cos x * (-1:ℝ)^n ∧
    cos x * (-1:ℝ)^n ≤ 1-l^2/2+u^4*(5/96) := by
  have a := abs_le.mp (cos_bound (near.2.trans hu))
  rw [cos_sub,cos_nat_mul_pi,sin_nat_mul_pi,mul_zero,add_zero] at a
  have i := pow_le_pow_left₀ hl near.1 2
  have j := pow_le_pow_left₀ (abs_nonneg _) near.2 2
  rw [sq_abs] at i j
  constructor <;> linarith only [a,i,j,pow_le_pow_left₀ (abs_nonneg _) near.2 4]

private lemma peak :
    cos 1045387 ≤ -0.99 ∧ cos (2*√2*1045387) ≤ -0.99 := by
  have a := phase (x:=1045387) (l:=0.053) (u:=0.054) 332757 (by norm_num) (by norm_num)
    (by norm_num; rw [abs_of_pos (by linarith [pi_lt_d20])]; constructor <;>
      linarith [pi_gt_d20,pi_lt_d20])
  have c := phase (x:=2*√2*1045387) (l:=0.085) (u:=0.086) 941179 (by norm_num) (by norm_num)
    (by norm_num; rw [abs_of_neg (by linarith [pi_gt_d20,root.2])]; constructor <;>
      linarith [pi_gt_d20,pi_lt_d20,root.1,root.2])
  rw [Odd.neg_one_pow (show Odd 332757 from ⟨166378,by decide⟩)] at a
  rw [Odd.neg_one_pow (show Odd 941179 from ⟨470589,by decide⟩)] at c
  constructor <;> linarith

private lemma trough :
    cos 1048576 ∈ Icc (0.94:ℝ) 0.95 ∧ cos (2*√2*1048576) ∈ Icc (0.96:ℝ) 0.98 := by
  have a := phase (x:=1048576) (l:=0.336) (u:=0.337) 333772 (by norm_num) (by norm_num)
    (by norm_num; rw [abs_of_pos (by linarith [pi_lt_d20])]; constructor <;>
      linarith [pi_gt_d20,pi_lt_d20])
  have c := phase (x:=2*√2*1048576) (l:=0.256) (u:=0.257) 944050 (by norm_num) (by norm_num)
    (by norm_num; rw [abs_of_pos (by linarith [pi_lt_d20,root.1])]; constructor <;>
      linarith [pi_gt_d20,pi_lt_d20,root.1,root.2])
  rw [Even.neg_one_pow (show Even 333772 from ⟨166886,by decide⟩)] at a
  rw [Even.neg_one_pow (show Even 944050 from ⟨472025,by decide⟩)] at c
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem jump : ∃ f, Space.MaximalFlight masses sites (launch b) univ f ∧
    (∀ t, Sundman.ordinary (f t) ∧ Confined (f t)) ∧ Changing f ∧
    distance (f 1045387) ∈ Icc (1+112/2^43) (1+116/2^43) ∧
    distance (f 1048576) ∈ Icc (1+1/2^43) (1+5/2^43) := by
  obtain ⟨f,H,s,c,h⟩ := predict (b:=b) (by norm_num [b]) (by norm_num [b])
  refine ⟨f,H,s,c,?_,?_⟩
  · have a := abs_le.mp (h 1045387 (by norm_num [b]))
    unfold prediction b at a
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1045387)] at a
    constructor <;> linarith only [a,peak,neg_one_le_cos 1045387,neg_one_le_cos (2*√2*1045387)]
  · have a := abs_le.mp (h 1048576 (by norm_num [b]))
    unfold prediction b at a
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1048576)] at a
    constructor <;> linarith only [a,trough.1.1,trough.1.2,trough.2.1,trough.2.2]

end ThreeBody.Foundation.Axial.Demo
