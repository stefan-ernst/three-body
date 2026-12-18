module

public import ThreeBody.PredictionJoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-73. Read the signed series at every real point of the cell.
Translate the time interval to [1−T,1] to reuse the telescoping
polynomial from the full-cell proof. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Filter Topology Set MvPolynomial

variable {m : Body → ℚ} {h : ℚ} {R : ℝ} {z : ℝ → Z}

theorem slice_tail (safe : Cell.Safe m h R)
    (arc : ∀ t ∈ Icc (0:ℝ) 1, ‖z t‖ ≤ R ∧ HasDerivAt z (vector m h (z t)) t)
    {T : ℝ} (ht : T ∈ Icc (0:ℝ) 1) (i : Coord) (D : ℕ) :
    |(∑ j ∈ Finset.range (D+1), T^j * eval (z 0) (Cell.poly m h j i)) - z T i| ≤
      R*(1/2^D) := by
  let a := 1-T
  let y := fun t => z (t-a)
  have ha : a ≤ 1 := sub_le_self _ ht.1
  have mem (t) (h : t ∈ Icc a 1) : t-a ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr h.1,by unfold a; linarith [h.2,ht.2]⟩
  let f := fun t => ∑ j ∈ Finset.range (D+1), (1-t)^j * eval (y t) (Cell.poly m h j i)
  let g := fun t => (1-t)^D * ((D:ℝ)+1) * eval (y t) (Cell.poly m h (D+1) i)
  have df (t) (hs : t ∈ Icc a 1) : HasDerivAt f (g t) t := by
    have dy : HasDerivAt y (fun j => eval (y t) (Cell.vector m h j)) t := by
      apply (((arc _ (mem t hs)).2).scomp t ((hasDerivAt_id' t).sub_const a)).congr_deriv
      funext j
      simp [y,vector,Cell.vector,Cell.map_raw]
    exact CellLie.remaining dy (X i) D
  have hr := zero_le_one.trans safe.1
  have bd (t) (hs : t ∈ Icc a 1) : ‖g t‖ ≤ R*(1/2^D) := by
    have lo := sub_nonneg.mpr hs.2
    have hi : 1-t ≤ 1 := by have := hs.1; unfold a at this; linarith [ht.2]
    have reserve : (D:ℝ)+1 ≤ 2^D := by exact_mod_cast Nat.lt_two_pow_self (n := D)
    unfold g
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1-t)^D*((D:ℝ)+1))]
    apply (mul_le_mul (mul_le_mul (pow_le_one₀ lo hi) reserve (by positivity) zero_le_one)
      (safe.small.value (arc _ (mem t hs)).1 i (D+1)) (abs_nonneg _) (by positivity)).trans
    rw [one_mul,pow_succ,mul_left_comm (2^D:ℝ) R,← mul_assoc (2^D:ℝ),← mul_pow,
      show (2:ℝ)*(1/4) = 1/2 by norm_num,one_div_pow]
    nlinarith [show 0 ≤ R*(1/2^D) by positivity]
  have diff := (convex_Icc a 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t hs => (df t hs).hasDerivWithinAt) bd (left_mem_Icc.mpr ha) (right_mem_Icc.mpr ha)
  have stop : f 1 = z T i := by
    unfold f
    rw [Finset.sum_range_succ']
    simp [Cell.poly,y,a]
  have start : f a = ∑ j ∈ Finset.range (D+1), T^j * eval (z 0) (Cell.poly m h j i) := by
    simp [f,y,a]
  rw [stop,start,Real.norm_eq_abs,abs_sub_comm,Real.norm_eq_abs,abs_of_nonneg
    (sub_nonneg.mpr ha),show 1-a = T by unfold a; ring] at diff
  exact diff.trans (mul_le_of_le_one_right (by positivity) ht.2)

theorem slice_eq (safe : Cell.Safe m h R)
    (arc : ∀ t ∈ Icc (0:ℝ) 1, ‖z t‖ ≤ R ∧ HasDerivAt z (vector m h (z t)) t)
    {T : ℝ} (ht : T ∈ Icc (0:ℝ) 1) : slice m h (T,z 0) = z T := by
  funext i
  let f := fun j => T^j * eval (z 0) (Cell.poly m h j i)
  have sum : Summable f := by
    apply ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num)).mul_left R).of_norm_bounded
    intro j
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg ht.1 _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans
      (safe.small.value (arc 0 (left_mem_Icc.mpr zero_le_one)).1 i j)
  apply tendsto_nhds_unique (sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have tend := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul R
  rw [mul_zero] at tend
  apply squeeze_zero (fun _ => norm_nonneg _) _ tend
  intro j
  simpa [f,Real.norm_eq_abs,one_div_pow] using slice_tail safe arc ht i j

theorem slice_rate (safe : Cell.Safe m h R) {x : Z} (small : ‖x‖+1 ≤ R)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => slice m h (s,x)) (vector m h (slice m h (t,x))) t := by
  obtain ⟨z,init,_,arc⟩ := step_arc safe small
  have eq (s) (hs : s ∈ Icc (0:ℝ) 1) : slice m h (s,x) = z s := by
    rw [← init]; exact slice_eq safe arc hs
  rw [eq t (Ioo_subset_Icc_self ht)]
  exact (arc t (Ioo_subset_Icc_self ht)).2.congr_of_eventuallyEq
    (eventually_of_mem (Icc_mem_nhds ht.1 ht.2) eq)

end ThreeBody.PredictionTarget
