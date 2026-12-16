module

public import ThreeBody.EscapeForce
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A posteriori bounds on one unit parameter interval. Position errors
are in units S/Q and velocity errors in units 16/Q. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape.Cells
open Set

abbrev I := Icc (0 : ℝ) 1

private theorem growth {x u : ℝ → ℝ} {a b : ℝ}
    (dx : ∀ t ∈ I, HasDerivAt x (u t) t) (hx : |x 0| ≤ a)
    (hu : ∀ t ∈ I, |u t| ≤ b) (t : ℝ) (ht : t ∈ I) : |x t| ≤ a + b := by
  rcases ht.1.eq_or_lt with h | h
  · rw [← h]
    exact hx.trans (le_add_of_nonneg_right ((abs_nonneg _).trans (hu 0 ⟨le_rfl, zero_le_one⟩)))
  have sub : Icc 0 t ⊆ I := Icc_subset_Icc le_rfl ht.2
  obtain ⟨c,hc,eq⟩ := exists_hasDerivAt_eq_slope x u h
    (fun s hs => (dx s (sub hs)).continuousAt.continuousWithinAt)
    (fun s hs => dx s (sub (Ioo_subset_Icc_self hs)))
  rw [sub_zero, eq_div_iff h.ne'] at eq
  rw [show x t = x 0 + u c*t by linarith]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_pos h]
  exact add_le_add hx ((mul_le_of_le_one_right (abs_nonneg _) ht.2).trans
    (hu c (sub (Ioo_subset_Icc_self hc))))

theorem stable {x y u v a b : ℝ → ℝ} {p w d S V : ℝ}
    (dx : ∀ t ∈ I, HasDerivAt x (u t) t) (dy : ∀ t ∈ I, HasDerivAt y (v t) t)
    (du : ∀ t ∈ I, HasDerivAt u (a t) t) (dv : ∀ t ∈ I, HasDerivAt v (b t) t)
    (hx : |x 0| ≤ p) (hy : |y 0| ≤ p) (hu : |u 0| ≤ w) (hv : |v 0| ≤ w)
    (hS : 1 ≤ S) (budget : 256*S*w + 32*(p+V) + 512*d ≤ 256*S*V)
    (force : ∀ t ∈ I, ∀ r, |x t| ≤ r → |y t| ≤ r →
      256*S*|a t| ≤ 32*r + 512*d ∧ 256*S*|b t| ≤ 32*r + 512*d) :
    |x 1| ≤ p+V ∧ |y 1| ≤ p+V ∧ |u 1| ≤ V ∧ |v 1| ≤ V := by
  have cu : ContinuousOn u I := fun t ht => (du t ht).continuousAt.continuousWithinAt
  have cv : ContinuousOn v I := fun t ht => (dv t ht).continuousAt.continuousWithinAt
  obtain ⟨s,hs,ms⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) cu.abs
  obtain ⟨t,ht,mt⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) cv.abs
  let r := max |u s| |v t|
  have U (z : ℝ) (hz : z ∈ I) : |u z| ≤ r := le_trans (ms hz) (le_max_left _ _)
  have W (z : ℝ) (hz : z ∈ I) : |v z| ≤ r := le_trans (mt hz) (le_max_right _ _)
  have pos : 0 < 256*S := by linarith
  have h (z : ℝ) (hz : z ∈ I) := force z hz (p+r)
    (growth dx hx U z hz) (growth dy hy W z hz)
  have le : r ≤ w + (32*(p+r)+512*d)/(256*S) := by
    apply max_le
    · exact growth du hu (fun z hz => (le_div_iff₀' pos).mpr (h z hz).1) s hs
    · exact growth dv hv (fun z hz => (le_div_iff₀' pos).mpr (h z hz).2) t ht
  have bound : r ≤ V := by
    rw [← sub_le_iff_le_add', le_div_iff₀' pos] at le
    by_contra! hlt
    nlinarith [mul_pos (by linarith : 0 < 256*S-32) (sub_pos.mpr hlt)]
  have h1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  exact ⟨(growth dx hx U 1 h1).trans (by linarith), (growth dy hy W 1 h1).trans (by linarith),
    (U 1 h1).trans bound, (W 1 h1).trans bound⟩

-- Certify a reciprocal length by its square and sign, without evaluating
-- a single square root in the checker.
private theorem cube {l b d : ℝ} (hl : 1 ≤ l) (hb : 0 ≤ b) (hb' : b ≤ 2)
    (h : |b^2*l^2 - 1| ≤ d) : |b^3 - l⁻¹^3| ≤ 7*d := by
  have pl : 0 < l := by linarith
  have e : (b-l⁻¹)*(l*(b*l+1)) = b^2*l^2-1 := by field_simp; ring
  have he : 1 ≤ l*(b*l+1) := by nlinarith [mul_nonneg hb pl.le]
  have h1 : |b-l⁻¹| ≤ d := by
    rw [← e, abs_mul, abs_of_pos (zero_lt_one.trans_le he)] at h
    exact (le_mul_of_one_le_right (abs_nonneg _) he).trans h
  have h2 := inv_le_one_of_one_le₀ hl
  have h3 : b^2+b*l⁻¹+l⁻¹^2 ≤ 7 := by nlinarith [inv_pos.mpr pl]
  rw [show b^3-l⁻¹^3 = (b^2+b*l⁻¹+l⁻¹^2)*(b-l⁻¹) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ b^2+b*l⁻¹+l⁻¹^2)]
  exact mul_le_mul h3 h1 (abs_nonneg _) (by norm_num)

theorem residual {x y b u v d : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (mx : x ≤ 16)
    (my : y ≤ 16) (hb : 0 ≤ b) (mb : b ≤ 2)
    (h : |b^2*(x^2+y^2)-1| ≤ d)
    (hu : |4*x^2*(u+x*b^3)+1| ≤ d) (hv : |v+3*y*b^3| ≤ d) :
    |u - fx 1 x y| ≤ 512*d ∧ |v - fy 1 x y| ≤ 512*d := by
  have hd := (abs_nonneg _).trans h
  have hl : 1 ≤ leg x y := hx.trans (Real.le_sqrt_of_sq_le (by nlinarith))
  have h3 := cube hl hb mb (d := d) (by rw [leg, Real.sq_sqrt (by positivity)]; exact h)
  have px : 0 < x := by linarith
  have hu' : |u+x*b^3+1/(4*x^2)| ≤ d := by
    have e : 4*x^2*(u+x*b^3+1/(4*x^2)) = 4*x^2*(u+x*b^3)+1 := by field_simp
    rw [← e, abs_mul, abs_of_pos (by positivity : 0 < 4*x^2)] at hu
    exact (le_mul_of_one_le_left (abs_nonneg _) (by nlinarith : 1 ≤ 4*x^2)).trans hu
  constructor
  · rw [show u - fx 1 x y = u+x*b^3+1/(4*x^2) - x*(b^3-(leg x y)⁻¹^3) by
          unfold fx; simp only [div_eq_mul_inv, inv_pow]; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_pos px]
    nlinarith [mul_le_mul mx h3 (abs_nonneg _) (by norm_num)]
  · rw [show v - fy 1 x y = v+3*y*b^3 - 3*y*(b^3-(leg x y)⁻¹^3) by
          unfold fy; simp only [div_eq_mul_inv, inv_pow]; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_pos (by linarith : 0 < 3*y)]
    nlinarith [mul_le_mul (by linarith : 3*y ≤ 48) h3 (abs_nonneg _) (by norm_num)]

end ThreeBody.Escape.Cells
