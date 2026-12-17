module

public import AxialCorrection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-52: pointwise force and side-length errors in the axial bootstrap box. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.Axial

private theorem cube_error {x : ℝ} (lo : 19/20 ≤ x) (hi : x ≤ 21/20) :
    |1 - 1/x^3| ≤ 4*|x-1| := by
  have hx : 0 < x := by linarith
  have h : (x^2+x+1)/x^3 ≤ 4 := by
    calc
      _ ≤ ((21/20 : ℝ)^2+21/20+1)/(19/20)^3 := by gcongr
      _ ≤ 4 := by norm_num
  rw [show 1 - 1/x^3 = (x^2+x+1)/x^3 * (x-1) by field_simp; ring,
    abs_mul, abs_of_pos (by positivity : 0 < (x^2+x+1)/x^3)]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

/- Extract the linear part in the side excess `d-r` before estimating.
The remaining rational coefficient multiplies its square. -/
private theorem radial_split {r z d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    radialRem r z d =
      (r-1)*(1-1/r^3) + (18/7)*(d-r-z^2/2) +
      (18/7)*(d-r)*(1/d^3-1) + (6/7)*(d-r)^2*((d+2*r)/(r^2*d^3)) := by
  unfold radialRem
  field_simp
  ring

theorem raw {r z d b : ℝ} (hb : 0 < b) (small : b ≤ 1/256)
    (hr : |r-1| ≤ 2*b^2) (hz : |z| ≤ b) (hd : 0 < d) (sq : d^2 = r^2+z^2) :
    |radialRem r z d| ≤ 128*b^4 ∧ |axialRem z d| ≤ 24*b^3 ∧ |d-r-z^2/2| ≤ 4*b^4 := by
  have hb2 := pow_le_pow_left₀ hb.le small 2
  have rlo : 19/20 ≤ r := by linarith [(abs_le.mp hr).1]
  have rhi : r ≤ 21/20 := by linarith [(abs_le.mp hr).2]
  have rp : 0 < r := by linarith
  have rd : r ≤ d := le_of_sq_le_sq (by rw [sq]; exact le_add_of_nonneg_right (sq_nonneg _)) hd.le
  have gap : |d-r| ≤ b^2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr rd)]
    calc
      _ ≤ (d-r)*(d+r) := le_mul_of_one_le_right (sub_nonneg.mpr rd) (by linarith)
      _ = z^2 := by linarith
      _ ≤ b^2 := sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2
  have side : |d-1| ≤ 3*b^2 := by linarith [abs_sub_le d r 1]
  have dhi : d ≤ 21/20 := by linarith [(abs_le.mp side).2]
  have dist : |d-r-z^2/2| ≤ 4*b^4 := by
    rw [show d-r-z^2/2 = (r-d)*((d-1)+(r-1))/2 by linarith,
      abs_div, abs_mul, abs_sub_comm r d, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ b^2*(3*b^2+2*b^2)/2 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul gap ((abs_add_le ..).trans (add_le_add side hr))
            (abs_nonneg _) (sq_nonneg _)) (by norm_num)
      _ ≤ 4*b^4 := by linarith [show 0 ≤ b^4 by positivity]
  have rc : |1-1/r^3| ≤ 8*b^2 := by linarith [cube_error rlo rhi]
  have dc : |1-1/d^3| ≤ 12*b^2 := by linarith [cube_error (rlo.trans rd) dhi]
  refine ⟨?_, ?_, dist⟩
  · have coeff : (d+2*r)/(r^2*d^3) ≤ 5 := by
      have dlo := rlo.trans rd
      calc
        _ ≤ (21/20+2*(21/20 : ℝ))/((19/20)^2*(19/20)^3) := by gcongr
        _ ≤ 5 := by norm_num
    rw [radial_split rp hd]
    refine (abs_add_le ..).trans ((add_le_add_left (abs_add_le ..) _).trans ?_)
    refine (add_le_add_left (add_le_add_left (abs_add_le ..) _) _).trans ?_
    simp only [abs_mul, abs_pow, abs_of_pos (show (0:ℝ) < 18/7 by norm_num),
      abs_of_pos (show (0:ℝ) < 6/7 by norm_num),
      abs_of_pos (show 0 < (d+2*r)/(r^2*d^3) by positivity), abs_sub_comm (1/d^3) 1]
    calc
      _ ≤ 2*b^2*(8*b^2) + (18/7)*(4*b^4) +
          (18/7)*b^2*(12*b^2) + (6/7)*(b^2)^2*5 := by gcongr
      _ ≤ 128*b^4 := by linarith [show 0 ≤ b^4 by positivity]
  · rw [show axialRem z d = 2*z*(1-1/d^3) by unfold axialRem; ring,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ 2*b*(12*b^2) := by gcongr
      _ = 24*b^3 := by ring

end ThreeBody.Foundation.Axial
