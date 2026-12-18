module

public import ThreeBody.BlockInputBits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-108. Rational upper enclosure of a square root that preserves a
weak fifth-power test, even when the test is tight. -/
@[expose] public section
namespace ThreeBody.EndpointDiscovery.Fifth
open BlockLearn

def a (A u : ℚ) := 1 - A*(1+10*u+5*u^2)
def b (A u : ℚ) := A*(5+10*u+u^2)
def gap (A u : ℚ) := a A u ^ 2 - b A u ^ 2 * u
def bits (h : ℕ) := 17*h+51
def upper (A u : ℚ) (h : ℕ) :=
  if gap A u = 0 then a A u / b A u
  else radical (bits h) u⁻¹ + 1/2^(bits h)

variable {h : ℕ} {A u : ℚ} {x : ℝ}

private theorem heights (s : Bits h A) (t : Bits h u) :
    Bits (17*h+39) (gap A u) ∧ Bits (4*bits h+h+1) (upper A u h) := by
  have five : Bits 3 5 := by constructor <;> decide
  have ten : Bits 4 10 := by constructor <;> decide
  have ha := (Bits.one 0).sub (s.mul (((Bits.one 0).add (ten.mul t)).add (five.mul (t.pow 2))))
  have hb := s.mul ((five.add (ten.mul t)).add (t.pow 2))
  refine ⟨((ha.pow 2).sub ((hb.pow 2).mul t)).mono (by omega),?_⟩
  unfold upper
  split
  · exact (ha.div hb).mono (by unfold bits; omega)
  · exact ((t.inv.root _).add ((Bits.one 0).div (Bits.two _))).mono (by omega)

theorem split_slack (sq : x^2 = (u:ℝ)) (A : ℚ) :
    (a A u:ℝ) - (b A u:ℝ)*x = 1 - (A:ℝ)*(1+x)^5 := by
  unfold a b
  push_cast
  rw [← sq]
  ring

private theorem growth {e : ℝ} (he : 0 ≤ e) (small : e ≤ 1) :
    (1+2*e)^5 ≤ 1+810*e := by
  have l := abs_pow_sub_pow_le (1+2*e) (1:ℝ) 5
  rw [abs_of_nonneg (by positivity : 0 ≤ 1+2*e),abs_one,max_eq_left (by linarith),
    add_sub_cancel_left,abs_of_nonneg (by positivity : 0 ≤ 2*e),one_pow] at l
  have h := (le_abs_self _).trans l
  norm_num at h
  have r := pow_le_pow_left₀ (by positivity : 0 ≤ 1+2*e) (by linarith : 1+2*e ≤ 3) 4
  linarith [mul_le_mul_of_nonneg_left r he]

theorem enclose (s : Bits h A) (t : Bits h u) (nonneg : 0 ≤ (A:ℝ))
    (pos : 0 < x) (sq : x^2 = (u:ℝ)) (safe : (A:ℝ)*(1+x)^5 ≤ 1) :
    x ≤ (upper A u h:ℝ) ∧ (A:ℝ)*(1+(upper A u h:ℝ))^5 ≤ 1 ∧
    Bits (4*bits h+h+1) (upper A u h) := by
  obtain ⟨short,size⟩ := heights s t
  have up : 0 < (u:ℝ) := by rw [← sq]; positivity
  have slack := split_slack sq A
  have bp : 0 ≤ (b A u:ℝ) := by unfold b; push_cast; positivity
  have diff : 0 ≤ (a A u:ℝ) - (b A u:ℝ)*x := by linarith
  have prod : (gap A u:ℝ) =
      ((a A u:ℝ) - (b A u:ℝ)*x)*((a A u:ℝ) + (b A u:ℝ)*x) := by
    rw [gap,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_pow,← sq]
    ring
  have bx := mul_nonneg bp pos.le
  by_cases tight : gap A u = 0
  · have eq : (upper A u h:ℝ) = x := by
      have nz : (b A u:ℝ) ≠ 0 := by
        have p : (A:ℝ) ≠ 0 := by
          intro zero
          have z : A = 0 := by exact_mod_cast zero
          simp [gap,a,b,z] at tight
        unfold b
        push_cast
        exact mul_ne_zero p (by positivity)
      rw [tight,Rat.cast_zero] at prod
      rw [upper,ite_eq_left tight,Rat.cast_div,div_eq_iff nz,mul_comm]
      rcases mul_eq_zero.mp prod.symm with z|z <;> linarith
    exact ⟨eq.ge,by rwa [eq],size⟩
  have err := radical_error (bits h) u⁻¹ (inv_pos.mpr (by exact_mod_cast up))
  rw [Rat.cast_inv,Real.sqrt_inv,inv_inv,← sq,Real.sqrt_sq pos.le,ulp] at err
  obtain ⟨lo,hi⟩ := abs_le.mp err
  refine ⟨?_,?_,size⟩ <;>
    rw [upper,ite_eq_right tight,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat]
  · linarith only [lo]
  have gp : 0 < (gap A u:ℝ) := by
    refine lt_of_le_of_ne ?_ (by exact_mod_cast Ne.symm tight)
    rw [prod]
    exact mul_nonneg diff (by linarith)
  have inv : (gap A u:ℝ)⁻¹ ≤ 2^(17*h+39) := by
    exact_mod_cast (le_abs_self _).trans short.inv.mag
  have low := (inv_le_comm₀ gp (by positivity)).mp inv
  have ac : (a A u:ℝ) ≤ 1 := by
    unfold a
    push_cast
    exact sub_le_self _ (by positivity)
  have high := mul_le_mul_of_nonneg_left
    (by linarith : (a A u:ℝ) + (b A u:ℝ)*x ≤ 2) diff
  rw [← prod] at high
  let e := 1/(2:ℝ)^bits h
  have ep : 0 ≤ e := by unfold e; positivity
  have es : e ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by norm_num))
  have scale : 4096*e = ((2:ℝ)^(17*h+39))⁻¹ := by
    unfold e
    rw [show bits h = 17*h+39+12 by unfold bits; omega,pow_add]
    field_simp
    norm_num
  have bound : 1 + ((radical (bits h) u⁻¹:ℝ) + e) ≤ (1+x)*(1+2*e) := by
    change _ ≤ e at hi
    nlinarith
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) bound 5) nonneg).trans
  rw [mul_pow,← mul_assoc]
  apply (mul_le_mul_of_nonneg_left (growth ep es) (by positivity : 0 ≤ (A:ℝ)*(1+x)^5)).trans
  linarith only [slack,high,scale,low,ep,mul_le_mul_of_nonneg_right safe ep]

end ThreeBody.EndpointDiscovery.Fifth
