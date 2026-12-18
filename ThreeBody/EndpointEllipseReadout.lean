module

public import ThreeBody.EndpointPhase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-125. Stability of rounded rotations, scalar residual and physical
readout. The approximate anomaly need not lie on the unit circle. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Phase.Eccentric
open BlockArc Complex
open BlockLearn (ulp ulp_pos)

theorem ladder {U A : ℕ → ℂ} {t m : ℕ}
    (unit : ∀ j, ‖U j‖ = 1) (sq : ∀ j < m, U (j+1) = U j ^ 2)
    (base : ‖A 0 - U 0‖ ≤ 7 * ulp (t+2*m+16))
    (step : ∀ j < m, ‖A (j+1) - A j ^ 2‖ ≤ 2 * ulp (t+2*m+16)) :
    ∀ j ≤ m, ‖A j - U j‖ ≤ ulp t := by
  let ε := ulp (t+2*m+16)
  have pos : 0 < ε := ulp_pos _
  have cap (j : ℕ) (hj : j ≤ m) : 8 * 4^j * ε ≤ ulp t := by
    apply le_trans (b := 8 * 4^m * ε)
    · gcongr; norm_num
    unfold ε ulp
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,pow_add,pow_add]
    field_simp
    norm_num
  have bound (j : ℕ) (hj : j ≤ m) : ‖A j - U j‖ ≤ 8 * 4^j * ε := by
    induction j with
    | zero => simp only [pow_zero,mul_one]; change _ ≤ 7 * ε at base; linarith
    | succ j ih =>
      have h := ih (by omega)
      have one := (h.trans (cap j (by omega))).trans (BlockLearn.ulp_le_one t)
      have sum : ‖A j + U j‖ ≤ 3 := by
        linarith [norm_add_le (A j) (U j),norm_le_norm_sub_add (A j) (U j),unit j]
      rw [sq j hj]
      apply (norm_sub_le_norm_sub_add_norm_sub _ (A j ^ 2) _).trans
      rw [sq_sub_sq,norm_mul,pow_succ (4:ℝ) j]
      have high := mul_le_mul_of_nonneg_right
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := j)) pos.le
      have s : ‖A (j+1) - A j ^ 2‖ ≤ 2 * ε := step j hj
      linarith [mul_le_mul_of_nonneg_right sum (norm_nonneg (A j - U j))]
  exact fun j hj => (bound j hj).trans (cap j hj)

def radius (z : ℂ) := 1 - 3/5 * z.re

def state (z : ℂ) : Physical → ℝ
  | .inl (i,k) => ![-1,0,1] i * ![z.re-3/5,4/5*z.im,0] k
  | .inr (i,k) => ![-1,0,1] i * ![-z.im/radius z,4/5*z.re/radius z,0] k

theorem clearance {z : ℂ} (hz : ‖z‖ = 1) : 2/5 ≤ radius z := by
  unfold radius
  linarith [le_abs_self z.re,abs_re_le_norm z]

theorem decode {z y : ℂ} (hy : ‖y‖ = 1) (hz : 1/3 ≤ radius z) (i : Physical) :
    |state z i - state y i| ≤ 8 * ‖z-y‖ := by
  have re : |z.re-y.re| ≤ ‖z-y‖ := abs_re_le_norm (z-y)
  have im : |z.im-y.im| ≤ ‖z-y‖ := abs_im_le_norm (z-y)
  have drift : |radius z - radius y| ≤ 3/5 * ‖z-y‖ := by
    rw [show radius z - radius y = -(3/5)*(z.re-y.re) by unfold radius; ring,abs_mul]
    norm_num
    linarith
  have vel (a b : ℝ) (diff : |a-b| ≤ ‖z-y‖) (size : |b| ≤ 1) :
      |a / radius z - b / radius y| ≤ 8 * ‖z-y‖ := by
    have py := clearance hy
    have yp : 0 < radius y := by linarith
    have zp : 0 < radius z := by linarith
    have bnd : |b / radius y| ≤ 5/2 := by
      rw [abs_div,abs_of_pos yp,div_le_iff₀ yp]; linarith
    rw [show a / radius z - b / radius y =
      ((a-b) - (radius z-radius y)*(b/radius y)) / radius z by field_simp; ring,
      abs_div,abs_of_pos zp,div_le_iff₀ zp]
    apply (abs_sub ..).trans
    rw [abs_mul]
    linarith [mul_le_mul drift bnd (abs_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_left hz (norm_nonneg (z-y)),norm_nonneg (z-y)]
  have vx := vel (-z.im) (-y.im) (by rw [neg_sub_neg,abs_sub_comm]; exact im)
    (by simpa [hy] using abs_im_le_norm y)
  have vy := vel (4/5*z.re) (4/5*y.re) (by
    rw [← mul_sub,abs_mul]; norm_num; linarith [norm_nonneg (z-y)])
    (by rw [abs_mul]; norm_num; linarith [abs_re_le_norm y])
  rcases i with ⟨i,k⟩ | ⟨i,k⟩ <;> rw [state,state,← mul_sub,abs_mul] <;>
    apply le_trans (b := 1 * (8 * ‖z-y‖)) _ (by simp) <;>
    apply mul_le_mul _ _ (abs_nonneg _) zero_le_one
  · fin_cases i <;> norm_num
  · fin_cases k <;> norm_num [← mul_sub,abs_mul] <;> linarith [norm_nonneg (z-y)]
  · fin_cases i <;> norm_num
  · fin_cases k
    · exact vx
    · exact vy
    · simp

theorem residual_readout {p : ℕ} {z y : ℂ} {s : ℝ} (hy : ‖y‖ = 1)
    (eval : ‖z - mean (3/5) y * exp (I * ((3/5*s : ℝ) : ℂ))‖ ≤ 32 * ulp (p+32))
    (test : |s-z.im| ≤ 4096 * ulp (p+32)) :
    1/3 ≤ radius z ∧ ∀ i, |state z i - state y i| ≤ ulp (p+6) := by
  have turn : ‖mean (3/5) y * exp (I * ((3/5*s : ℝ) : ℂ)) - y‖ ≤ 3/5 * |s-y.im| := by
    rw [mean,mul_assoc,← exp_add,← mul_add,← ofReal_add,
      show -(3/5)*y.im + 3/5*s = 3/5*(s-y.im) by ring,
      ← mul_sub_one,norm_mul,hy,one_mul]
    apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
    rw [Real.norm_eq_abs,abs_mul]; norm_num
  have close : ‖z-y‖ ≤ 6224 * ulp (p+32) := by
    have d : |s-y.im| ≤ 4096*ulp (p+32) + ‖z-y‖ :=
      (abs_sub_le _ z.im _).trans (add_le_add test (abs_im_le_norm (z-y)))
    linarith [(norm_sub_le_norm_sub_add_norm_sub z _ y).trans (add_le_add eval turn)]
  have small : ulp (p+32) ≤ 1/2^32 := BlockLearn.ulp_anti (by omega : 32 ≤ p+32)
  have hz : 1/3 ≤ radius z := by
    have h := clearance hy
    unfold radius at *
    linarith [(abs_le.mp (abs_re_le_norm (z-y))).2,show (z-y).re = z.re-y.re from rfl]
  refine ⟨hz,fun i => (decode hy hz i).trans ?_⟩
  unfold ulp at close ⊢
  rw [pow_add,← div_div] at close ⊢
  linarith [show (0:ℝ) < 1/2^p by positivity]

end ThreeBody.EndpointDiscovery.Phase.Eccentric
