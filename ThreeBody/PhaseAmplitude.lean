module

public import ThreeBody.CellSpectrum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-176. Integration at the incoming phase with polynomial coefficients,
including a zero frequency. The switch is made once for a label budget. -/
@[expose] public noncomputable section
namespace ThreeBody.PhaseAmplitude
open Finset Set Complex

/-- Charging the whole time horizon is affordable above the label cutoff. -/
theorem horizon {B d L : ℕ} (hd : 0 < d) (large : 2^(B/d) < L) :
    2^(2*B) < (2*L)^(2*d) := by
  have lt : B < (B/d+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (by omega)
  calc
    _ < (2:ℕ)^(2*((B/d+1)*d)) := Nat.pow_lt_pow_right (by decide) (by omega)
    _ = (2*2^(B/d))^(2*d) := by rw [← pow_succ',← pow_mul]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _

theorem low_mass {c A G : ℝ} (hg : 0 < G) (gap : 1/G < |c|)
    (ha : 0 ≤ A) (small : A ≤ |c|/4) (D : ℕ) :
    ∑ n ∈ range D, 2^n * (A/|c|)^n / |c| ≤ 2*G := by
  have pos := lt_trans (by positivity : 0 < 1/G) gap
  have r : 2 * (A/|c|) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ pos]
    linarith
  have s : ∑ n ∈ range D, (1/2:ℝ)^n ≤ 2 := by
    linarith [geom_sum_mul_neg (1/2:ℝ) D,pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) D]
  rw [← Finset.sum_div,div_le_iff₀ pos]
  refine le_trans (b := ∑ n ∈ range D, (1/2:ℝ)^n) (sum_le_sum fun n _ => ?_) ?_
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) r n
  · linarith [(div_lt_iff₀ hg).mp gap]

/-- At low orders the reciprocal is approximated as a polynomial in the
rate perturbation `b`; its error is relative to the constant rate. -/
theorem reciprocal (c b : ℝ) (hc : c ≠ 0) (small : |b| ≤ |c|/4) (D : ℕ) :
    |(c+b)⁻¹ - c⁻¹ * ∑ n ∈ range D, (-b/c)^n| ≤ (2/|c|)*(1/4)^D := by
  have pos := abs_pos.mpr hc
  have margin : |c|/2 ≤ |c+b| := by
    have h := abs_sub (c+b) b
    rw [add_sub_cancel_right] at h
    linarith
  have ne : c+b ≠ 0 := abs_pos.mp (by linarith)
  have ratio : |-b/c| ≤ 1/4 := by
    rw [abs_div,abs_neg,div_le_iff₀ pos]
    linarith
  have eq : (c+b)⁻¹ - c⁻¹ * ∑ n ∈ range D, (-b/c)^n = (c+b)⁻¹ * (-b/c)^D := by
    have h := geom_sum_mul_neg (-b/c) D
    have e : (-b/c)^D = 1 - (∑ n ∈ range D, (-b/c)^n) * (1 - -b/c) := by
      linarith
    rw [e]
    field_simp
    ring
  rw [eq,abs_mul,abs_inv,abs_pow]
  refine mul_le_mul ?_ (pow_le_pow_left₀ (abs_nonneg _) ratio D) (by positivity) (by positivity)
  rw [← one_div,div_le_div_iff₀ (abs_pos.mpr ne) pos]
  linarith

def coeff (w : ℝ) (j n : ℕ) : ℂ :=
  (-I*w)^n * (j.factorial : ℂ) / ((j+n+1).factorial : ℂ)

def term (w : ℝ) (j n : ℕ) (t : ℝ) :=
  coeff w j n * (t:ℂ)^(j+n+1) * exp (I*w*t)

private def row (w : ℝ) (j n : ℕ) (t : ℝ) :=
  (-I*w)^n * (j.factorial : ℂ) / ((j+n).factorial : ℂ) * (t:ℂ)^(j+n) * exp (I*w*t)

private theorem cancel (w : ℝ) (j n : ℕ) (t : ℝ) :
    HasDerivAt (term w j n) (row w j n t - row w j (n+1) t) t := by
  have dt := (hasDerivAt_id' t).ofReal_comp
  have de := (dt.const_mul (I*w)).cexp
  apply ((((dt.fun_pow (j+n+1)).const_mul (coeff w j n)).fun_mul de)).congr_deriv
  simp only [row,coeff,Nat.add_sub_cancel,← Nat.add_assoc,Nat.factorial_succ,
    Nat.cast_mul,ofReal_one,pow_succ (-I*(w:ℂ)) n]
  have hn : ((j+n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (j+n)
  have hf : ((j+n).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (j+n)
  field_simp
  ring

private theorem residual (w : ℝ) (j D : ℕ) (t : ℝ) :
    CellSpectrum.primitive w j t - ∑ n ∈ range D, term w j n t =
      ∫ s in (0:ℝ)..t, row w j D s := by
  have d (s : ℝ) : HasDerivAt (fun x => ∑ n ∈ range D, term w j n x)
      ((s:ℂ)^j * exp (I*w*s) - row w j D s) s := by
    have a := HasDerivAt.fun_sum (u := range D) (A := term w j) (fun n _ => cancel w j n s)
    rw [sum_range_sub'] at a
    have nz : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    simpa only [show row w j 0 s = (s:ℂ)^j * exp (I*w*s) by simp [row,nz]] using a
  have c : Continuous (row w j D) := by unfold row; fun_prop
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => d s) (((show Continuous (fun s : ℝ => (s:ℂ)^j * exp (I*w*s)) by
      fun_prop).sub c).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (c.intervalIntegrable _ _),← CellSpectrum.primitive_eq] at e
  have z : ∑ n ∈ range D, term w j n 0 = 0 := by simp [term]
  rw [z,sub_zero] at e
  rw [← e,sub_sub_cancel]

private theorem factorial (j n : ℕ) :
    (j.factorial:ℝ) * n.factorial ≤ (j+n).factorial := by
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add j n)

/-- Uniform coefficient one-norm bound with auxiliary weight two.
`A` can be the coefficient mass of the whole rate polynomial. -/
theorem mass (j D : ℕ) {A H : ℝ} (ha : 0 ≤ A) (hh : 0 ≤ H) :
    ∑ n ∈ range D, 2^n * (A^n * j.factorial / (j+n+1).factorial) * H^(j+n+1) ≤
      H^(j+1) * Real.exp (2*H*A) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (show 0 ≤ 2*H*A by positivity) D) (pow_nonneg hh (j+1)))
  rw [Finset.mul_sum]
  refine sum_le_sum fun n _ => ?_
  have le : (j.factorial:ℝ) / (j+n+1).factorial ≤ 1 / n.factorial := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact (factorial j n).trans (by exact_mod_cast Nat.factorial_le (Nat.le_succ (j+n)))
  calc
    _ = H^(j+1) * (2*H*A)^n * ((j.factorial:ℝ) / (j+n+1).factorial) := by
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left le (by positivity :
      0 ≤ H^(j+1) * (2*H*A)^n)).trans_eq (by ring)

/-- Factorial residual for every real frequency and signed date. -/
theorem error (w : ℝ) (j D : ℕ) (t : ℝ) :
    ‖CellSpectrum.primitive w j t - ∑ n ∈ range D, term w j n t‖ ≤
      |t|^(j+1) * ((|w| * |t|)^D / D.factorial) := by
  rw [residual]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := |t|^j * ((|w| * |t|)^D / D.factorial)) ?_).trans_eq (by rw [sub_zero]; ring)
  intro s hs
  have ht : |s| ≤ |t| := abs_le.mpr (uIcc_subset_Icc
    (show (0:ℝ) ∈ Icc (-|t|) |t| from ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩)
    (abs_le.mp le_rfl) (uIoc_subset_uIcc hs))
  have le : (j.factorial:ℝ) / (j+D).factorial ≤ 1 / D.factorial := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact factorial j D
  simp only [row,mul_assoc I (w:ℂ),← ofReal_mul,norm_mul,norm_div,
    norm_pow,norm_exp_I_mul_ofReal,norm_neg,norm_I,Complex.norm_real,
    Real.norm_eq_abs,norm_natCast,one_mul,mul_one]
  calc
    _ = |w|^D * ((j.factorial:ℝ) / (j+D).factorial) * |s|^(j+D) := by ring
    _ ≤ |w|^D * (1 / (D.factorial:ℝ)) * |t|^(j+D) := by gcongr
    _ = _ := by ring

/-- Truncate the *shared* auxiliary degree after all products and integrals.
The bound on finite absolute sums suffices; a separate error allocation
per primitive is unnecessary. -/
theorem truncate {E : Type*} [NormedAddCommGroup E] {f : ℕ → E} {x : E} {M : ℝ}
    (sum : HasSum f x) (mass : ∀ m, ∑ n ∈ range m, 2^n * ‖f n‖ ≤ M) (D : ℕ) :
    ‖x - ∑ n ∈ range D, f n‖ ≤ M / 2^D := by
  apply le_of_tendsto (sum.tendsto_sum_nat.sub_const (∑ n ∈ range D, f n)).norm
  filter_upwards [Filter.eventually_ge_atTop D] with m hm
  rw [le_div_iff₀ (by positivity),← sum_range_add_sum_Ico _ hm,add_sub_cancel_left,
    mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) ?_
  rw [Finset.mul_sum]
  refine le_trans (b := ∑ n ∈ Finset.Ico D m, 2^n * ‖f n‖) (sum_le_sum fun n hn => ?_)
    ((sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
      (fun _ _ _ => by positivity)).trans (mass m))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (mem_Ico.mp hn).1)
    (norm_nonneg _)

end ThreeBody.PhaseAmplitude
