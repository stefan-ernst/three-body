module

public import ThreeBody.BlockReference
public import ThreeBody.CellVariation
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-75. Source polynomials keep the low coefficients of the formal
cell identities. Doubling the variables then pays for the entire
coefficient mass of the remaining tail. -/
@[expose] public section
noncomputable section
namespace ThreeBody.BlockLearn.JetTail
open Chart Form MvPolynomial

def ofPoly : Polynomial ℝ →+* P := Polynomial.eval₂RingHom C (X src)

@[simp] theorem ofPoly_C (a : ℝ) : ofPoly (Polynomial.C a) = C a :=
  Polynomial.eval₂_C ..

@[simp] theorem ofPoly_X : ofPoly Polynomial.X = X src :=
  Polynomial.eval₂_X ..

/-- A univariate witness rules out other variables, including terms
that would disappear on setting all other variables to zero. -/
def Agree (N : ℕ) (p : P) (s : PowerSeries ℝ) : Prop :=
  ∃ f : Polynomial ℝ, ofPoly f = p ∧ ∀ j < N, f.coeff j = PowerSeries.coeff j s

variable {N D : ℕ} {p q : P} {s u : PowerSeries ℝ}

theorem Agree.C (N : ℕ) (a : ℝ) : Agree N (MvPolynomial.C a) (PowerSeries.C a) := by
  refine ⟨Polynomial.C a, ofPoly_C a, fun j _ => ?_⟩
  rw [Polynomial.coeff_C, PowerSeries.coeff_C]

theorem Agree.zero (N : ℕ) : Agree N 0 0 := by simpa using Agree.C N 0
theorem Agree.one (N : ℕ) : Agree N 1 1 := by simpa using Agree.C N 1

theorem Agree.mono (h : Agree N p s) {M : ℕ} (le : M ≤ N) : Agree M p s := by
  obtain ⟨f, e, c⟩ := h
  exact ⟨f, e, fun j hj => c j (hj.trans_le le)⟩

theorem Agree.add (h : Agree N p s) (k : Agree N q u) : Agree N (p+q) (s+u) := by
  obtain ⟨f, rfl, hf⟩ := h
  obtain ⟨g, rfl, hg⟩ := k
  refine ⟨f+g, map_add .., fun j hj => ?_⟩
  rw [Polynomial.coeff_add, map_add, hf j hj, hg j hj]

theorem Agree.sub (h : Agree N p s) (k : Agree N q u) : Agree N (p-q) (s-u) := by
  obtain ⟨f, rfl, hf⟩ := h
  obtain ⟨g, rfl, hg⟩ := k
  refine ⟨f-g, map_sub .., fun j hj => ?_⟩
  rw [Polynomial.coeff_sub, map_sub, hf j hj, hg j hj]

theorem Agree.mul (h : Agree N p s) (k : Agree N q u) : Agree N (p*q) (s*u) := by
  obtain ⟨f, rfl, hf⟩ := h
  obtain ⟨g, rfl, hg⟩ := k
  refine ⟨f*g, map_mul .., fun j hj => ?_⟩
  rw [Polynomial.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have e := Finset.mem_antidiagonal.mp ha
  rw [hf a.1 (by omega), hg a.2 (by omega)]

theorem ofPoly_deriv (a : Polynomial ℝ) :
    ofPoly (Polynomial.derivative a) = pderiv src (ofPoly a) := by
  induction a using Polynomial.induction_on with
  | C => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, Polynomial.derivative_mul, map_add, map_mul, ih,
      Polynomial.derivative_X, mul_one, ofPoly_X]
    conv_rhs => rw [map_mul, ofPoly_X, pderiv_mul, pderiv_X_self, mul_one]

theorem Agree.deriv (h : Agree (N+1) p s) :
    Agree N (pderiv src p) (PowerSeries.derivative s) := by
  obtain ⟨a, rfl, ha⟩ := h
  refine ⟨Polynomial.derivative a, ofPoly_deriv a, fun j hj => ?_⟩
  rw [Polynomial.coeff_derivative, PowerSeries.coeff_derivative, ha _ (Nat.succ_lt_succ hj)]

theorem Agree.series (D : ℕ) (s : PowerSeries ℝ) :
    Agree (D+1) (Form.series src (fun j : Fin (D+1) => PowerSeries.coeff j.val s)) s := by
  refine ⟨PowerSeries.trunc (D+1) s, ?_, fun j hj => ?_⟩
  · rw [ofPoly, Polynomial.coe_eval₂RingHom, PowerSeries.eval₂_trunc_eq_sum_range,
      ← Fin.sum_univ_eq_sum_range]
    rfl
  · simp [PowerSeries.coeff_trunc, hj]

def dbl : P →+* P := eval₂Hom C fun i => 2 * X i

@[simp] theorem dbl_C (a : ℝ) : dbl (C a) = C a := eval₂Hom_C ..
@[simp] theorem dbl_X (i : Axis) : dbl (X i) = 2 * X i := eval₂Hom_X' ..

theorem deriv_dbl (p : P) : pderiv src (dbl p) = 2 * dbl (pderiv src p) := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | mul_X p i ih =>
    have d : pderiv src (2 : P) = 0 := by simp [← one_add_one_eq_two]
    rw [map_mul, dbl_X, pderiv_mul, pderiv_mul, ih, d, zero_mul, zero_add,
      pderiv_mul, map_add, map_mul, map_mul, dbl_X]
    by_cases e : i = src
    · simp only [e, pderiv_X_self, map_one]; ring
    · simp only [pderiv_X_of_ne e, map_zero]; ring

theorem mass_dbl_deriv (p : P) : mass (dbl (pderiv src p)) ≤ jet (dbl p) := by
  apply le_trans _ (slope_le _)
  have e : C (1/2 : ℝ) * pderiv src (dbl p) = dbl (pderiv src p) := by
    rw [deriv_dbl, ← mul_assoc, ← map_ofNat (C : ℝ →+* P) 2, ← map_mul]
    norm_num
  conv_lhs => rw [← e]
  refine (mass_mul _ _).trans (mul_le_of_le_one_left (mass_nonneg _) ?_)
  rw [mass_C]
  norm_num

private theorem mass_terms (t : Axis) (a : ℕ → ℝ) (I : Finset ℕ) :
    mass (∑ j ∈ I, C (a j) * X t^j) = ∑ j ∈ I, |a j| := by
  classical
  simp only [C_mul_X_pow_eq_monomial]
  have sub : (∑ j ∈ I, monomial (Finsupp.single t j) (a j)).support ⊆
      I.image (Finsupp.single t) := by
    intro d hd
    by_contra hn
    apply mem_support_iff.mp hd
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have ne : Finsupp.single t j ≠ d := fun e => hn (Finset.mem_image.mpr ⟨j, hj, e⟩)
    simp [ne]
  rw [mass_on _ sub, Finset.sum_image (Finsupp.single_injective t).injOn]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp [(Finsupp.single_injective t).eq_iff, hj]

theorem dbl_term (t : Axis) (a : ℝ) (j : ℕ) :
    dbl (C a * X t^j) = C (a * 2^j) * X t^j := by
  rw [map_mul, dbl_C, map_pow, dbl_X, mul_pow, map_mul, map_pow, map_ofNat, mul_assoc]

/-- For a residual vanishing below order `N`, the weighted mass alone
suffices. In particular the residual may already contain a derivative. -/
theorem Agree.tail (h : Agree N p 0) : mass p ≤ mass (dbl p) * ulp N := by
  obtain ⟨a, rfl, ha⟩ := h
  have e : ofPoly a = ∑ j ∈ a.support, MvPolynomial.C (a.coeff j) * X src^j := by
    conv_lhs => rw [a.as_sum_support_C_mul_X_pow]
    simp only [map_sum, map_mul, ofPoly_C, map_pow, ofPoly_X]
  rw [e, mass_terms, map_sum]
  simp only [dbl_term]
  rw [mass_terms src (fun j => a.coeff j * 2^j), Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hn : N ≤ j := by
    by_contra! lt
    exact Polynomial.mem_support_iff.mp hj (by rw [ha j lt, map_zero])
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^j), mul_assoc, ulp, mul_one_div]
  exact le_mul_of_one_le_right (abs_nonneg _)
    ((one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) hn))

private theorem weight_sum (n : ℕ) :
    (∑ j ∈ Finset.range n, (1/2:ℝ)^j * (1+j)) ≤ 4 := by
  have e : (∑ j ∈ Finset.range n, (1/2:ℝ)^j * (1+j)) + (1/2:ℝ)^n * (4+2*n) = 4 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ, Nat.cast_succ]
      linarith
  exact (le_add_of_nonneg_right (by positivity)).trans e.le

private theorem half_series {d : ℕ} (t : Axis) {v : Fin d → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j, |v j| ≤ B * (1/2)^j.val) : jet (series t v) ≤ 4*B := by
  rw [series, mul_comm]
  refine (jet_sum _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (weight_sum d) hB))
  rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => (jet_term _ _ _).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h j) (by positivity)

variable {v : Fin (D+1) → ℝ} {B : ℝ}

private theorem amplitude_nonneg (h : ∀ j, |v j| ≤ B * (1/4)^j.val) : 0 ≤ B := by
  simpa using (abs_nonneg _).trans (h 0)

theorem jet_series (t : Axis) (h : ∀ j, |v j| ≤ B * (1/4)^j.val) :
    jet (series t v) ≤ 4*B := by
  have hB := amplitude_nonneg h
  refine half_series t hB fun j => (h j).trans (mul_le_mul_of_nonneg_left ?_ hB)
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem jet_dbl_series (t : Axis) (h : ∀ j, |v j| ≤ B * (1/4)^j.val) :
    jet (dbl (series t v)) ≤ 4*B := by
  simp only [series, map_sum, dbl_term]
  refine half_series t (v := fun j => v j * 2^j.val) (amplitude_nonneg h) fun j => ?_
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^j.val)]
  refine (mul_le_mul_of_nonneg_right (h j) (by positivity)).trans ?_
  rw [mul_assoc, ← mul_pow]
  norm_num

end ThreeBody.BlockLearn.JetTail
