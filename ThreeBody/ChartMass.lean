module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity

/-! TB-68. A coefficient budget that also controls every value on the
scaled real unit cube. It is independent of the ambient dimension. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Chart
open MvPolynomial Finset
variable {ι α : Type*}

def embed (x : ι → ℝ) : ι → ℂ := fun i => x i

@[simp] theorem embed_apply (x : ι → ℝ) (i : ι) : embed x i = (x i : ℂ) := rfl

theorem embed_sub (x y : ι → ℝ) : embed (x-y) = embed x - embed y := by
  ext i
  simp

@[simp] theorem norm_embed [Fintype ι] (x : ι → ℝ) : ‖embed x‖ = ‖x‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
      simpa using norm_le_pi_norm x i
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
      simpa using norm_le_pi_norm (embed x) i

def mass (p : MvPolynomial ι ℝ) : ℝ := ∑ d ∈ p.support, |p.coeff d|

theorem mass_nonneg (p : MvPolynomial ι ℝ) : 0 ≤ mass p :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem mass_on (p : MvPolynomial ι ℝ) {s : Finset (ι →₀ ℕ)} (h : p.support ⊆ s) :
    mass p = ∑ d ∈ s, |p.coeff d| := by
  exact sum_subset h fun i _ hi => by simp [notMem_support_iff.mp hi]

theorem coeff_le_mass (p : MvPolynomial ι ℝ) (d : ι →₀ ℕ) : |p.coeff d| ≤ mass p := by
  by_cases hd : d ∈ p.support
  · exact single_le_sum (f := fun i => |p.coeff i|) (fun _ _ => abs_nonneg _) hd
  · simpa [notMem_support_iff.mp hd] using mass_nonneg p

@[simp] theorem mass_zero : mass (0 : MvPolynomial ι ℝ) = 0 := by simp [mass]

@[simp] theorem mass_monomial (d : ι →₀ ℕ) (a : ℝ) : mass (monomial d a) = |a| := by
  classical
  rw [mass_on _ support_monomial_subset]
  simp

@[simp] theorem mass_C (a : ℝ) : mass (C a : MvPolynomial ι ℝ) = |a| :=
  mass_monomial _ _

@[simp] theorem mass_X (i : ι) : mass (X i : MvPolynomial ι ℝ) = 1 := by
  rw [X, mass_monomial, abs_one]

@[simp] theorem mass_one : mass (1 : MvPolynomial ι ℝ) = 1 := by
  simpa using mass_C (ι := ι) 1

theorem mass_add (p q : MvPolynomial ι ℝ) : mass (p+q) ≤ mass p + mass q := by
  classical
  rw [mass_on _ support_add, mass_on p subset_union_left, mass_on q subset_union_right,
    ← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact abs_add_le _ _

theorem mass_sub (p q : MvPolynomial ι ℝ) : mass (p-q) ≤ mass p + mass q := by
  classical
  rw [mass_on _ (support_sub ι p q), mass_on p subset_union_left,
    mass_on q subset_union_right, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_sub]; exact abs_sub _ _

theorem mass_sum (s : Finset α) (p : α → MvPolynomial ι ℝ) :
    mass (∑ i ∈ s, p i) ≤ ∑ i ∈ s, mass (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (mass_add _ _).trans (add_le_add le_rfl ih)

theorem mass_mul (p q : MvPolynomial ι ℝ) : mass (p*q) ≤ mass p * mass q := by
  conv_lhs => rw [p.as_sum, q.as_sum, sum_mul]
  unfold mass
  rw [sum_mul]
  refine (mass_sum _ _).trans (sum_le_sum fun i _ => ?_)
  rw [mul_sum, mul_sum]
  refine (mass_sum _ _).trans (sum_le_sum fun j _ => ?_)
  rw [monomial_mul_monomial, mass_monomial, abs_mul]

theorem mass_pow (p : MvPolynomial ι ℝ) (n : ℕ) : mass (p^n) ≤ mass p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (mass_mul _ _).trans (mul_le_mul_of_nonneg_right ih (mass_nonneg _))

theorem mass_prod (s : Finset α) (p : α → MvPolynomial ι ℝ) :
    mass (∏ i ∈ s, p i) ≤ ∏ i ∈ s, mass (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (mass_mul _ _).trans (mul_le_mul_of_nonneg_left ih (mass_nonneg _))

theorem eval_le_mass [Fintype ι] (p : MvPolynomial ι ℝ) {x : ι → ℝ} (hx : ‖x‖ ≤ 1) :
    |eval x p| ≤ mass p := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [eval_monomial, abs_mul, Finsupp.prod, abs_prod]
  apply mul_le_of_le_one_right (abs_nonneg _)
  apply prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro j _
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) ((norm_le_pi_norm x j).trans hx)

end ThreeBody.Chart
