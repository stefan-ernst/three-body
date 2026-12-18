module

public import ThreeBody.CellSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-74. Uniform bounds on the divided Lie powers for a step-scaled
polynomial vector field of degree at most five. -/
@[expose] public section
noncomputable section
namespace ThreeBody.CellLie
open MvPolynomial Chart Finset Set

variable {ι : Type} {v : ι → MvPolynomial ι ℝ} {M R : ℝ}

structure Small (v : ι → MvPolynomial ι ℝ) (M R : ℝ) : Prop where
  box : 1 ≤ R
  nonneg : 0 ≤ M
  degree : ∀ i, (v i).totalDegree ≤ 5
  size : ∀ i, mass (v i) ≤ M
  step : 5*M*R^5 ≤ 1/4

namespace Small
variable (a : Small v M R)
include a

theorem deg (i : ι) (n : ℕ) : (term v n (X i)).totalDegree ≤ 5*n+1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [term_succ]
    apply (totalDegree_smul_le _ _).trans
    exact (lie_degree a.degree _).trans (by omega)

theorem size_term (i : ι) (n : ℕ) : mass (term v n (X i)) ≤ (5*M)^n := by
  have hm := a.nonneg
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : ((term v n (X i)).totalDegree : ℝ) ≤ 5*((n:ℝ)+1) := by
      exact_mod_cast (a.deg i n).trans (by omega : 5*n+1 ≤ 5*(n+1))
    rw [term_succ, pow_succ]
    apply (mass_smul _ _).trans
    rw [abs_of_pos (by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_left ((lie_mass a.size hm _).trans
      (mul_le_mul ih (mul_le_mul_of_nonneg_right hd hm) (by positivity) (by positivity)))
        (by positivity : 0 ≤ ((n:ℝ)+1)⁻¹))
    exact le_of_eq (by field_simp)

theorem weighted (i : ι) (n : ℕ) :
    mass (term v n (X i)) * R^(term v n (X i)).totalDegree ≤ R * (1/4)^n := by
  have hr := a.box
  have hr' : 0 ≤ R := zero_le_one.trans hr
  have hm := a.nonneg
  calc
    _ ≤ (5*M)^n * R^(5*n+1) :=
      mul_le_mul (a.size_term i n) (pow_le_pow_right₀ hr (a.deg i n)) (by positivity)
        (by positivity)
    _ = R * (5*M*R^5)^n := by rw [pow_succ, pow_mul, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a.step _) hr'

theorem unit_mass (i : ι) (n : ℕ) : mass (term v n (X i)) ≤ 1 := by
  have hm := a.nonneg
  exact (a.size_term i n).trans (pow_le_one₀ (by positivity)
    ((le_mul_of_one_le_right (by positivity : 0 ≤ 5*M) (one_le_pow₀ a.box)).trans
      (a.step.trans (by norm_num))))

variable [Fintype ι]

theorem value {x : ι → ℝ} (hx : ‖x‖ ≤ R) (i : ι) (n : ℕ) :
    |eval x (term v n (X i))| ≤ R * (1/4)^n :=
  (eval_box a.box hx _).trans (a.weighted i n)

omit a [Fintype ι] in
private theorem reserve (n : ℕ) : ((n:ℝ)+1) * (1/4)^n ≤ 1/2^n := by
  have h : (n:ℝ)+1 ≤ 2^n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
  calc
    _ ≤ 2^n * (1/4:ℝ)^n := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [← mul_pow, ← one_div_pow]; norm_num

theorem lip {x y : ι → ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (i : ι) (n : ℕ) :
    |eval x (term v n (X i)) - eval y (term v n (X i))| ≤ 5*R * ‖x-y‖ := by
  have hr := zero_le_one.trans a.box
  have hd : ((term v n (X i)).totalDegree : ℝ) ≤ 5*((n:ℝ)+1) := by
    exact_mod_cast (a.deg i n).trans (by omega : 5*n+1 ≤ 5*(n+1))
  apply (eval_lip a.box hx hy _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (mul_le_mul (a.weighted i n) hd (by positivity) (by positivity)).trans
  have h : ((n:ℝ)+1) * (1/4)^n ≤ 1 := (reserve n).trans
    (div_le_self zero_le_one (one_le_pow₀ (by norm_num)))
  nlinarith [mul_le_mul_of_nonneg_left h hr]

end Small

variable {z : ℝ → ι → ℝ}

/-- Re-expand about the moving point, with the remaining time `1-t`.
The derivative telescopes exactly, even for order zero. -/
theorem remaining {t : ℝ} (hz : HasDerivAt z (fun i => eval (z t) (v i)) t)
    (p : MvPolynomial ι ℝ) (D : ℕ) :
    HasDerivAt (fun s => ∑ j ∈ range (D+1), (1-s)^j * eval (z s) (term v j p))
      ((1-t)^D * ((D:ℝ)+1) * eval (z t) (term v (D+1) p)) t := by
  have next (j : ℕ) : HasDerivAt (fun s => eval (z s) (term v j p))
      (((j:ℝ)+1) * eval (z t) (term v (j+1) p)) t := by
    simpa only [term_next, ← C_mul', map_mul, eval_C] using chain (v := v) hz (term v j p)
  induction D with
  | zero => simpa using next 0
  | succ D ih =>
    simp only [sum_range_succ _ (D+1)]
    apply (ih.fun_add ((((hasDerivAt_id' t).const_sub 1).fun_pow (D+1)).fun_mul
      (next (D+1)))).congr_deriv
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

/-- Keep the factor from the first omitted power. This leaves room
for independent perturbations in a certificate's base inclusion. -/
theorem Small.quarter [Fintype ι] (a : Small v M R)
    (hz : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt z (fun i => eval (z t) (v i)) t)
    (bz : ∀ t ∈ Icc (0:ℝ) 1, ‖z t‖ ≤ R) (i : ι) (D : ℕ) :
    |(∑ j ∈ range (D+1), eval (z 0) (term v j (X i))) - z 1 i| ≤ R * (1/2^D) / 4 := by
  have h := unit_change (M := R * (1/2^D) / 4)
    (fun t ht => remaining (v := v) (hz t ht) (X i) D)
  rw [abs_sub_comm]
  suffices bd : ∀ t ∈ Icc (0:ℝ) 1,
      |(1-t)^D * ((D:ℝ)+1) * eval (z t) (term v (D+1) (X i))| ≤ R * (1/2^D) / 4 by
    have e : ∑ j ∈ range (D+1), (1-(1:ℝ))^j * eval (z 1) (term v j (X i)) = z 1 i := by
      rw [sum_range_succ']
      simp
    simpa only [e, sub_zero, one_pow, one_mul] using h bd
  intro t ht
  have hr := zero_le_one.trans a.box
  rw [abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (by positivity))]
  have first := pow_le_one₀ (sub_nonneg.mpr ht.2) (sub_le_self 1 ht.1) (n := D)
  apply (mul_le_mul (mul_le_mul_of_nonneg_right first (by positivity : 0 ≤ (D:ℝ)+1))
    (a.value (bz t ht) i (D+1)) (abs_nonneg _) (by positivity)).trans
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left (Small.reserve D) hr]

theorem Small.tail [Fintype ι] (a : Small v M R)
    (hz : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt z (fun i => eval (z t) (v i)) t)
    (bz : ∀ t ∈ Icc (0:ℝ) 1, ‖z t‖ ≤ R) (i : ι) (D : ℕ) :
    |(∑ j ∈ range (D+1), eval (z 0) (term v j (X i))) - z 1 i| ≤ R * (1/2^D) := by
  have hr := zero_le_one.trans a.box
  exact (a.quarter hz bz i D).trans (div_le_self (by positivity) (by norm_num))

end ThreeBody.CellLie
