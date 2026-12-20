module

public import ThreeBody.MatchedRates
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-173. Recover a weak line at a center predicted by the strong lines.
For the interval check, transport the product in the order in which the
field cancels; only then reverse it for the correction operator. -/
@[expose] public noncomputable section
namespace ThreeBody.CellSpectrum
open ClusterWindow Set

private theorem response (x : ℝ) (q : ℕ) :
    ‖node x ^ q - 1‖ ≤ q * |x| := by
  have h : ‖node x‖ ≤ 1 := by
    rw [node, norm_inv]
    apply inv_le_one_of_one_le₀
    simpa using Complex.abs_re_le_norm (1 - Complex.I * x)
  have step : ‖node x - 1‖ ≤ |x| := by
    have eq : node x - 1 = Complex.I * x * node x := by
      linear_combination node_eq x
    rw [eq, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, show node x ^ q * node x - 1 =
      (node x ^ q - 1) * node x + (node x - 1) by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) h).trans ih) step

/-- `x` is the rate error divided by the window scale. No division by
the amplitude or choice of a threshold for the weak line. -/
theorem weak {u c : ℂ} {x ε : ℝ} (q : ℕ)
    (hu : ‖u - c * node x ^ q‖ ≤ ε) :
    ‖u - c‖ ≤ ε + ‖c‖ * (q * |x|) := by
  refine (norm_sub_le_norm_sub_add_norm_sub u (c * node x ^ q) c).trans (add_le_add hu ?_)
  rw [← mul_sub_one, norm_mul]
  exact mul_le_mul_of_nonneg_left (response x q) (norm_nonneg _)

/-- A collected row is checked *after* convolution. The rate functions
may vary arbitrarily with address; only their reality matters here. -/
theorem gate {ι : Type} (s : Finset ι) (c : ι → ℂ) (a : ι → Fin 12 → ℕ)
    (j : ι → ℕ) (k : ι → Fin 5 → ℤ) (Ω : (Fin 12 → ℝ) → Fin 5 → ℝ)
    {H L : ℝ} (cost : ∑ i ∈ s, ‖c i‖ * H ^ j i ≤ L)
    (u : Fin 12 → ℝ) (hu : ∀ b, |u b| ≤ 1) (t : ℝ) (ht : |t| ≤ H) :
    ‖∑ i ∈ s, c i * t ^ j i * (∏ b, (u b : ℂ) ^ a i b) *
      Complex.exp (Complex.I * ((t * ∑ b, (k i b : ℝ) * Ω u b : ℝ) : ℂ))‖ ≤ L := by
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun i _ => ?_).trans cost)
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, norm_mul, norm_mul,
    norm_pow, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (by positivity) ?_).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht _) (norm_nonneg _))
  rw [norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro b _
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact pow_le_one₀ (abs_nonneg _) (hu b)

section Frame
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {P Q A : ℝ → E →L[ℂ] E} {H M ε δ : ℝ}

/-- Use positive elapsed time for either signed system. No estimate
on the size of `A` enters the loss. -/
theorem pairing (hm : 0 ≤ M) (he : 0 ≤ ε)
    (init : ‖1 - Q 0 * P 0‖ ≤ δ)
    (rows : ∀ t ∈ Icc 0 H, DifferentiableAt ℝ P t ∧ DifferentiableAt ℝ Q t ∧
      ‖P t‖ ≤ M ∧ ‖Q t‖ ≤ M ∧ ‖deriv P t - A t * P t‖ ≤ ε ∧
      ‖deriv Q t + Q t * A t‖ ≤ ε)
    (t : ℝ) (ht : t ∈ Icc 0 H) :
    ‖1 - Q t * P t‖ ≤ δ + 2*M*ε*H := by
  let v := fun s => (deriv Q s + Q s * A s) * P s + Q s * (deriv P s - A s * P s)
  have der (s : ℝ) (hs : s ∈ Icc 0 H) :
      HasDerivWithinAt (Q * P) (v s) (Icc 0 H) s := by
    rw [show v s = deriv Q s * P s + Q s * deriv P s by
      unfold v
      rw [add_mul, mul_sub, mul_assoc]
      abel]
    exact ((rows s hs).2.1.hasDerivAt.mul (rows s hs).1.hasDerivAt).hasDerivWithinAt
  have bd (s : ℝ) (hs : s ∈ Ico 0 H) : ‖v s‖ ≤ 2*M*ε := by
    obtain ⟨_,_,hp,hq,hf,hb⟩ := rows s (Ico_subset_Icc_self hs)
    exact (norm_add_le ..).trans ((add_le_add
      ((norm_mul_le ..).trans (mul_le_mul hb hp (norm_nonneg _) he))
      ((norm_mul_le ..).trans (mul_le_mul hq hf (norm_nonneg _) hm))).trans_eq (by ring))
  have drift := norm_image_sub_le_of_norm_deriv_le_segment' der bd t ht
  rw [sub_zero, Pi.mul_apply, Pi.mul_apply, norm_sub_rev] at drift
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Q 0 * P 0) _).trans
    (add_le_add init (drift.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))))

/-- The path correction uses `1-PQ`, whereas Hamiltonian transport
controls `1-QP`. Surjectivity here is only in the finite state fibre. -/
theorem reverse [FiniteDimensional ℂ E] {p q : E →L[ℂ] E}
    (hp : ‖p‖ ≤ M) (hq : ‖q‖ ≤ M) (h : ‖1 - q*p‖ ≤ δ) (small : δ ≤ 1/2) :
    Function.Injective p ∧ ‖1 - p*q‖ ≤ 2*M^2*δ := by
  have hm := (norm_nonneg p).trans hp
  have hd := (norm_nonneg _).trans h
  have low (x : E) : ‖x‖ ≤ 2*M*‖p x‖ := by
    have e := (1 - q*p).le_of_opNorm_le (h.trans small) x
    change ‖x - q (p x)‖ ≤ _ at e
    linarith [norm_sub_norm_le x (q (p x)), q.le_of_opNorm_le hq (p x)]
  have inj : Function.Injective p := by
    intro x y eq
    have e := low (x-y)
    rw [map_sub, eq, sub_self, norm_zero, mul_zero] at e
    exact sub_eq_zero.mp (norm_le_zero_iff.mp e)
  refine ⟨inj, ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_⟩
  have surj : Function.Surjective p.toLinearMap := LinearMap.injective_iff_surjective.mp inj
  intro y
  obtain ⟨x, hx⟩ := surj y
  change p x = y at hx
  rw [← hx, show (1 - p*q) (p x) = p ((1 - q*p) x) by
    change p x - p (q (p x)) = p (x - q (p x))
    rw [map_sub]]
  exact (p.le_of_opNorm_le hp _).trans ((mul_le_mul_of_nonneg_left
    (((1 - q*p).le_of_opNorm_le h x).trans
      (mul_le_mul_of_nonneg_left (low x) hd)) hm).trans_eq (by ring))

end Frame

section Readout
open Complex

/-- The guarded primitive at a specialized angular rate. The constant
of integration has label zero, including for negative dates. -/
def primitive (w : ℝ) : ℕ → ℝ → ℂ
  | 0, t => if w = 0 then t else (exp (I * w * t) - 1) / (I * w)
  | j+1, t => if w = 0 then (t : ℂ)^(j+2) / (j+2) else
      ((t : ℂ)^(j+1) * exp (I * w * t) - (j+1) * primitive w j t) / (I * w)

private theorem atZero (w : ℝ) (j : ℕ) : primitive w j 0 = 0 := by
  induction j with
  | zero => simp [primitive]
  | succ j ih => simp [primitive, ih]

private theorem primitive_deriv (w : ℝ) (j : ℕ) (t : ℝ) :
    HasDerivAt (primitive w j) ((t : ℂ)^j * exp (I * w * t)) t := by
  have dt := (hasDerivAt_id' t).ofReal_comp
  by_cases hw : w = 0
  · subst w
    have eq : primitive 0 j = fun x : ℝ => (x : ℂ)^(j+1) / (j+1) := by
      funext x
      cases j with
      | zero => simp [primitive]
      | succ j => simp [primitive, show (j:ℂ)+1+1 = j+2 by ring]
    rw [eq]
    apply ((dt.fun_pow (j+1)).div_const _).congr_deriv
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, ofReal_one, ofReal_zero,
      mul_one, mul_zero, zero_mul, exp_zero]
    rw [div_eq_iff (by exact_mod_cast Nat.succ_ne_zero j : (j:ℂ)+1 ≠ 0)]
    ring
  have nz : I * w ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hw)
  have de := (dt.const_mul (I * w)).cexp
  induction j with
  | zero =>
    rw [show primitive w 0 = fun x : ℝ => (exp (I*w*x) - 1) / (I*w) by
      funext x; simp [primitive, hw]]
    apply ((de.sub_const 1).div_const _).congr_deriv
    rw [div_eq_iff nz]
    simp
  | succ j ih =>
    rw [show primitive w (j+1) = fun x : ℝ =>
      ((x : ℂ)^(j+1) * exp (I*w*x) - (j+1) * primitive w j x) / (I*w) by
        funext x; simp [primitive, hw]]
    apply ((((dt.fun_pow (j+1)).fun_mul de).sub
      (ih.const_mul ((j:ℂ)+1))).div_const _).congr_deriv
    rw [div_eq_iff nz]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, ofReal_one]
    ring

theorem primitive_eq (w : ℝ) (j : ℕ) (t : ℝ) :
    primitive w j t = ∫ x in (0:ℝ)..t, (x : ℂ)^j * exp (I * w * x) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => primitive_deriv w j x) (Continuous.intervalIntegrable (by fun_prop) _ _),
    atZero, sub_zero]

/-- The *value* has a removable singularity, even when separate
coefficients in the nonzero branch grow without bound. -/
theorem crossing (w : ℝ) (j : ℕ) (t : ℝ) :
    ‖primitive w j t - primitive 0 j t‖ ≤ |w| * |t|^(j+2) := by
  rw [primitive_eq, primitive_eq, ← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := |t|^j * (|w| * |t|)) ?_).trans_eq (by rw [sub_zero]; ring)
  intro x hx
  have ht : |x| ≤ |t| := abs_le.mpr (uIcc_subset_Icc
    (show (0:ℝ) ∈ Icc (-|t|) |t| from ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩)
    (abs_le.mp le_rfl) (uIoc_subset_uIcc hx))
  rw [ofReal_zero, mul_zero, zero_mul, exp_zero, ← mul_sub, mul_assoc,
    ← ofReal_mul, norm_mul, norm_pow, norm_real, Real.norm_eq_abs]
  refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ht _) ?_ (norm_nonneg _) (by positivity)
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

end Readout
end ThreeBody.CellSpectrum
