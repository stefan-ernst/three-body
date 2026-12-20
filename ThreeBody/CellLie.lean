module

public import ThreeBody.ChartMass
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-74. A single polynomial derivation controls both time derivatives
along a polynomial ODE and changes in the initial point. -/
@[expose] public section
noncomputable section
namespace ThreeBody.CellLie
open Chart MvPolynomial Finset Set

variable {ι : Type} {v : ι → MvPolynomial ι ℝ} {M R : ℝ} {K : ℕ}

theorem mass_smul (a : ℝ) (p : MvPolynomial ι ℝ) : mass (a • p) ≤ |a| * mass p := by
  rw [← C_mul']
  exact (mass_mul _ _).trans_eq (by rw [mass_C])

theorem lie_mass (h : ∀ i, mass (v i) ≤ M) (hm : 0 ≤ M) (p : MvPolynomial ι ℝ) :
    mass (mkDerivation ℝ v p) ≤ mass p * (p.totalDegree * M) := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  conv_rhs => rw [mass, sum_mul]
  refine (mass_sum _ _).trans (sum_le_sum fun d hd => ?_)
  rw [mkDerivation_monomial]
  apply (mass_smul _ _).trans
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have deg : (∑ i ∈ d.support, (d i : ℝ)) ≤ p.totalDegree := by
    exact_mod_cast le_totalDegree hd
  apply le_trans _ (mul_le_mul_of_nonneg_right deg hm)
  rw [sum_mul, Finsupp.sum]
  refine (mass_sum _ _).trans (sum_le_sum fun i _ => ?_)
  simp only [smul_eq_mul]
  apply (mass_mul _ _).trans
  rw [mass_monomial, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (h i) (by positivity)

theorem lie_degree {R : Type} [CommRing R] {v : ι → MvPolynomial ι R}
    (h : ∀ i, (v i).totalDegree ≤ K) (p : MvPolynomial ι R) :
    (mkDerivation R v p).totalDegree ≤ p.totalDegree + K := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [mkDerivation_monomial]
  apply (totalDegree_smul_le _ _).trans
  apply totalDegree_finsetSum_le
  intro i _
  simp only [smul_eq_mul]
  apply (totalDegree_mul _ _).trans
  refine Nat.add_le_add ((totalDegree_monomial_le _ _).trans ?_) (h i)
  exact le_trans (Finsupp.sum_le_sum_index (show d - Finsupp.single i 1 ≤ d from tsub_le_self)
    (fun _ _ => monotone_id) (fun _ _ => rfl)) (le_totalDegree hd)

variable [Fintype ι]

theorem eval_box_hom {𝕜 : Type} [NormedField 𝕜] (f : ℝ →+* 𝕜)
    (hf : ∀ a, ‖f a‖ = |a|) (hr : 1 ≤ R) {x : ι → 𝕜} (hx : ‖x‖ ≤ R)
    (p : MvPolynomial ι ℝ) : ‖eval₂Hom f x p‖ ≤ mass p * R^p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  unfold mass
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
  rw [eval₂Hom_monomial, norm_mul, hf, Finsupp.prod, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply le_trans _ (pow_le_pow_right₀ hr (le_totalDegree hd))
  rw [Finsupp.sum, ← prod_pow_eq_pow_sum]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm x i).trans hx) _

theorem eval_box (hr : 1 ≤ R) {x : ι → ℝ} (hx : ‖x‖ ≤ R) (p : MvPolynomial ι ℝ) :
    |eval x p| ≤ mass p * R^p.totalDegree :=
  eval_box_hom (RingHom.id ℝ) (fun _ => rfl) hr hx p

omit [Fintype ι] in
theorem chain {z : ℝ → ι → ℝ} {t : ℝ}
    (hz : HasDerivAt z (fun i => eval (z t) (v i)) t) (p : MvPolynomial ι ℝ) :
    HasDerivAt (fun s => eval (z s) p) (eval (z t) (mkDerivation ℝ v p)) t := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const t c
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X, Derivation.leibniz, smul_eq_mul, map_add, mkDerivation_X]
    exact (hp.fun_mul (hasDerivAt_pi.mp hz i)).congr_deriv (by ring)

theorem unit_change {f g : ℝ → ℝ} (df : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (bd : ∀ t ∈ Icc (0:ℝ) 1, |g t| ≤ M) : |f 1 - f 0| ≤ M := by
  simpa using (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (df t ht).hasDerivWithinAt) (fun t ht => bd t ht)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)

theorem eval_lip (hr : 1 ≤ R) {x y : ι → ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (p : MvPolynomial ι ℝ) :
    |eval x p - eval y p| ≤ (mass p * R^p.totalDegree) * p.totalDegree * ‖x-y‖ := by
  let w : ι → MvPolynomial ι ℝ := fun i => C ((x-y) i)
  let z := fun t : ℝ => y + t • (x-y)
  have dz (t : ℝ) : HasDerivAt z (fun i => eval (z t) (w i)) t := by
    simpa only [w,z,eval_C,one_smul] using ((hasDerivAt_id' t).smul_const (x-y)).const_add y
  have hm := lie_mass (v := w) (fun i => by
    simp only [w,mass_C]
    exact norm_le_pi_norm (x-y) i) (norm_nonneg _) p
  have hd := lie_degree (v := w) (K := 0) (fun _ => (totalDegree_C _).le) p
  have e : z 1 = x := by simp [z]
  have e' : z 0 = y := by simp [z]
  conv_lhs => rw [← e, ← e']
  apply unit_change (fun t _ => chain (v := w) (dz t) p)
  intro t ht
  have hz : ‖z t‖ ≤ R := by
    rw [show z t = (1-t) • y + t • x by simp [z, sub_smul, smul_sub]; abel]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
      nlinarith [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht.2),
        mul_le_mul_of_nonneg_left hx ht.1])
  apply (eval_box hr hz _).trans
  have : 0 ≤ R := by linarith
  apply le_trans (mul_le_mul hm (pow_le_pow_right₀ hr hd) (by positivity) ((mass_nonneg _).trans hm))
  simp only [add_zero]
  exact le_of_eq (by ring)

end ThreeBody.CellLie
