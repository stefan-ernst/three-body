module

public import ThreeBody.ChartDerivative
public import ThreeBody.ChartMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-68. Truncate on a fixed ambient box. The coefficients are common to
every line from the center, and the mass bound is in unshifted variables. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Chart
open Metric MvPolynomial Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section Diagonal
variable {j : ℕ} (A : (ι → ℂ) [×j]→L[ℂ] ℂ) (z : ι → ℝ)

/-- Expand over ordered tuples, allowing repetitions and the empty tuple. -/
private def diagonal : MvPolynomial ι ℝ :=
  ∑ a : Fin j → ι, C (A (fun k => Pi.single (a k) 1)).re *
    ∏ k, (X (a k) - C (z (a k)))

private theorem diagonal_eval (x : ι → ℝ) :
    eval x (diagonal A z) = (A (fun _ => embed (x-z))).re := by
  have expand : embed (x-z) =
      ∑ i, ((x i - z i : ℝ) : ℂ) • (Pi.single i 1 : ι → ℂ) := by
    funext i
    simp [Pi.single_apply, mul_ite]
  rw [expand, A.map_sum (α := fun _ => ι) (fun _ i =>
    ((x i - z i : ℝ) : ℂ) • (Pi.single i 1 : ι → ℂ)), Complex.re_sum,
    diagonal, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [A.map_smul_univ (fun k => ((x (a k) - z (a k) : ℝ) : ℂ))
    (fun k => Pi.single (a k) 1), smul_eq_mul, ← Complex.ofReal_prod,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  simp [mul_comm]

private theorem diagonal_degree : (diagonal A z).totalDegree ≤ j := by
  apply totalDegree_finsetSum_le
  intro a _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _k : Fin j, 1 := sum_le_sum fun _ _ =>
      (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X _)
    _ = _ := by simp

private theorem diagonal_mass (hz : ‖z‖ ≤ 1) :
    mass (diagonal A z) ≤ ‖A‖ * (2 * Fintype.card ι : ℝ)^j := by
  apply (mass_sum _ _).trans
  calc
    _ ≤ ∑ _a : Fin j → ι, ‖A‖ * 2^j := by
      refine sum_le_sum fun a _ => (mass_mul _ _).trans ?_
      apply mul_le_mul _ _ (mass_nonneg _) (norm_nonneg _)
      · rw [mass_C]
        apply (Complex.abs_re_le_norm _).trans
        simpa [Pi.norm_single] using A.le_opNorm (fun k => Pi.single (a k) 1)
      · apply (mass_prod _ _).trans
        calc
          _ ≤ ∏ _k : Fin j, (2 : ℝ) := by
            refine prod_le_prod₀ (fun _ _ => mass_nonneg _) fun k _ => (mass_sub _ _).trans ?_
            rw [mass_X, mass_C]
            have h := (norm_le_pi_norm z (a k)).trans hz
            rw [Real.norm_eq_abs] at h
            linarith
          _ = _ := by simp
    _ = _ := by
      simp [mul_pow]
      ring

end Diagonal

/-- TB-98: expose the radius cost when the chart shrinks with the horizon. -/
theorem ambient_at {r : ℝ} (hr : 0 < r) (K : ℕ)
    (hK : Real.exp (r⁻¹ * (2 * Fintype.card ι)) ≤ (2:ℝ)^K) :
    ∀ (b J : ℕ) (z : ι → ℝ) (f : (ι → ℂ) → ℂ),
      ‖z‖ ≤ 1 → AnalyticOnNhd ℂ f (closedBall (embed z) (2*r)) →
      (∀ u ∈ closedBall (embed z) (2*r), ‖f u‖ ≤ (2 : ℝ)^b) →
      ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ J ∧ mass p ≤ (2 : ℝ)^(b+K*(J+1)) ∧
        ∀ x : ι → ℝ, ‖x-z‖ ≤ r →
          |eval x p - (f (embed x)).re| ≤ 2*2^b / (2 : ℝ)^J := by
  intro b J z f hz hf bd
  let A (j : ℕ) := (j.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ j f (embed z)
  refine ⟨∑ j ∈ range J, diagonal (A j) z, ?_, ?_, ?_⟩
  · exact totalDegree_finsetSum_le fun j hj =>
      (diagonal_degree _ _).trans (mem_range.mp hj).le
  · -- Reserve one radius gap per derivative. The factorial cancels
    -- the apparent extra logarithm in the coefficient budget.
    let δ := r / (J+1 : ℕ)
    have hd : 0 < δ := by unfold δ; positivity
    let a := δ⁻¹ * (2 * Fintype.card ι)
    have hδ : Real.exp a ≤ (2:ℝ)^(K*(J+1)) := by
      unfold a δ
      rw [inv_div, div_eq_mul_inv, mul_assoc, Real.exp_nat_mul, pow_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hK _
    apply (mass_sum _ _).trans
    rw [pow_add]
    have ha : 0 ≤ a := by unfold a; positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left
      ((Real.sum_le_exp_of_nonneg ha J).trans hδ) (by positivity : 0 ≤ (2:ℝ)^b))
    rw [mul_sum]
    refine sum_le_sum fun j hj => (diagonal_mass _ _ hz).trans ?_
    have hj' := (mem_range.mp hj).le
    have room : j * δ ≤ 2*r := by
      have h : (j : ℝ) ≤ (J+1 : ℕ) := Nat.cast_le.mpr (by omega)
      calc
        _ ≤ (J+1 : ℕ) * δ := mul_le_mul_of_nonneg_right h hd.le
        _ = r := mul_div_cancel₀ _ (by positivity)
        _ ≤ _ := by linarith
    have hA : ‖A j‖ ≤ (j.factorial : ℝ)⁻¹ * (2^b * (δ⁻¹)^j) := by
      unfold A
      rw [norm_smul, norm_inv, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (derivative_bound (by positivity) hd j room hf bd)
        (by positivity)
    apply (mul_le_mul_of_nonneg_right hA (by positivity)).trans
    unfold a
    rw [mul_pow, div_eq_mul_inv]
    exact le_of_eq (by ring)
  · intro x hx
    let v := embed (x-z)
    have room : 2 * ‖v‖ ≤ 2*r := mul_le_mul_of_nonneg_left (by simpa [v] using hx)
      (by norm_num)
    have tail := PlanetaryBlocks.normal_tail (line_hol hf room) (M := 2^b)
      (fun t ht => bd _ (by
        have h : ‖t‖ = 2 := by simpa [mem_sphere_iff_norm] using ht
        simpa [mem_closedBall_iff_norm, norm_smul, h] using room)) J
    have endpt : embed z + (1 : ℂ) • v = embed x := by
      simp [v, embed_sub]
    rw [endpt] at tail
    have hc := hf (embed z) (mem_closedBall_self (by positivity))
    simp only [map_sum, diagonal_eval]
    have e := (Complex.abs_re_le_norm _).trans tail
    simpa only [Complex.sub_re, Complex.re_sum, radial_coeff hc, A, v] using e

/-- For fixed chart width the same coefficient budget works at all orders. -/
theorem ambient {r : ℝ} (hr : 0 < r) :
    ∃ C : ℕ, ∀ (b J : ℕ) (z : ι → ℝ) (f : (ι → ℂ) → ℂ),
      ‖z‖ ≤ 1 → AnalyticOnNhd ℂ f (closedBall (embed z) (2*r)) →
      (∀ u ∈ closedBall (embed z) (2*r), ‖f u‖ ≤ (2 : ℝ)^b) →
      ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ J ∧ mass p ≤ (2 : ℝ)^(b+C*(J+1)) ∧
        ∀ x : ι → ℝ, ‖x-z‖ ≤ r →
          |eval x p - (f (embed x)).re| ≤ 2*2^b / (2 : ℝ)^J := by
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (Real.exp (r⁻¹ * (2 * Fintype.card ι)))
    (by norm_num : (1 : ℝ) < 2)
  exact ⟨K,ambient_at hr K hK.le⟩

end ThreeBody.Chart
