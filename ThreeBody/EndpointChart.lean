module

public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! R19a. A finite menu of terminal shears, without a nonsingular
fixed position or fixed momentum projection. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointChart
open Matrix Polynomial Complex Set

abbrev Block (n : ℕ := 9) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

def pencil (A B : Block n) : ℂ[X] :=
  det ((X : ℂ[X]) • B.map C + A.map C)

theorem at_shear (A B : Block n) (s : ℂ) :
    (pencil A B).eval s = det (s • B + A) := by
  change (evalRingHom s) (det _) = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [smul_eq_mul]
  exact mul_comm _ _

/-- Vertical tangent columns are isotropic. Thus the two complex
evaluations multiply to the Gram determinant for real data. -/
theorem pair (A B : Block n) (symm : Bᵀ * A = Aᵀ * B) :
    (pencil A B).eval (-I) * (pencil A B).eval I = det (Aᵀ * A + Bᵀ * B) := by
  rw [at_shear, at_shear, ← det_transpose, ← det_mul]
  congr 1
  rw [transpose_add, transpose_smul, add_mul, mul_add, mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, neg_mul, I_mul_I, neg_neg, one_smul, symm, neg_smul]
  abel

def node (i : Fin (n+1)) : ℂ := i.val

def weight (s : ℂ) (n : ℕ := 9) : ℝ :=
  ∑ i : Fin (n+1), ‖(Lagrange.basis Finset.univ node i).eval s‖

theorem sample_bound (A B : Block n) (s : ℂ) {e : ℝ}
    (h : ∀ i : Fin (n+1), ‖det (node i • B + A)‖ ≤ e) :
    ‖(pencil A B).eval s‖ ≤ e * weight s n := by
  have inj : InjOn (node (n := n)) (↑(Finset.univ : Finset (Fin (n+1)))) := by
    intro i _ j _ he
    exact Fin.ext (Nat.cast_injective (R := ℂ) he)
  have deg : (pencil A B).degree < (Finset.univ : Finset (Fin (n+1))).card := by
    have hn : (pencil A B).natDegree ≤ n := by
      simpa [pencil] using natDegree_det_X_add_C_le B A
    refine degree_le_natDegree.trans_lt ?_
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_lt]
    omega
  have eq := Lagrange.eq_interpolate inj deg
  calc
    _ = ‖∑ i : Fin (n+1), det (node i • B + A) *
        (Lagrange.basis Finset.univ node i).eval s‖ := by
          conv_lhs => rw [eq, Lagrange.interpolate_apply, eval_finsetSum]
          simp only [eval_mul, eval_C, at_shear]
    _ ≤ _ := by
      rw [weight, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

/-- A selector using *rounded* determinant magnitudes, with slack for
both the search and the final invertibility test. -/
theorem select (A B : Block n) (symm : Bᵀ * A = Aᵀ * B)
    {e : ℝ}
    (margin : (4*e * weight (-I) n) * (4*e * weight I n) < ‖det (Aᵀ * A + Bᵀ * B)‖)
    (score : Fin (n+1) → ℝ)
    (round : ∀ i, |score i - ‖det (node i • B + A)‖| ≤ e) :
    (∃ i, 3*e < score i) ∧
    ∀ i, 3*e < score i → 2*e < ‖det (node i • B + A)‖ := by
  constructor
  · by_contra! bad
    have h (i : Fin (n+1)) : ‖det (node i • B + A)‖ ≤ 4*e := by
      linarith [(abs_le.mp (round i)).1, bad i]
    rw [← pair A B symm, norm_mul] at margin
    exact (not_le.mpr margin) (mul_le_mul (sample_bound A B _ h) (sample_bound A B _ h)
      (norm_nonneg _) ((norm_nonneg _).trans (sample_bound A B _ h)))
  · intro i hi
    linarith [(abs_le.mp (round i)).2]

/-- Maximizing the computed score bounds *all* other exact samples
relative to the chosen one. This step does not divide by a tiny score. -/
theorem relative {A B : Block n} {score : Fin (n+1) → ℝ} {e : ℝ}
    (round : ∀ i, |score i - ‖det (node i • B + A)‖| ≤ e)
    (pass : ∃ i, 3*e < score i)
    {s : Fin (n+1)} (best : ∀ i, score i ≤ score s) (i : Fin (n+1)) :
    ‖det (node i • B + A)‖ ≤ 2 * ‖det (node s • B + A)‖ := by
  obtain ⟨j,hj⟩ := pass
  linarith [(abs_le.mp (round i)).1, (abs_le.mp (round s)).2, best j, best i]

/-- A nearby singular shear forces a large relative secant. Apply to
`t = -1/λ` for an eigenvalue of the terminal momentum slope. -/
theorem slope {D : ℝ → ℝ} {s C μ : ℝ} (hC : 1 ≤ C) (nz : D s ≠ 0)
    (secant : ∀ t : ℝ, |t| ≤ 1 → |D (s+t) - D s| ≤ C * |D s| * |t|)
    (root : μ ≠ 0 → D (s + -μ⁻¹) = 0) : |μ| ≤ C := by
  by_contra! big
  have h : 0 < |μ| := by linarith
  have h₁ : abs (-μ⁻¹) ≤ 1 := by
    rw [abs_neg, abs_inv]
    exact inv_le_one_of_one_le₀ (hC.trans big.le)
  have he := secant _ h₁
  rw [root (abs_pos.mp h), zero_sub, abs_neg, abs_neg, abs_inv, ← div_eq_mul_inv,
    le_div_iff₀ h, mul_comm C] at he
  exact big.not_ge (le_of_mul_le_mul_left he (abs_pos.mpr nz))

private theorem decreasing {T : ℝ} {f f' : ℝ → ℝ}
    (df : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t)
    (bound : ∀ t ∈ Icc 0 T, f' t ≤ 0) : AntitoneOn f (Icc 0 T) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
    (fun t ht => (df t ht).continuousAt.continuousWithinAt)
    (fun t ht => (df t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => bound t (interior_subset ht))

/-- A single enclosure of integrated danger `J` rules out even a
temporary excursion. Neither the maximum nor its time is an input. -/
theorem occupation {T L y ε : ℝ} {b b' J : ℝ → ℝ}
    (hL : 0 ≤ L) (zero : b 0 = 0) (start : J 0 = 0)
    (db : ∀ t ∈ Icc 0 T, HasDerivAt b (b' t) t)
    (dJ : ∀ t ∈ Icc 0 T, HasDerivAt J (b t) t)
    (pos : ∀ t ∈ Icc 0 T, 0 ≤ b t) (speed : ∀ t ∈ Icc 0 T, b' t ≤ L)
    (readout : |y - J T| ≤ ε) (pass : 2*L*(y+ε) < 1) :
    ∀ t ∈ Icc 0 T, b t < 1 := by
  have grow : MonotoneOn J (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun t ht => (dJ t ht).continuousAt.continuousWithinAt)
      (fun t ht => (dJ t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => pos t (interior_subset ht))
  have dec : AntitoneOn (fun t => b t * b t - 2*L*J t) (Icc 0 T) := by
    apply decreasing (f' := fun t => b' t * b t + b t * b' t - 2*L*b t)
    · exact fun t ht => ((db t ht).mul (db t ht)).sub ((dJ t ht).const_mul _)
    intro t ht
    linarith [mul_le_mul_of_nonneg_right (speed t ht) (pos t ht)]
  intro t ht
  have h := ht.1.trans ht.2
  have hp := dec (left_mem_Icc.mpr h) ht ht.1
  simp only [zero, start, mul_zero, sub_zero] at hp
  have hj : J t ≤ y+ε := by
    linarith [grow ht (right_mem_Icc.mpr h) ht.2, (abs_le.mp readout).1]
  nlinarith [mul_le_mul_of_nonneg_left hj (show 0 ≤ 2*L by positivity)]

/-- Energy comparison for the projected transport. `E` is the squared
L² error relative to the projection, `δ` bounds the omitted forcing. -/
theorem energy {T c δ : ℝ} {E E' : ℝ → ℝ}
    (hT : 0 ≤ T) (hc : 1 ≤ c) (zero : E 0 = 0)
    (dE : ∀ t ∈ Icc 0 T, HasDerivAt E (E' t) t)
    (rate : ∀ t ∈ Icc 0 T, E' t ≤ c*E t + δ^2) :
    E T ≤ Real.exp (c*T) * δ^2 := by
  have dec : AntitoneOn (fun t => Real.exp (-(c*t)) * (E t + δ^2)) (Icc 0 T) := by
    apply decreasing (f' := fun t =>
      Real.exp (-(c*t)) * (-c) * (E t + δ^2) + Real.exp (-(c*t)) * E' t)
    · intro t ht
      have h : HasDerivAt (fun x => -(c*x)) (-c) t := by
        simpa using ((hasDerivAt_id' t).const_mul c).fun_neg
      exact h.exp.mul ((dE t ht).add_const _)
    intro t ht
    have h : E' t ≤ c*(E t + δ^2) := by nlinarith [rate t ht, sq_nonneg δ]
    linarith [mul_le_mul_of_nonneg_left h (Real.exp_pos (-(c*t))).le]
  have h := dec (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  simp only [mul_zero, neg_zero, Real.exp_zero, zero, zero_add, one_mul,
    Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h
  linarith [sq_nonneg δ]

/-- Reading the first row of the selected germ. In normalized coordinates
`P` is the projected endpoint, `G` its inverse momentum row. -/
theorem readout {E : Type*} [NormedAddCommGroup E] {P G : E → E}
    {p v : E} {ε : ℝ} (right : P (G v) = v)
    (lip : ‖P (G v) - P p‖ ≤ 2 * ‖G v - p‖)
    (res : ‖G v - p‖ ≤ ε) : ‖v - P p‖ ≤ 2*ε := by
  rw [← right]
  exact lip.trans (by gcongr)

end ThreeBody.EndpointChart
