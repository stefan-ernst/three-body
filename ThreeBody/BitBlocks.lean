module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-61. Bit products for polynomial arcs and a two-time Green kernel.
The finite test needs neither a growth promise nor an exact inverse.
The separate block constructor uses determinant exchanges. -/
@[expose] public section
noncomputable section
namespace ThreeBody.BitBlocks
open Set Matrix
open scoped Kronecker

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

/-- Pad to a common width and select one matrix entry. The alphabet
may be one bit or a pair of bits. -/
def path : {n : ℕ} → (Fin n → α → Matrix ι ι ℝ) → (Fin n → α) → Matrix ι ι ℝ
  | 0, _, _ => 1
  | _ + 1, A, w => A 0 (w 0) * path (Fin.tail A) (Fin.tail w)

variable [Fintype α]

/-- One transfer matrix per digit, with no path enumeration. -/
def gram : {n : ℕ} → (Fin n → α → Matrix ι ι ℝ) → Matrix (ι × ι) (ι × ι) ℝ
  | 0, _ => 1
  | _ + 1, A => (∑ a, A 0 a ⊗ₖ A 0 a) * gram (Fin.tail A)

theorem contract {n : ℕ} (A : Fin n → α → Matrix ι ι ℝ) :
    gram A = ∑ w, path A w ⊗ₖ path A w := by
  induction n with
  | zero => simp [gram, path]
  | succ n ih =>
    rw [gram, ih, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => α)),
      Fintype.sum_prod_type, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Matrix.mul_sum]
    simp [path, Fin.consEquiv, ← mul_kronecker_mul]

theorem pointwise {n : ℕ} (A : Fin n → α → Matrix ι ι ℝ) (i j : ι) (w : Fin n → α) :
    path A w i j ^ 2 ≤ gram A (i,i) (j,j) := by
  classical
  rw [contract, Matrix.sum_apply]
  simp only [kroneckerMap_apply, ← sq]
  exact Finset.single_le_sum (f := fun u => path A u i j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ w)

/-- Each split replaces one feature row. The bound applies even to
adaptively chosen starts. -/
theorem exchanges (A : ℕ → Matrix ι ι ℝ) (n : ℕ)
    (step : ∀ k < n, ∃ (j : ι) (c : ι → ℝ),
      2 ≤ |c j| ∧ A (k+1) = (A k).updateRow j (∑ i, c i • A k i)) :
    2^n * |(A 0).det| ≤ |(A n).det| := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨j,c,hc,h⟩ := step n (Nat.lt_succ_self _)
    rw [h, det_updateRow_sum, smul_eq_mul, abs_mul, pow_succ', mul_assoc]
    exact mul_le_mul hc (ih fun k hk => step k (Nat.lt_succ_of_lt hk))
      (by positivity) (abs_nonneg _)

omit [DecidableEq ι] in
/-- Transfer a feature approximation to one output coordinate of
the entire predicted block. Dummy rows also pay the label error. -/
theorem predict (features : ι → ι → ℝ) (c labels : ι → ℝ)
    (L : (ι → ℝ) →ₗ[ℝ] ℝ) {y δ ε : ℝ}
    (fit : |L (∑ i, c i • features i) - y| ≤ δ)
    (stored : ∀ i, |labels i - L (features i)| ≤ ε)
    (weights : ∀ i, |c i| ≤ 2) :
    |(∑ i, c i * labels i) - y| ≤ Fintype.card ι * (2 * ε) + δ := by
  have h : |∑ i, c i * (labels i - L (features i))| ≤ Fintype.card ι * (2 * ε) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => show
      |c i * (labels i - L (features i))| ≤ 2 * ε by
        rw [abs_mul]
        exact mul_le_mul (weights i) (stored i) (abs_nonneg _) (by norm_num)
  simp only [mul_sub, Finset.sum_sub_distrib] at h
  simp only [map_sum, map_smul, smul_eq_mul] at fit
  exact (abs_sub_le _ _ _).trans (add_le_add h fit)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The target row can be chosen *after* taking the first exit.
No continuity in the target variable is required. Right derivatives
in the source variable accommodate the joins of the repaired arcs. -/
theorem verify {e b : ℝ → E} {A : ℝ → E →L[ℝ] E}
    {K R : ℝ → ℝ → E →L[ℝ] E} {T M r δ ε B : ℝ}
    (hr : 0 < r) (hm : 0 ≤ M) (he : 0 ≤ ε) (hb : 0 ≤ B)
    (ce : ContinuousOn e (Icc 0 T))
    (de : ∀ s ∈ Ico 0 T, HasDerivWithinAt e (A s (e s) + b s) (Ici s) s)
    (init : ‖e 0‖ ≤ δ)
    (rem : ∀ s ∈ Ico 0 T, ‖e s‖ < r → ‖b s‖ ≤ B)
    (ck : ∀ t ∈ Icc 0 T, ContinuousOn (K t) (Icc 0 t))
    (dk : ∀ t ∈ Icc 0 T, ∀ s ∈ Ico 0 t,
      HasDerivWithinAt (K t) (R t s - K t s * A s) (Ici s) s)
    (diag : ∀ t ∈ Icc 0 T, ‖1 - K t t‖ ≤ 1/2)
    (size : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 t, ‖K t s‖ ≤ M)
    (res : ∀ t ∈ Icc 0 T, ∀ s ∈ Ico 0 t, ‖R t s‖ ≤ ε)
    (test : 2 * (M*δ + T*(ε*r + M*B)) < r) :
    ∀ t ∈ Icc 0 T, ‖e t‖ < r := by
  intro t ht
  by_contra! bad
  let S := {u ∈ Icc 0 T | r ≤ ‖e u‖}
  have closed : IsClosed S := isClosed_Icc.isClosed_le continuousOn_const ce.norm
  have compact : IsCompact S := isCompact_Icc.of_isClosed_subset closed (fun _ h => h.1)
  obtain ⟨u,hu,first⟩ := compact.exists_isLeast ⟨t,ht,bad⟩
  have sub : Ico 0 u ⊆ Ico 0 T := Ico_subset_Ico_right hu.1.2
  have d (s : ℝ) (hs : s ∈ Ico 0 u) :
      HasDerivWithinAt (fun v => K u v (e v)) (R u s (e s) + K u s (b s)) (Ici s) s := by
    convert (dk u hu.1 s hs).clm_apply (de s (sub hs)) using 1
    simp
    abel
  have bound (s : ℝ) (hs : s ∈ Ico 0 u) :
      ‖R u s (e s) + K u s (b s)‖ ≤ ε*r + M*B := by
    have small : ‖e s‖ < r := lt_of_not_ge fun h =>
      hs.2.not_ge (first ⟨Ico_subset_Icc_self (sub hs),h⟩)
    exact (norm_add_le _ _).trans (add_le_add
      (((R u s).le_of_opNorm_le (res u hu.1 s hs) _).trans (mul_le_mul_of_nonneg_left small.le he))
      (((K u s).le_of_opNorm_le (size u hu.1 s (Ico_subset_Icc_self hs)) _).trans
        (mul_le_mul_of_nonneg_left (rem s (sub hs) small) hm)))
  have diff := norm_image_sub_le_of_norm_deriv_right_le_segment
    ((ck u hu.1).clm_apply (ce.mono (Icc_subset_Icc_right hu.1.2)))
    d bound u (right_mem_Icc.mpr hu.1.1)
  rw [sub_zero] at diff
  have start := ((K u 0).le_of_opNorm_le (size u hu.1 0 (left_mem_Icc.mpr hu.1.1)) _).trans
    (mul_le_mul_of_nonneg_left init hm)
  have inc := mul_le_mul_of_nonneg_left hu.1.2 (show 0 ≤ ε*r + M*B by positivity)
  have endpt := (1 - K u u).le_of_opNorm_le (diag u hu.1) (e u)
  change ‖e u - K u u (e u)‖ ≤ 1/2 * ‖e u‖ at endpt
  linarith [hu.2, norm_le_norm_sub_add (e u) (K u u (e u)),
    norm_le_norm_sub_add (K u u (e u)) (K u 0 (e 0))]

end ThreeBody.BitBlocks
