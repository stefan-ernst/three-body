module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-179. Retain the small Schur shear when undoing a resonant
change of basis. The analytic conjugacies are external inputs. -/
@[expose] public noncomputable section
namespace ThreeBody.TidalResonance

/-- In a unitary triangularization the diagonal squared lengths sum
to at least two. Compare the Frobenius norm in singular coordinates. -/
theorem offdiag {b s d : ℝ} (hs : 1 ≤ s) (hd : 2 ≤ d)
    (trace : d + b^2 = s^2 + (s⁻¹)^2) : b ≤ 2*(s-1) := by
  have sp : 0 < s := by linarith
  have inv := inv_mul_cancel₀ sp.ne'
  have lower : 2-s ≤ s⁻¹ := by
    apply le_of_mul_le_mul_right _ sp
    nlinarith [sq_nonneg (s-1)]
  have upper : s⁻¹ ≤ s := by
    apply le_of_mul_le_mul_right _ sp
    nlinarith
  have eq : b^2 ≤ (s-s⁻¹)^2 := by nlinarith
  have : b ≤ s-s⁻¹ := by nlinarith
  linarith

/-- Upper entry of successive triangular powers. No eigenvalue gap
in the denominator, and the loss proportional to time retains `‖b‖`. -/
theorem shear (a b c : ℂ) (x : ℕ → ℂ) (r : ℝ) (hr : 1 ≤ r)
    (ha : ‖a‖ ≤ r) (hc : ‖c‖ ≤ r) (zero : x 0 = 0)
    (step : ∀ i, x (i+1) = a*x i + b*c^i) (n : ℕ) :
    ‖x n‖ ≤ n * ‖b‖ * r^n := by
  have rp : 0 ≤ r := by linarith
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    rw [step]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, Nat.cast_succ, pow_succ]
    have h := mul_le_mul ha ih (norm_nonneg _) rp
    have g := (pow_le_pow_left₀ (norm_nonneg _) hc n).trans
      (le_mul_of_one_le_right (pow_nonneg rp n) hr)
    linarith only [h, mul_le_mul_of_nonneg_left g (norm_nonneg b)]

variable {A : Type*} [NormedRing A]

/-- Estimate the product with the unused future factors frozen.
At `k=0` this gives the bootstrap bound needed for the next error. -/
theorem frozen (a : A) (e u : ℕ → A) (n : ℕ) (P ε : ℝ)
    (hp : 0 ≤ P) (he : 0 ≤ ε)
    (powers : ∀ k ≤ n, ‖a^k‖ ≤ P) (err : ∀ i < n, ‖e i‖ ≤ ε)
    (start : u 0 = 1) (step : ∀ i < n, u (i+1) = (a + e i)*u i)
    (small : n * P * ε ≤ 1/2) (i k : ℕ) (limit : i+k ≤ n) :
    ‖a^k * u i‖ ≤ P + i*(P*ε*(2*P)) := by
  induction i generalizing k with
  | zero =>
    simpa [start] using powers k (by omega)
  | succ i ih =>
    have hi : i < n := by omega
    have hu : ‖u i‖ ≤ 2*P := by
      have h := ih 0 (by omega)
      rw [pow_zero, one_mul] at h
      have le := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le : (i:ℝ) ≤ n)
        (show 0 ≤ P*ε by positivity)
      have l : (i:ℝ)*P*ε ≤ 1/2 := by linarith
      linarith only [h, mul_le_mul_of_nonneg_right l hp]
    have term : ‖a^k * e i * u i‖ ≤ P*ε*(2*P) :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul (powers k (by omega)) (err i hi) (norm_nonneg _) hp))
        hu (norm_nonneg _) (mul_nonneg hp he))
    rw [step i hi, ← mul_assoc, mul_add, add_mul, ← pow_succ, Nat.cast_succ]
    apply (norm_add_le _ _).trans
    linarith only [ih (k+1) (by omega), term]

/-- `S` pays for the two conjugacies. Only the constant part pays
all of `S`; the coefficient of `n` pays `S*b` instead. -/
theorem product (a L R : A) (e u : ℕ → A) (n : ℕ) (C b ε S δ : ℝ)
    (hc : 0 ≤ C) (hb : 0 ≤ b) (he : 0 ≤ ε)
    (powers : ∀ k ≤ n, ‖a^k‖ ≤ C*(1+n*b)) (err : ∀ i < n, ‖e i‖ ≤ ε)
    (start : u 0 = 1) (step : ∀ i < n, u (i+1) = (a + e i)*u i)
    (small : n * (C*(1+n*b)) * ε ≤ 1/2)
    (cost : ‖L‖*‖R‖ ≤ S) (paid : S*b ≤ δ) :
    ‖L * u n * R‖ ≤ 2*C*(S + n*δ) := by
  let P := C*(1+n*b)
  have hp : 0 ≤ P := by unfold P; positivity
  have h := frozen a e u n P ε hp he powers err start step small n 0 (by omega)
  rw [pow_zero, one_mul] at h
  have hu : ‖u n‖ ≤ 2*P := by
    change (n:ℝ)*P*ε ≤ 1/2 at small
    linarith only [h, mul_le_mul_of_nonneg_right small hp]
  calc
    _ ≤ ‖L‖*‖u n‖*‖R‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = ‖L‖*‖R‖*‖u n‖ := by ring
    _ ≤ S*(2*P) := mul_le_mul cost hu (norm_nonneg _) ((by positivity : 0 ≤ ‖L‖*‖R‖).trans cost)
    _ ≤ _ := by
      unfold P
      linarith only [mul_le_mul_of_nonneg_left paid (by positivity : 0 ≤ 2*C*n)]

/-- After a time shift `t`, discard the nonnegative initial piece
of the signed discounted Gram integral. -/
theorem gain {q q' t H N : ℝ} (hq : 0 ≤ q) (hh : 0 < H)
    (hn : 1 ≤ N) (short : t*N ≤ H)
    (shift : q' ≤ Real.exp (t/(16*H))*q) :
    q' ≤ (1+1/(8*N))*q := by
  have np : 0 < N := by linarith
  have h : t/(16*H) ≤ 1/(16*N) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have m : 1/(16*N) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have x := Real.exp_bound_div_one_sub_of_interval
    (by positivity : 0 ≤ 1/(16*N)) (by linarith)
  apply shift.trans
  apply mul_le_mul_of_nonneg_right _ hq
  apply ((Real.exp_le_exp.mpr h).trans x).trans
  rw [div_le_iff₀ (by linarith : 0 < 1-1/(16*N))]
  field_simp
  linarith

end ThreeBody.TidalResonance
