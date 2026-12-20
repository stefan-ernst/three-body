import ThreeBody.PhaseAmplitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Review.Amplitude
open Finset Complex ThreeBody

def rate (k : Fin 5 → ℤ) (Ω : Fin 5 → ℝ) := ∑ i, (k i : ℝ) * Ω i

-- The cheap branch needs only a test on the constant part of the rates.
-- `a` bounds the coefficient masses of the five offset perturbations.
theorem finiteBox {G K : ℝ} (hg : 0 < G) (size : 4*K ≤ G)
    (Ω a : Fin 5 → ℝ) (ha : ∀ i, 0 ≤ a i) (total : ∑ i, a i ≤ 1/G^2)
    (gap : ∀ k : Fin 5 → ℤ, k ≠ 0 → (∀ i, |(k i:ℝ)| ≤ K) → 1/G < |rate k Ω|)
    (k : Fin 5 → ℤ) (nz : k ≠ 0) (box : ∀ i, |(k i:ℝ)| ≤ K)
    (b : Fin 5 → ℝ) (pert : ∀ i, |b i| ≤ a i) (D : ℕ) :
    let c := rate k Ω
    let A := ∑ i, |(k i:ℝ)| * a i
    (∑ n ∈ range D, 2^n * (A/|c|)^n / |c|) ≤ 2*G ∧
    |(c + rate k b)⁻¹ - c⁻¹ * ∑ n ∈ range D, (-rate k b/c)^n| ≤ (2/|c|)*(1/4)^D := by
  have h := gap k nz box
  have pos := lt_trans (by positivity : 0 < 1/G) h
  have hk := (abs_nonneg _).trans (box 0)
  have small : ∑ i, |(k i:ℝ)| * a i ≤ |rate k Ω|/4 := by
    calc
      _ ≤ ∑ i, K * a i := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (box i) (ha i)
      _ ≤ K * (1/G^2) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left total hk
      _ ≤ 1/G/4 := by field_simp; linarith
      _ ≤ _ := by linarith
  refine ⟨PhaseAmplitude.low_mass hg h (sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (ha i))
    small D,PhaseAmplitude.reciprocal _ _ (abs_pos.mp pos) ?_ D⟩
  unfold rate
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => ?_).trans small)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (pert i) (abs_nonneg _)

-- Above the box, no rate hypothesis, including on the signed primitive.
theorem largeBox {B d L : ℕ} (hd : 0 < d) (large : 2^(B/d) < L)
    (w t : ℝ) (j D : ℕ) {A H : ℝ} (ha : 0 ≤ A) (hh : 0 ≤ H) :
    (2^B : ℕ)^2 < (2*L)^(2*d) ∧
    (∑ n ∈ range D, 2^n * (A^n * j.factorial / (j+n+1).factorial) * H^(j+n+1)) ≤
      H^(j+1) * Real.exp (2*H*A) ∧
    ‖(∫ s in (0:ℝ)..t, (s:ℂ)^j * exp (I*w*s)) -
      exp (I*w*t) * ∑ n ∈ range D, (-I*w)^n * (j.factorial:ℂ) * (t:ℂ)^(j+n+1) /
        ((j+n+1).factorial:ℂ)‖ ≤ |t|^(j+1) * ((|w| * |t|)^D / D.factorial) := by
  refine ⟨by rw [← pow_mul,Nat.mul_comm B]; exact PhaseAmplitude.horizon hd large,
    PhaseAmplitude.mass j D ha hh,?_⟩
  rw [← CellSpectrum.primitive_eq,mul_sum]
  refine le_trans (le_of_eq ?_) (PhaseAmplitude.error w j D t)
  congr 2
  apply sum_congr rfl
  intro n _
  unfold PhaseAmplitude.term PhaseAmplitude.coeff
  ring

-- Coefficient budget to uniform output error, at any fixed address and date.
theorem shared (S p : ℕ) (a : ℕ → ℂ) (x : ℂ) (sum : HasSum a x)
    (bound : ∀ m, ∑ n ∈ range m, 2^n * ‖a n‖ ≤ 2^S) :
    ‖x - ∑ n ∈ range (S+p+3), a n‖ ≤ 1/2^(p+3) := by
  refine (PhaseAmplitude.truncate sum bound _).trans_eq ?_
  rw [Nat.add_assoc,pow_add,div_mul_eq_div_div,div_self (by positivity)]

end Review.Amplitude
