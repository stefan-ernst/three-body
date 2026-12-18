module

public import ThreeBody.SimilarityGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-138 / R22c. The time shift enlarges the Fourier tolerance.
Keep the third minimum on the complement of the clusters. Inside,
charge the physical row counts to disjoint coarse parameter balls. -/
@[expose] public section
noncomputable section
namespace ThreeBody.TimeShiftGrid
open MeasureTheory Finset Filter

/-- `a,b,c` are upper dyadic endpoints for the three lengths. Keep
the complete third length, even though only two matches are priced. -/
theorem third {K e A a b c C z : ℝ}
    (hk : 0 < K) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (cut : (K^2*e)^2 = A)
    (event : z ≤ C*a^6*b^4*(e/K)^4) :
    z * (C*K^3/(a*b*c))^4 ≤ C^5 * ((A/c)^2 * (a/b)^2 * (b/c)^2) := by
  have hb := ha.trans_le hab
  have hp := hb.trans_le hbc
  refine (mul_le_mul_of_nonneg_right event
    (by positivity : 0 ≤ (C*K^3/(a*b*c))^4)).trans_eq ?_
  rw [← cut]
  field_simp

def tail (n : ℕ) (v : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n, v i j k

/-- The three octaves are `c/A`, `c/b`, `b/a`, respectively.
There is no logarithmic loss at the first non-cluster octave. -/
theorem tail_le {C : ℝ} (hc : 0 ≤ C) {n : ℕ} {v : ℕ → ℕ → ℕ → ℝ}
    (cap : ∀ i < n, ∀ j < n, ∀ k < n,
      v i j k ≤ C * ((1:ℝ)/2)^i * ((1:ℝ)/2)^j * ((1:ℝ)/2)^k) :
    tail n v ≤ 8*C := by
  have h := RotationGrid.thin n
  unfold tail
  refine le_trans (sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum fun k hk =>
    cap i (mem_range.mp hi) j (mem_range.mp hj) k (mem_range.mp hk)) ?_
  simp only [← mul_sum, ← sum_mul]
  rw [show 8*C = C*2*2*2 by ring]
  gcongr

variable {U : Type*} [MeasurableSpace U] {ν : Measure U} [IsFiniteMeasure ν]

/-- A single coarse moment controls every cluster together. `d` counts
compatible physical pairs divided by the number density of rows. -/
theorem pack {C : ℝ} (hc : 0 ≤ C) {n : ℕ} {ball : ℕ → Set U} {d : ℕ → ℝ}
    {f : U → ℝ} (fi : Integrable f ν) (pos : ∀ x, 0 ≤ f x)
    (meas : ∀ i < n, MeasurableSet (ball i))
    (disj : ∀ i < n, ∀ j < n, i ≠ j → Disjoint (ball i) (ball j))
    (localCount : ∀ i < n, ∀ x ∈ ball i, d i ≤ C * ν.real (ball i) * f x)
    (vol : ∀ i < n, 0 < ν.real (ball i)) :
    ∑ i ∈ range n, d i ≤ C * ∫ x, f x ∂ν := by
  have each (i : ℕ) (hi : i < n) : d i ≤ C * ∫ x in ball i, f x ∂ν := by
    have h := setIntegral_mono_on (μ := ν) (integrable_const (d i)).integrableOn
      ((fi.const_mul (C * ν.real (ball i))).integrableOn) (meas i hi) (localCount i hi)
    rw [setIntegral_const, smul_eq_mul, integral_const_mul] at h
    apply le_of_mul_le_mul_left _ (vol i hi)
    linarith
  refine (sum_le_sum fun i hi => each i (mem_range.mp hi)).trans ?_
  rw [← mul_sum, ← integral_biUnion_finset (range n) (s := ball)
    (fun i hi => meas i (mem_range.mp hi))
    (fun i hi j hj => disj i (mem_range.mp hi) j (mem_range.mp hj))
    (fun _ _ => fi.integrableOn)]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral fi (Eventually.of_forall pos)) hc

/-- Peak of the fine comb times the five-dimensional parameter volume
per hit, with the short time average divided by its width. -/
theorem price {P : ℝ} (hp : 0 < P) :
    (P^63)^12 * (1/P^188)^5 / (1/P^184) = 1 := by
  rw [div_pow, one_pow, div_div_eq_mul_div, div_one, ← pow_mul, ← pow_mul]
  field_simp
  ring

theorem moment {P C total : ℝ} (hp : 0 < P) (hc : 0 ≤ C)
    {n q : ℕ} {v : ℕ → ℕ → ℕ → ℝ} {ball : ℕ → Set U} {d : ℕ → ℝ}
    {m p : U → ℝ}
    (split : total ≤ C + tail q v +
      C * ((P^63)^12 * (1/P^188)^5 / (1/P^184)) * ∑ i ∈ range n, d i)
    (cap : ∀ i < q, ∀ j < q, ∀ k < q,
      v i j k ≤ C * ((1:ℝ)/2)^i * ((1:ℝ)/2)^j * ((1:ℝ)/2)^k)
    (mi : Integrable (fun x => m x ^ 4) ν) (pi : Integrable (fun x => p x ^ 4) ν)
    (joint : Integrable (fun x => (1+m x)^2*(1+p x)^2) ν)
    (hm : ∫ x, m x ^ 4 ∂ν ≤ C) (hp' : ∫ x, p x ^ 4 ∂ν ≤ C)
    (meas : ∀ i < n, MeasurableSet (ball i))
    (disj : ∀ i < n, ∀ j < n, i ≠ j → Disjoint (ball i) (ball j))
    (localCount : ∀ i < n, ∀ x ∈ ball i,
      d i ≤ C * ν.real (ball i) * ((1+m x)^2*(1+p x)^2))
    (vol : ∀ i < n, 0 < ν.real (ball i)) :
    total ≤ C + 8*C + C * (C * (ν.real Set.univ * 8 + 8*C)) := by
  rw [price hp, mul_one] at split
  have h := pack hc joint (fun _ => by positivity) meas disj localCount vol
  exact split.trans (add_le_add (add_le_add le_rfl (tail_le hc cap))
    (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
      (SimilarityGrid.mixed mi pi joint hm hp') hc)) hc))

end ThreeBody.TimeShiftGrid
