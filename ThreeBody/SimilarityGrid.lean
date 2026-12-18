module

public import ThreeBody.RotationGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-130. A fourth moment for approximate lattice coincidences from
the first moment, two-vector incidence bounds and a successive-minima
cover. The geometric derivation of the hypotheses is in R22a. -/
@[expose] public section
noncomputable section
namespace ThreeBody.SimilarityGrid
open MeasureTheory Finset

/-- In the unit cylinder there are only `O(b)` possible second
sources, though the angular probability can lose a factor `b`. -/
theorem transverse {b K C : ℝ} (hb : 1 ≤ b) (hk : 0 < K) :
    C*b * (C*b^2/K^3) + C*b^3 * (C*b/K^3) ≤ 2*C^2*b^4/K^3 := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ C^2*b^3 by positivity)]

/-- After charging the fourth power of the count, the remaining
dyadic mass is summable in both minima. -/
theorem pair {a b C K z : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 ≤ C) (hk : 0 < K) (p : z ≤ C*a^6*b^4/K^12) :
    z * (C*K^3/(a*b^2))^4 ≤ C^5 * (1/a * (1/b)) := by
  have hb := ha.trans_le hab
  refine (mul_le_mul_of_nonneg_right p (by positivity : 0 ≤ (C*K^3/(a*b^2))^4)).trans ?_
  field_simp
  gcongr

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- `M` counts nonzero matches. A count larger than `CK` must be
covered by one of the two-minimum events; they need not be disjoint. -/
theorem fourth {M : X → ℝ} {C K : ℝ} {n : ℕ} {E : ℕ × ℕ → Set X}
    (hc : 0 < C) (hk : 0 < K) (nn : ∀ x, 0 ≤ M x)
    (mi : Integrable M μ) (fi : Integrable (fun x => M x ^ 4) μ)
    (first : ∫ x, M x ∂μ ≤ C/K^3)
    (events : ∀ i < n, ∀ j < n, MeasurableSet (E (i,j)) ∧
      μ.real (E (i,j)) ≤ C*((2:ℝ)^i)^6*(2^j)^4/K^12 ∧ (j < i → E (i,j) = ∅))
    (large : ∀ x, C*K < M x → ∃ i < n, ∃ j < n, x ∈ E (i,j) ∧
      M x ≤ C*K^3/(2^i*(2^j)^2)) :
    ∫ x, M x ^ 4 ∂μ ≤ C^4 + 4*C^5 := by
  let S := range n ×ˢ range n
  let cap (p : ℕ × ℕ) := (C*K^3/(2^p.1*(2^p.2)^2))^4
  let cost (p : ℕ × ℕ) := (E p).indicator (fun _ => cap p)
  have ids (p : ℕ × ℕ) (hp : p ∈ S) : p.1 < n ∧ p.2 < n := by
    simpa [S] using hp
  have ci (p) (hp : p ∈ S) : Integrable (cost p) μ :=
    (integrable_const _).indicator (events _ (ids p hp).1 _ (ids p hp).2).1
  have cn (p) (x) : 0 ≤ cost p x :=
    Set.indicator_nonneg (fun _ _ => by unfold cap; positivity) _
  have bound (x) : M x ^ 4 ≤ (C*K)^3*M x + ∑ p ∈ S, cost p x := by
    have hx := nn x
    rcases le_or_gt (M x) (C*K) with h|h
    · rw [pow_succ (M x) 3]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hx h 3) hx) (sum_nonneg fun p _ => cn p x)
    obtain ⟨i,hi,j,hj,he,hm⟩ := large x h
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have hmem : (i,j) ∈ S := by simp [S,hi,hj]
    refine le_trans ?_ (single_le_sum (f := fun p => cost p x) (fun p _ => cn p x) hmem)
    unfold cost
    rw [Set.indicator_of_mem he]
    exact pow_le_pow_left₀ hx hm 4
  have all := integral_mono fi
    ((mi.const_mul ((C*K)^3)).add (integrable_finsetSum S ci)) bound
  simp only [Pi.add_apply] at all
  rw [integral_add (mi.const_mul _) (integrable_finsetSum S ci), integral_const_mul,
    integral_finsetSum S ci] at all
  have low : (C*K)^3 * (∫ x, M x ∂μ) ≤ C^4 := by
    refine (mul_le_mul_of_nonneg_left first (by positivity : 0 ≤ (C*K)^3)).trans_eq ?_
    field_simp
  refine all.trans (add_le_add low ?_)
  have hsum : ∑ p ∈ S, ∫ x, cost p x ∂μ ≤
      ∑ p ∈ S, C^5 * (((1:ℝ)/2)^p.1 * ((1:ℝ)/2)^p.2) := by
    apply sum_le_sum
    rintro ⟨i,j⟩ hp
    obtain ⟨meas, prob, off⟩ := events i (ids _ hp).1 j (ids _ hp).2
    unfold cost
    rw [integral_indicator_const _ meas, smul_eq_mul]
    by_cases hij : j < i
    · rw [off hij, measureReal_empty, zero_mul]; positivity
    simp only [div_pow, one_pow]
    exact pair (by positivity) (pow_le_pow_right₀ (by norm_num) (le_of_not_gt hij)) hc.le hk prob
  refine hsum.trans ?_
  rw [← mul_sum, sum_product]
  simp only [← mul_sum, ← sum_mul]
  have t := RotationGrid.thin n
  rw [mul_comm 4, show (4:ℝ) = 2*2 by norm_num]
  gcongr

/-- The two column groups use different functions of the same scale.
No independence of the two counts is required. -/
theorem split (m n : ℝ) :
    (1+m)^2 * (1+n)^2 ≤ 8 + 4*(m^4+n^4) := by
  have aux (x : ℝ) : (1+x)^4 ≤ 8*(1+x^4) := by
    have h : (1+x)^2 ≤ 2*(1+x^2) := by nlinarith [sq_nonneg (1-x)]
    nlinarith [sq_nonneg (1-x^2), pow_le_pow_left₀ (sq_nonneg _) h 2]
  linarith [aux m, aux n, sq_nonneg ((1+m)^2 - (1+n)^2)]

theorem mixed {M P : X → ℝ} {D : ℝ}
    (mi : Integrable (fun x => M x ^ 4) μ) (pi : Integrable (fun x => P x ^ 4) μ)
    (joint : Integrable (fun x => (1+M x)^2 * (1+P x)^2) μ)
    (hm : ∫ x, M x ^ 4 ∂μ ≤ D) (hp : ∫ x, P x ^ 4 ∂μ ≤ D) :
    ∫ x, (1+M x)^2 * (1+P x)^2 ∂μ ≤ μ.real Set.univ * 8 + 8*D := by
  have si : Integrable (fun x => M x ^ 4 + P x ^ 4) μ := mi.add pi
  have h := integral_mono joint
    ((integrable_const (8:ℝ)).add (si.const_mul 4)) (fun x => split (M x) (P x))
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) (si.const_mul 4), integral_const,
      smul_eq_mul, integral_const_mul, integral_add mi pi] at h
  linarith

end ThreeBody.SimilarityGrid
