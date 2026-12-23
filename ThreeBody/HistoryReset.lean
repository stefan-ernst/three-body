module

public import ThreeBody.HistoryMetric
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-226. Independent error forms on unknown dyadic pieces.
The witness partition is not an argument to the bounded search. -/
@[expose] public section
namespace ThreeBody.HistoryReset

/-- One call at a heap address, then both children only on rejection.
The second output counts tests including failed ancestors. -/
def scan (test : ℕ → Bool) : ℕ → ℕ → Bool × ℕ
  | 0, i => (test i, 1)
  | b+1, i =>
    if test i then (true, 1) else
      let l := scan test b (2*i)
      let r := scan test b (2*i+1)
      (l.1 && r.1, 1+l.2+r.2)

/-- All leaves of one possible pruning pass. No condition at its
internal nodes, nor on any subinterval of a passing leaf. -/
inductive Cover (test : ℕ → Bool) : ℕ → ℕ → ℕ → Prop
  | here {b i} : test i = true → Cover test b i 1
  | pair {b i m n} : Cover test b (2*i) m → Cover test b (2*i+1) n →
      Cover test (b+1) i (m+n)

theorem discover {test : ℕ → Bool} {b i n : ℕ} (good : Cover test b i n) :
    (scan test b i).1 = true ∧ (scan test b i).2 + 1 ≤ 2*n := by
  induction good with
  | @here b i h => cases b <;> simp [scan, h]
  | @pair b i m n _ _ left right =>
    by_cases h : test i = true
    · simp only [scan, ite_eq_left h, true_and]
      omega
    · simp only [scan, ite_eq_right h, left.1, right.1, Bool.and_self, true_and]
      omega

theorem accepted {test : ℕ → Bool} {b i : ℕ} (hit : (scan test b i).1 = true) :
    ∃ n, Cover test b i n ∧ (scan test b i).2 + 1 = 2*n := by
  induction b generalizing i with
  | zero => exact ⟨1, .here hit, rfl⟩
  | succ b ih =>
    by_cases h : test i = true
    · exact ⟨1, .here h, by simp [scan, h]⟩
    simp only [scan, ite_eq_right h, Bool.and_eq_true] at hit
    obtain ⟨m, l, c⟩ := ih hit.1
    obtain ⟨n, r, d⟩ := ih hit.2
    exact ⟨m+n, .pair l r, by simp only [scan, ite_eq_right h]; omega⟩

/-- Bound the cost of discarding the matrix at each boundary.
`x` is squared error and `D` is the energy increment per piece.
The last piece may end at the first exit. -/
theorem restart (x upper lower : ℕ → ℝ) (n : ℕ) {G D : ℝ}
    (hg : 1 ≤ G) (hd : 0 ≤ D) (pos : ∀ i ≤ n, 0 ≤ x i)
    (start : ∀ i < n, upper i ≤ G * x i)
    (finish : ∀ i < n, x (i+1) ≤ G * lower i)
    (inc : ∀ i < n, lower i ≤ upper i + D) :
    x n + D ≤ (2*G^2)^n * (x 0 + D) := by
  have g : 0 ≤ G := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i h => pos i (by omega)) (fun i h => start i (by omega))
      (fun i h => finish i (by omega)) (fun i h => inc i (by omega))
    have step := (finish n (by omega)).trans (mul_le_mul_of_nonneg_left
      ((inc n (by omega)).trans (add_le_add_left (start n (by omega)) D)) g)
    rw [pow_succ', mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left prev (by positivity))
    have reserve : 0 ≤ 2*G^2-G-1 := by nlinarith
    nlinarith only [step, mul_nonneg reserve hd, mul_nonneg (sq_nonneg G) (pos n (by omega))]

/-- A whole complex disk can use one gap scale. Charge the
fractional displacement of each factor, including multiplicity. -/
theorem factors {ι : Type*} (s : Finset ι) (u v : ι → ℂ) (δ : ι → ℝ)
    (pos : ∀ i ∈ s, 0 ≤ δ i)
    (small : ∑ i ∈ s, δ i ≤ 1/2)
    (near : ∀ i ∈ s, ‖u i - v i‖ ≤ δ i * ‖v i‖) :
    ‖∏ i ∈ s, u i - ∏ i ∈ s, v i‖ ≤
      2 * (∑ i ∈ s, δ i) * ‖∏ i ∈ s, v i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at small
    have nonneg := pos i (Finset.mem_insert_self ..)
    have sub : ∀ j ∈ s, 0 ≤ δ j := fun j hj => pos j (Finset.mem_insert_of_mem hj)
    have prev := ih sub (by linarith) (fun j hj => near j (Finset.mem_insert_of_mem hj))
    have bound : ‖∏ j ∈ s, u j‖ ≤ 2 * ‖∏ j ∈ s, v j‖ := by
      have h := norm_sub_norm_le (∏ j ∈ s, u j) (∏ j ∈ s, v j)
      nlinarith only [h, prev, mul_le_mul_of_nonneg_right
        (show 2 * ∑ j ∈ s, δ j ≤ 1 by linarith) (norm_nonneg (∏ j ∈ s, v j))]
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi,
      show u i * (∏ j ∈ s, u j) - v i * (∏ j ∈ s, v j) =
        (u i-v i) * (∏ j ∈ s, u j) + v i * ((∏ j ∈ s, u j) - ∏ j ∈ s, v j) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, norm_mul]
    apply (add_le_add (mul_le_mul (near i (Finset.mem_insert_self ..)) bound
      (norm_nonneg _) (mul_nonneg nonneg (norm_nonneg _)))
      (mul_le_mul_of_nonneg_left prev (norm_nonneg _))).trans
    exact le_of_eq (by ring)

/-- Squared norms in the fast growing group and its complement.
The group split can be local. No hypothesis about the sign of
the difference after the initial time is needed. -/
theorem growth (X Y : ℝ → ℝ) (a : ℝ)
    (init : X 0 - Y 0 = 1) (last : 0 ≤ Y 1)
    (cont : ContinuousOn (fun t => X t - Y t) (Set.Icc 0 1))
    (rate : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ d,
      HasDerivAt (fun u => X u - Y u) d t ∧ 2*a*(X t-Y t) ≤ d) :
    Real.exp (2*a) ≤ X 1 := by
  let f (t : ℝ) := (X t - Y t) * Real.exp (-2*a*t)
  have inc (t : ℝ) (ht : t ∈ interior (Set.Icc (0 : ℝ) 1)) :
      ∃ d, HasDerivAt f d t ∧ 0 ≤ d := by
    rw [interior_Icc] at ht
    obtain ⟨d, hd, low⟩ := rate t ht
    have h := hd.mul ((hasDerivAt_id' t).const_mul (-2*a)).exp
    refine ⟨_, h, ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right low (Real.exp_pos (-2*a*t)).le]
  have mono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) (f := f)
    (cont.mul (by fun_prop))
    (fun t ht => (inc t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun t ht => (inc t ht).choose_spec.1.deriv.symm ▸ (inc t ht).choose_spec.2)
  have h := mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  rw [show f 0 = 1 by simp [f, init], show f 1 = (X 1 - Y 1) / Real.exp (2*a) by
    simp [f, neg_mul, Real.exp_neg, div_eq_mul_inv]] at h
  exact ((one_le_div (Real.exp_pos _)).mp h).trans (sub_le_self _ last)

end ThreeBody.HistoryReset
