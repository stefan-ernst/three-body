module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-56. Weighted errors for an all-index solve. The same-cell part
costs at most 1/4; *all* earlier cells together cost at most 1/4.
The independent verification uses a prefix residual, not an assumption
that a polynomial fixed point is the true solution. -/
@[expose] public section
noncomputable section
namespace ThreeBody.TurnIndex
open Finset

variable {C A E : ℝ}

theorem earlier (hc : 0 ≤ C) (ha : 4*C+1 ≤ A) (b : ℕ) :
    C * ∑ i ∈ range b, A^i ≤ A^b / 4 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ, mul_add, pow_succ]
    have h : 0 ≤ A := by linarith
    linarith [mul_le_mul_of_nonneg_left ha (pow_nonneg h b)]

/-- `e` can be a block RMS error or a block maximum error. -/
theorem budget (hc : 0 ≤ C) (ha : 4*C+1 ≤ A) (he : 0 ≤ E)
    (b : ℕ) (e : ℕ → ℝ) (bound : ∀ i < b, e i ≤ A^i*E) :
    C * ∑ i ∈ range b, e i + A^b*E/4 ≤ A^b*E/2 := by
  have hs : ∑ i ∈ range b, e i ≤ (∑ i ∈ range b, A^i)*E := by
    rw [sum_mul]
    exact sum_le_sum fun i hi => bound i (mem_range.mp hi)
  linarith [mul_le_mul_of_nonneg_left hs hc,
    mul_le_mul_of_nonneg_right (earlier hc ha b) he]

theorem rounds {ε : ℝ} (e : ℕ → ℝ)
    (step : ∀ k, e (k+1) ≤ e k/2 + ε) (hε : 0 ≤ ε) (k : ℕ) :
    e k ≤ e 0 / 2^k + 2*ε := by
  induction k with
  | zero => simp; linarith
  | succ k ih =>
    rw [pow_succ, div_mul_eq_div_div]
    linarith [step k]

/-- A validated neighborhood of radius `r` at each candidate suffices.
`w` need not be strictly increasing within a cell. The residual is
computed with the candidate only, including error in the launch. -/
theorem verify {X : Type*} [NormedAddCommGroup X] (x p : ℕ → X)
    (F : ℕ → X → X) (w L : ℕ → ℝ) (r : ℝ) (N : ℕ)
    (exactSum : ∀ n ≤ N, x n = x 0 + ∑ i ∈ range n, F i (x i))
    (res : ∀ n ≤ N, ‖x 0 + ∑ i ∈ range n, F i (p i) - p n‖ ≤ E/2)
    (lip : ∀ i < N, ∀ z, ‖z - p i‖ ≤ r →
      ‖F i z - F i (p i)‖ ≤ L i * ‖z - p i‖)
    (hl : ∀ i < N, 0 ≤ L i)
    (charge : ∀ n ≤ N, ∑ i ∈ range n, L i * w i ≤ w n / 2)
    (small : ∀ n ≤ N, w n * E ≤ r)
    (hw : ∀ n ≤ N, 1 ≤ w n) (he : 0 ≤ E) :
    ∀ n ≤ N, ‖x n - p n‖ ≤ w n * E := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have bound : ‖∑ i ∈ range n, (F i (x i) - F i (p i))‖ ≤ w n / 2 * E := by
      refine (norm_sum_le _ _).trans (le_trans ?_
        (mul_le_mul_of_nonneg_right (charge n hn) he))
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      have hin := mem_range.mp hi
      have hiN := lt_of_lt_of_le hin hn
      have h := ih i hin hiN.le
      rw [mul_assoc]
      exact (lip i hiN _ (h.trans (small i hiN.le))).trans
        (mul_le_mul_of_nonneg_left h (hl i hiN))
    rw [sum_sub_distrib] at bound
    rw [exactSum n hn, ← sub_add_sub_cancel _ (x 0 + ∑ i ∈ range n, F i (p i))]
    refine (norm_add_le _ _).trans ?_
    rw [add_sub_add_left_eq_sub]
    linarith [res n hn, mul_le_mul_of_nonneg_right (hw n hn) he]

/-- In one component of the centered momentum gauge, `s` is the
potentially unbounded inner relative momentum. The two outer momenta
involve it only through `r*s`, with `r` the inner gap. -/
theorem gauge (r a b s c d g : ℝ)
    (bal : (r+a+b)*g = a*(s+d) - b*(c-s)) :
    (r+a+b)*(g-s) = a*d - b*c - r*s ∧
    (r+a+b)*(g-(s+d)) = -b*(c+d) - r*(s+d) ∧
    (r+a+b)*(g+(c-s)) = a*(c+d) + r*(c-s) := by
  constructor
  · linarith
  constructor <;> linarith

/-- Slow escape. `a,b` are the two exterior lengths divided by the
outer radius; `z` is its reciprocal and `u` the directional projection
of the pair vector. Factor before estimating, so a small projection
does not leave an additive Taylor error in the symmetric case. -/
theorem torque {a b α β r u z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (mass : α + β = 1)
    (minus : a^2 = 1 - 2*α*z*u + α^2*z^2*r^2)
    (plus : b^2 = 1 + 2*β*z*u + β^2*z^2*r^2) :
    1/a^3 - 1/b^3 =
      z * (2*u + (β-α)*z*r^2) * ((a^2+a*b+b^2)/((a+b)*(a*b)^3)) := by
  have diff : b^2 - a^2 = z * (2*u + (β-α)*z*r^2) := by
    rw [plus, minus, show β = 1 - α by linarith]
    ring
  rw [← diff]
  field_simp
  ring

end ThreeBody.TurnIndex
