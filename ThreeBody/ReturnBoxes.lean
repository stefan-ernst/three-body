module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-56 / R14, R14a. Inequalities for two centered returns, local
analytic products, and a finite forward return certificate. -/
@[expose] public section
noncomputable section
namespace ThreeBody.ReturnBoxes

/-- In an orthonormal eigenbasis of the stretch, `x` is the weight
of the expanding direction. The quarter turn takes this direction
to the other one. Even one-sided inequalities require a nonzero defect. -/
theorem incompatible {x y g ε : ℝ} (trace : x + y = 1) (gap : 0 < g)
    (turn : y ≤ x + ε) (stretch : (1+g)*x ≤ x + ε) :
    g ≤ (2+g)*ε := by
  have t : g*x + g*y = g := by rw [← mul_add, trace, mul_one]
  linarith [mul_le_mul_of_nonneg_left turn gap.le]

/-- Normalize at the maximum trace. A forward visit of trace at
least `c` with transport and discount loss at most `L` gives a floor
at zero. This removes any dependence on coefficient dynamic range. -/
theorem width {c L p g ε w Q a : ℝ} (hL : 0 < L)
    (hp : 0 < p) (hg : 0 < g) (hQ : 0 < Q) (visit : c ≤ L*p)
    (obstruction : g ≤ (2+g)*ε) (discount : (2+g)*a ≤ g/2)
    (flat : Q*p*(ε-a) ≤ w) :
    Q*c*(g/2) ≤ L*(2+g)*w := by
  calc
    _ ≤ Q*(L*p)*(g/2) := by gcongr
    _ ≤ Q*(L*p)*((2+g)*(ε-a)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ = L*(2+g)*(Q*p*(ε-a)) := by ring
    _ ≤ _ := by gcongr

open Complex.HadamardThreeLines in
/-- Interpolate a real bound `exp b` and the crude complex product
bound `exp (C*N)` at relative strip depth at most `1/N`. -/
theorem thin_strip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {z : ℂ} {b C N : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ C)
    (hz : z ∈ verticalClosedStrip 0 1) (depth : N*z.re ≤ 1)
    (hd : DiffContOnCl ℂ f (verticalStrip 0 1))
    (bounded : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1))
    (realEdge : ∀ w : ℂ, w.re = 0 → ‖f w‖ ≤ Real.exp b)
    (farEdge : ∀ w : ℂ, w.re = 1 → ‖f w‖ ≤ Real.exp (C*N)) :
    ‖f z‖ ≤ Real.exp (b+C) := by
  refine (norm_le_interp_of_mem_verticalClosedStrip₀₁' f hz hd bounded
    realEdge farEdge).trans ?_
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
  have h : 0 ≤ z.re := hz.1
  linarith [mul_nonneg hb h, mul_le_mul_of_nonneg_left depth hc]

/-- Rounding two consecutive interior cut targets to visits keeps
the resulting time gap positive and within the child budget. -/
theorem cut {x y s t D T : ℝ} (left : |s-x| ≤ D) (right : |t-y| ≤ D)
    (spacing : 2*D < y-x) (room : y-x+2*D ≤ T) :
    0 < t-s ∧ t-s ≤ T := by
  rw [abs_le] at left right
  constructor <;> linarith

variable {R : Type*} [NormedRing R] [NormOneClass R]

/-- Compare two lists of factors in multiplication order. No
inverse estimates, commutativity or bounds between cuts are needed. -/
theorem product_error {M ε : ℝ} (hM : 0 ≤ M)
    (pairs : List (R × R))
    (bound : ∀ p ∈ pairs, ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ M ∧ ‖p.1 - p.2‖ ≤ ε) :
    ‖(pairs.map Prod.fst).prod‖ ≤ M ^ pairs.length ∧
    ‖(pairs.map Prod.fst).prod - (pairs.map Prod.snd).prod‖ ≤
      pairs.length * ε * M ^ (pairs.length - 1) := by
  induction pairs with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨ha,hb,he⟩ := bound p (by simp)
    obtain ⟨hn,hd⟩ := ih (fun q hq => bound q (by simp [hq]))
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.add_sub_cancel]
    let A := (ps.map Prod.fst).prod
    let B := (ps.map Prod.snd).prod
    constructor
    · rw [pow_succ']
      exact (norm_mul_le ..).trans (mul_le_mul ha hn (norm_nonneg _) hM)
    change ‖p.1 * A - p.2 * B‖ ≤ _
    rw [show p.1 * A - p.2 * B = (p.1 - p.2)*A + p.2*(A-B) by
      rw [sub_mul, mul_sub, sub_add_sub_cancel]]
    refine (norm_add_le ..).trans (add_le_add
      ((norm_mul_le ..).trans (mul_le_mul he hn (norm_nonneg _) ((norm_nonneg _).trans he)))
      ((norm_mul_le ..).trans (mul_le_mul hb hd (norm_nonneg _) hM)) |>.trans ?_)
    cases ps.length with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
      exact le_of_eq (by ring)

/-- One checked node: the second components are the stored children.
The bound on true children is recovered from their certified errors. -/
theorem node {M ε δ : ℝ} (hM : 1 ≤ M) (small : ε ≤ 1)
    (pairs : List (R × R)) (P : R)
    (bound : ∀ p ∈ pairs, ‖p.2‖ ≤ M-1 ∧ ‖p.1 - p.2‖ ≤ ε)
    (check : ‖(pairs.map Prod.snd).prod - P‖ ≤ δ) :
    ‖(pairs.map Prod.fst).prod - P‖ ≤
      δ + pairs.length * ε * M ^ (pairs.length - 1) := by
  have both (p) (h : p ∈ pairs) : ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ M ∧ ‖p.1 - p.2‖ ≤ ε := by
    obtain ⟨b,e⟩ := bound p h
    refine ⟨?_,by linarith,e⟩
    have t := norm_add_le (p.1-p.2) p.2
    rw [sub_add_cancel] at t
    linarith
  rw [add_comm δ]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (product_error (zero_le_one.trans hM) pairs both).2 check)

/-- Only the two outer endpoints can be unboxed. Charge a path
for each unboxed end, not the size of an expanded recursion tree. -/
theorem boundary {k K j b : ℕ} (count : k ≤ K) (outside : 1 ≤ b) :
    k + K*j*b ≤ 1 + K*(j+1)*b := by
  have h := Nat.mul_le_mul_left K outside
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
  omega

open Set in
/-- With propagator bound `M`, variation of constants bounds any
first exit, including both launch error and the feedback forcing. -/
theorem no_exit {E : Type*} [NormedAddCommGroup E] {e : ℝ → E} {M δ T F r : ℝ}
    (ce : ContinuousOn e (Icc 0 T)) (hM : 0 ≤ M) (hF : 0 ≤ F)
    (duhamel : ∀ t ∈ Icc 0 T, (∀ u ∈ Ico 0 t, ‖e u‖ < r) →
      ‖e t‖ ≤ M*δ + t*M*F)
    (test : M*(δ+T*F) < r) : ∀ t ∈ Icc 0 T, ‖e t‖ < r := by
  intro t ht
  by_contra! bad
  let S := {s ∈ Icc 0 T | r ≤ ‖e s‖}
  have compact : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le continuousOn_const ce.norm) (fun _ hu => hu.1)
  obtain ⟨s,hs,first⟩ := compact.exists_isLeast ⟨t,ht,bad⟩
  have h := duhamel s hs.1 (fun u hu => by
    by_contra! big
    exact hu.2.not_ge (first ⟨⟨hu.1,hu.2.le.trans hs.1.2⟩,big⟩))
  linarith [hs.2, mul_le_mul_of_nonneg_right hs.1.2 (mul_nonneg hM hF)]

end ThreeBody.ReturnBoxes
