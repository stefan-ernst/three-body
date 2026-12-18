module

public import ThreeBody.ChartMass
import ThreeBody.TorusBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-68. A single real polynomial on a possibly disconnected union.
There is no compatibility assumption on overlapping chart polynomials.
Only the total mass of weights at distant nodes needs to be small. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Chart
open MvPolynomial Finset
variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
/-- Degree and log-height of a weighted sum. No cardinality factor
is needed in addition to the *sum* of the weight coefficient norms. -/
theorem combine {α : Type} [Fintype α] (w p : α → MvPolynomial ι ℝ)
    {W D A : ℕ} (dw : ∀ i, (w i).totalDegree ≤ W)
    (mw : ∑ i, mass (w i) ≤ (2:ℝ)^W)
    (dp : ∀ i, (p i).totalDegree ≤ D) (mp : ∀ i, mass (p i) ≤ (2:ℝ)^A) :
    (∑ i, w i * p i).totalDegree ≤ W + D ∧
      mass (∑ i, w i * p i) ≤ (2:ℝ)^(W+A) := by
  refine ⟨totalDegree_finsetSum_le (fun i _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (dw i) (dp i))), ?_⟩
  apply (mass_sum _ _).trans
  rw [pow_add]
  calc
    _ ≤ ∑ i, mass (w i) * (2:ℝ)^A := sum_le_sum fun i _ =>
      (mass_mul _ _).trans (mul_le_mul_of_nonneg_left (mp i) (mass_nonneg _))
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right mw (by positivity)

/-- Pick a chart near a node, or zero if none exists. A node close
to a requested argument always has a chart; every eligible choice
works. The graph need not have a measurable nearest-point map. -/
theorem assign {G S : Set (ι → ℝ)} {r ε : ℝ} (hr : 0 < r)
    {F : (ι → ℝ) → ℝ} {D A : ℕ}
    (cover : ∀ x ∈ S, ∃ z ∈ G, ‖x-z‖ ≤ r/4)
    (charts : ∀ z ∈ G, ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ D ∧
      mass p ≤ (2:ℝ)^A ∧ ∀ x ∈ S, ‖x-z‖ ≤ r → |eval x p - F x| ≤ ε)
    (v : ι → ℝ) :
    ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ D ∧ mass p ≤ (2:ℝ)^A ∧
      ∀ x ∈ S, ‖x-v‖ < r/4 → |eval x p - F x| ≤ ε := by
  by_cases h : ∃ z ∈ G, ‖v-z‖ ≤ r/2
  · obtain ⟨z,hz,hv⟩ := h
    obtain ⟨p,dp,mp,hp⟩ := charts z hz
    refine ⟨p,dp,mp,fun x hx hnear => hp x hx ?_⟩
    linarith [norm_sub_le_norm_sub_add_norm_sub x v z]
  · refine ⟨0,by simp,by simp,?_⟩
    intro x hx hnear
    obtain ⟨z,hz,hxz⟩ := cover x hx
    exact (h ⟨z,hz,by linarith [norm_sub_rev v x,
      norm_sub_le_norm_sub_add_norm_sub v x z]⟩).elim

/-- The far error is charged at the global coefficient bound, even
though the selected polynomial is evaluated outside its own chart. -/
theorem glue {G S : Set (ι → ℝ)} {r : ℝ} (hr : 0 < r)
    {F : (ι → ℝ) → ℝ} {W D A p : ℕ}
    (cube : ∀ x ∈ S, ‖x‖ ≤ 1) (bd : ∀ x ∈ S, |F x| ≤ (2:ℝ)^A)
    (cover : ∀ x ∈ S, ∃ z ∈ G, ‖x-z‖ ≤ r/4)
    (charts : ∀ z ∈ G, ∃ q : MvPolynomial ι ℝ, q.totalDegree ≤ D ∧
      mass q ≤ (2:ℝ)^A ∧ ∀ x ∈ S, ‖x-z‖ ≤ r → |eval x q - F x| ≤ 1/2^(p+1))
    {α : Type} [Fintype α] (node : α → ι → ℝ) (w : α → MvPolynomial ι ℝ)
    (dw : ∀ i, (w i).totalDegree ≤ W) (mw : ∑ i, mass (w i) ≤ (2:ℝ)^W)
    (hw : ∀ x : ι → ℝ, ‖x‖ ≤ 1 → (∀ i, 0 ≤ eval x (w i)) ∧
      (∑ i, eval x (w i)) = 1 ∧
      (∑ i, if r/4 ≤ ‖x - node i‖ then eval x (w i) else 0) ≤ 1/(2:ℝ)^(A+p+2)) :
    ∃ q : MvPolynomial ι ℝ, q.totalDegree ≤ W+D ∧ mass q ≤ (2:ℝ)^(W+A) ∧
      ∀ x ∈ S, |eval x q - F x| ≤ 1/2^p := by
  choose q dq mq hq using fun i => assign hr cover charts (node i)
  have h := combine w q dw mw dq mq
  refine ⟨_,h.1,h.2,?_⟩
  intro x hx
  obtain ⟨nn,one,tail⟩ := hw x (cube x hx)
  have near (i : α) (hi : ‖x-node i‖ < r/4) :
      ‖eval x (q i) - F x‖ ≤ 1/2^(p+1) := by
    rw [Real.norm_eq_abs]
    exact hq i x hx hi
  have far (i : α) : ‖eval x (q i) - F x‖ ≤ 2^A + 2^A := by
    exact (norm_sub_le _ _).trans
      (add_le_add ((eval_le_mass _ (cube x hx)).trans (mq i)) (bd x hx))
  have bound := TorusBlocks.glue (fun i => eval x (w i)) (fun i => eval x (q i)) (F x)
    (fun i => ‖x - node i‖ < r/4) nn one (by positivity) (by positivity) near far
    (tail := 1/(2:ℝ)^(A+p+2)) (by simpa only [← not_lt, ite_not] using tail)
  simp only [map_sum, map_mul, ← Real.norm_eq_abs]
  refine bound.trans_eq ?_
  rw [pow_add, pow_add, pow_add]
  field_simp
  ring

end ThreeBody.Chart
