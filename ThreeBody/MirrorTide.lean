module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-226. Two reflected Newtonian tides cannot cancel.
The acceleration derivative uses 3uuᵀ - I on an edge. -/
@[expose] public section
namespace ThreeBody.MirrorTide

variable {n : ℕ}

def tide (u : Fin n → ℝ) (i j : Fin n) : ℝ :=
  3 * u i * u j - if i = j then 1 else 0

private theorem pairing (u v : Fin n → ℝ) (hu : ∑ i, u i ^ 2 = 1)
    (hv : ∑ i, v i ^ 2 = 1) :
    ∑ i, ∑ j, tide u i j * tide v i j =
      9 * (∑ i, u i * v i)^2 - 6 + (n : ℝ) := by
  have row (i : Fin n) :
      ∑ j, tide u i j * tide v i j =
      9 * (u i * v i) * (∑ j, u j * v j) + (1 - 3 * u i ^ 2 - 3 * v i ^ 2) := by
    rw [Finset.mul_sum]
    have diag (w : ℝ) : w = ∑ j : Fin n, if i = j then w else 0 := by simp
    rw [diag (1 - 3 * u i ^ 2 - 3 * v i ^ 2)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j
    · subst j; simp [tide]; ring
    · simp [tide, h]; ring
  simp_rw [row]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hu, hv]
  simp
  ring

/-- Squared Frobenius bound. Dimension one has tide `2` directly. -/
theorem pair (hn : 2 ≤ n) (u v : Fin n → ℝ) (hu : ∑ i, u i ^ 2 = 1)
    (hv : ∑ i, v i ^ 2 = 1) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (n : ℝ)/4 * (a+b)^2 ≤ ∑ i, ∑ j, (a*tide u i j + b*tide v i j)^2 := by
  have expand (x y : ℝ) : (a*x+b*y)^2 = a^2*(x*x)+b^2*(y*y)+2*a*b*(x*y) := by ring
  simp_rw [expand, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [pairing u u hu hu, pairing v v hv hv, pairing u v hu hv,
    ← show ∑ i, u i ^ 2 = ∑ i, u i * u i by simp [sq],
    ← show ∑ i, v i ^ 2 = ∑ i, v i * v i by simp [sq], hu, hv]
  have dim : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith only [sq_nonneg (a-b), mul_nonneg (sub_nonneg.mpr dim) (sq_nonneg (a+b)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (∑ i, u i * v i))]

/-- The two discarded terms are the weaker incident tide at each
date. Only the heavy-heavy edge pays for them. -/
theorem massBudget (h heavy weak strong total : ℝ)
    (middle : heavy / 2 ≤ h + h)
    (triangle : weak ≤ 8 * heavy)
    (light : strong / 2 ≤ h + 2 * weak)
    (sum : total ≤ 2 * (heavy + weak + strong)) : total ≤ 332 * h := by
  linarith

/-- The same lower estimate permits unequal positive time speeds. -/
theorem speeds (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a*x+b*y)^2 ≤ (a+b)*(a*x^2+b*y^2) := by
  nlinarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y))]

open Set

/-- Compare increments in physical time to increments of a clock,
including a possible zero rate. -/
theorem increment (f τ : ℝ → ℝ) {a b C : ℝ} (hab : a ≤ b)
    (rate : ∀ t ∈ Icc a b, ∃ u w, HasDerivAt f u t ∧ HasDerivAt τ w t ∧ u ≤ C*w) :
    f b - f a ≤ C * (τ b - τ a) := by
  let g t := f t - C * τ t
  have d (t) (ht : t ∈ Icc a b) : ∃ z, HasDerivAt g z t ∧ z ≤ 0 := by
    obtain ⟨u,w,hu,hw,h⟩ := rate t ht
    exact ⟨_,hu.fun_sub (hw.const_mul C), sub_nonpos.mpr h⟩
  have anti := antitoneOn_of_deriv_nonpos (convex_Icc a b) (f := g)
    (fun t ht => (d t ht).choose_spec.1.continuousAt.continuousWithinAt)
    (fun t ht => (d t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun t ht => by
      obtain ⟨z,hz,le⟩ := d t (interior_subset ht)
      rwa [hz.deriv])
  have h := anti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  unfold g at h
  linarith

/-- At a maximum gap the escape speed is at most `2 V ε`.
Its variation on the whole interval costs only another `V ε/2`. -/
theorem escape (f τ : ℝ → ℝ) {a b V ε : ℝ} (hab : a ≤ b)
    (hv : 0 ≤ V) (clock : τ b - τ a ≤ ε)
    (rate : ∀ t ∈ Icc a b, ∃ u w, HasDerivAt f u t ∧ HasDerivAt τ w t ∧
      0 ≤ w ∧ |u| ≤ V/2*w)
    (anchor : ∃ s ∈ Icc a b, f s ≤ 2*V*ε) :
    ∀ t ∈ Icc a b, f t ≤ 5/2*V*ε := by
  have mono : MonotoneOn τ (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun t ht => (rate t ht).choose_spec.choose_spec.2.1.continuousAt.continuousWithinAt)
    (fun t ht => (rate t (interior_subset ht)).choose_spec.choose_spec.2.1.differentiableAt.differentiableWithinAt)
    (fun t ht => by
      obtain ⟨u,w,_,hw,h,_⟩ := rate t (interior_subset ht)
      rwa [hw.deriv])
  have cost {s t} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
      V/2 * (τ t - τ s) ≤ V/2 * ε :=
    mul_le_mul_of_nonneg_left ((sub_le_sub
      (mono ht (right_mem_Icc.mpr hab) ht.2) (mono (left_mem_Icc.mpr hab) hs hs.1)).trans
        clock) (by positivity)
  obtain ⟨s,hs,h⟩ := anchor
  intro t ht
  rcases le_total s t with st | ts
  · have d := increment f τ (C := V/2) st (fun x hx => by
      obtain ⟨u,w,hu,hw,_,le⟩ := rate x (Icc_subset_Icc hs.1 ht.2 hx)
      exact ⟨_,_,hu,hw,(le_abs_self u).trans le⟩)
    linarith [cost hs ht]
  · have d := increment (fun x => -f x) τ (C := V/2) ts (fun x hx => by
      obtain ⟨u,w,hu,hw,_,le⟩ := rate x (Icc_subset_Icc ht.1 hs.2 hx)
      exact ⟨_,_,hu.neg,hw,(neg_le_abs u).trans le⟩)
    linarith [cost ht hs]

/-- A projection along a nearly constant velocity crosses each
signed dyadic band at most once and spends at most `2 R/V` there. -/
theorem band (x : ℝ → ℝ) {a b V R : ℝ} (hab : a ≤ b)
    (rate : ∀ t ∈ Icc a b, ∃ u, HasDerivAt x u t ∧ |u-V| ≤ V/2)
    (width : x b - x a ≤ R) : V * (b-a) ≤ 2*R := by
  have d := increment (fun t => -x t) id (C := -(V/2)) hab (fun t ht => by
    obtain ⟨u,hu,le⟩ := rate t ht
    exact ⟨_,_,hu.neg,hasDerivAt_id t,by linarith [(abs_le.mp le).1]⟩)
  simp only [id] at d
  linarith

end ThreeBody.MirrorTide
