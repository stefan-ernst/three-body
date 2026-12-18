module

public import ThreeBody.CellLie
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A finite set on which each pure power of order k equals a
polynomial of degree < k has at most k^n points. Only evaluation
on those points is needed, not an ideal membership algorithm. -/
@[expose] public noncomputable section
namespace ThreeBody.SignCount
open MvPolynomial

variable {ι α : Type} [Fintype ι] [Fintype α]
  (x : α → ι → ℝ)

def values (p : MvPolynomial ι ℝ) : α → ℝ := fun a => eval (x a) p

def box (k : ℕ) (e : ι → Fin k) : α → ℝ :=
  values x (monomial (Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)) 1)

omit [Fintype α] in
theorem reduce {k : ℕ} (power : ∀ i, ∃ p : MvPolynomial ι ℝ,
    p.totalDegree < k ∧ ∀ a, x a i ^ k = eval (x a) p)
    (p : MvPolynomial ι ℝ) : values x p ∈ Submodule.span ℝ (Set.range (box x k)) := by
  classical
  induction hp : p.totalDegree using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    have sum : values x p = ∑ d ∈ p.support, values x (monomial d (p.coeff d)) := by
      funext a
      rw [Finset.sum_apply]
      simp only [values,← map_sum,← p.as_sum]
    rw [sum]
    apply Submodule.sum_mem
    intro d hd
    by_cases low : ∀ i, d i < k
    · let e : ι → Fin k := fun i => ⟨d i,low i⟩
      have eq : values x (monomial d (p.coeff d)) = p.coeff d • box x k e := by
        have same : Finsupp.equivFunOnFinite.symm (fun i => (e i : ℕ)) = d := by ext; rfl
        funext a
        simp [values,box,same,eval_monomial]
      rw [eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self e))
    push Not at low
    obtain ⟨i,hi⟩ := low
    obtain ⟨q,hq,eq⟩ := power i
    let r := d - Finsupp.single i k
    have split : d = r + Finsupp.single i k :=
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)).symm
    have deg := le_totalDegree hd
    rw [split,Finsupp.sum_add_index' (by simp) (by simp),Finsupp.sum_single_index (by simp)] at deg
    let t := monomial r (p.coeff d)
    have smaller : (t*q).totalDegree < n := by
      apply (totalDegree_mul ..).trans_lt
      apply (Nat.add_le_add_right (totalDegree_monomial_le ..) _).trans_lt
      exact (Nat.add_lt_add_left hq _).trans_le (deg.trans_eq hp)
    have same : values x (monomial d (p.coeff d)) = values x (t*q) := by
      funext a
      conv_lhs => arg 2; arg 1; rw [split]
      simp only [values,monomial_add_single,map_mul,map_pow,eval_X,eq,t]
    rw [same]
    exact ih _ smaller _ rfl

theorem power_bound {k : ℕ} (inj : Function.Injective x)
    (power : ∀ i, ∃ p : MvPolynomial ι ℝ,
      p.totalDegree < k ∧ ∀ a, x a i ^ k = eval (x a) p) :
    Fintype.card α ≤ k ^ Fintype.card ι := by
  classical
  have span : Submodule.span ℝ (Set.range (box x k)) = ⊤ := by
    refine eq_top_iff.mpr fun y _ => ?_
    rw [← Finset.univ_sum_single y]
    apply Submodule.sum_mem
    intro a _
    have sep (b : α) : ∃ p : MvPolynomial ι ℝ,
        eval (x a) p = 1 ∧ (b ≠ a → eval (x b) p = 0) := by
      by_cases e : b = a
      · exact ⟨1,map_one _,fun h => (h e).elim⟩
      obtain ⟨i,ne⟩ := Function.ne_iff.mp (inj.ne (Ne.symm e))
      refine ⟨(X i - C (x b i)) * C (x a i - x b i)⁻¹,?_,?_⟩
      · simp [sub_ne_zero.mpr ne]
      · simp
    choose p hp zero using sep
    have eq : Pi.single a (y a) = values x (C (y a) * ∏ b, p b) := by
      funext b
      rw [Pi.single_apply,values,map_mul,eval_C,map_prod]
      by_cases e : b = a
      · simp [e,hp]
      · rw [Finset.prod_eq_zero (Finset.mem_univ b) (zero b e)]
        simp [e]
    rw [eq]
    exact reduce x power _
  simpa using finrank_le_of_span_eq_top span

end ThreeBody.SignCount
