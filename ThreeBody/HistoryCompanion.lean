module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-226. Finite estimates for a local companion reduction.
The probe center and its scale range over two fixed grids. -/
@[expose] public section
namespace ThreeBody.HistoryCompanion
open Polynomial Finset

/-- A coefficient of the probe determinant, at the true center, is
controlled by values with both arguments on grids. No grid node has
to coincide with the point at which the cyclic rows are evaluated. -/
theorem probe {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (a : ι → ℂ) (b : κ → ℂ)
    (ha : Set.InjOn a s) (hb : Set.InjOn b t)
    (p : ℂ[X]) (q : ι → ℂ[X]) (c : ℂ)
    (hp : p.degree < s.card) (hq : ∀ i ∈ s, (q i).degree < t.card)
    (agree : ∀ i ∈ s, p.eval (a i) = (q i).eval c)
    (unit : p.coeff (s.card-1) = 1) {M : ℝ}
    (table : ∀ i ∈ s, ∀ j ∈ t, ‖(q i).eval (b j)‖ ≤ M) :
    1 ≤ M * (∑ j ∈ t, ‖(Lagrange.basis t b j).eval c‖) *
      ∑ i ∈ s, ‖(∏ j ∈ s.erase i, (a i - a j))⁻¹‖ := by
  have row (i : ι) (hi : i ∈ s) :
      ‖p.eval (a i)‖ ≤ M * ∑ j ∈ t, ‖(Lagrange.basis t b j).eval c‖ := by
    rw [agree i hi, Lagrange.eq_interpolate hb (hq i hi),
      Lagrange.interpolate_apply, eval_finsetSum, Finset.mul_sum]
    apply (norm_sum_le ..).trans
    exact Finset.sum_le_sum fun j hj => by
      rw [eval_mul, eval_C, norm_mul]
      exact mul_le_mul_of_nonneg_right (table i hi j hj) (norm_nonneg _)
  have one := congrArg (fun z : ℂ => ‖z‖) (unit.symm.trans (Lagrange.coeff_eq_sum ha hp))
  rw [norm_one] at one
  rw [one, Finset.mul_sum]
  apply (norm_sum_le ..).trans
  exact Finset.sum_le_sum fun i hi => by
    rw [div_eq_mul_inv, norm_mul]
    exact mul_le_mul_of_nonneg_right (row i hi) (norm_nonneg _)

/-- The compact limiting companion family has a spectral split.
No simplicity of the roots is needed. -/
theorem split {p : ℂ[X]} (sp : p.Splits) (mon : p.Monic)
    (deg : p.natDegree ≠ 0) (tr : p.nextCoeff = 0) (lower : p ≠ X^p.natDegree) :
    ∃ a ∈ p.roots, ∃ b ∈ p.roots, a ≠ b := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (sp.roots_ne_zero deg)
  by_contra! only
  have rep := Multiset.eq_replicate_card.mpr (fun b hb => only b hb a ha)
  have eq := sp.eq_prod_roots_of_monic mon
  rw [rep, Multiset.map_replicate, Multiset.prod_replicate, ← sp.natDegree_eq_card_roots] at eq
  rw [eq, (monic_X_sub_C a).nextCoeff_pow, nextCoeff_X_sub_C, nsmul_eq_mul] at tr
  have nz : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr deg
  have zero := neg_eq_zero.mp ((mul_eq_zero.mp tr).resolve_left nz)
  apply lower
  simpa only [zero, map_zero, sub_zero] using eq

/-- One differential change in the normalized large block.
`H` is the fixed split reference, `B` the retained part, `R`
the off-block part and `D` the scaled derivative of the change. -/
theorem reduce {A : Type*} [Ring A] (H B R X D : A) (solve : H*X-X*H = -R) :
    (H+B+R)*(1+X) - D - (1+X)*(H+B) = (B+R)*X-X*B-D := by
  rw [show R = -(H*X-X*H) by rw [solve, neg_neg]]
  noncomm_ring

/-- The inverse is bounded by two. The derivative is paid in
the same units as the normalized coupling. -/
theorem halve {b r x d k : ℝ}
    (hb : 0 ≤ b) (hr : 0 ≤ r)
    (small : k*(2*b+r) ≤ 1/8) (solve : x ≤ k*r) (charge : d ≤ r/8) :
    2*((b+r)*x+x*b+d) ≤ r/2 := by
  nlinarith only [mul_le_mul_of_nonneg_right small hr,
    mul_le_mul_of_nonneg_left solve (show 0 ≤ 2*b+r by positivity), charge]

end ThreeBody.HistoryCompanion
