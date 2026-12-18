module

public import ThreeBody.SignPower
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp

/-! Pure powers of one higher degree give an explicit bound on
distinct local maxima. No generic-position hypothesis. -/
@[expose] public noncomputable section
namespace ThreeBody.SignCount
open MvPolynomial

variable {ι α : Type} [Fintype ι]

def powers (k : ℕ) : MvPolynomial ι ℝ := ∑ i, X i ^ k

private theorem critical {x : ι → ℝ} {p : MvPolynomial ι ℝ}
    (peak : IsLocalMax (fun z => eval z p) x) (i : ι) :
    eval x (pderiv i p) = 0 := by
  classical
  let u : ι → ℝ := Pi.single i 1
  let v : ι → MvPolynomial ι ℝ := Pi.single i 1
  let z := fun t : ℝ => x + t • u
  have zero : z 0 = x := by simp [z]
  have dz : HasDerivAt z (fun j => eval (z 0) (v j)) 0 := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa [z,u,v,Pi.single_apply,apply_ite] using
      (((hasDerivAt_id' (0:ℝ)).mul_const (u j)).const_add (x j))
  have h := CellLie.chain (v := v) dz p
  unfold v at h
  rw [zero,← pderiv_def] at h
  rw [← zero] at peak
  exact (peak.comp_continuous dz.continuousAt).hasDerivAt_eq_zero h

theorem peaks [Fintype α] {k : ℕ} {p : MvPolynomial ι ℝ} (deg : p.totalDegree < k)
    (x : α → ι → ℝ) (inj : Function.Injective x)
    (peak : ∀ a, IsLocalMax (fun z => eval z (p - powers (k+1))) (x a)) :
    Fintype.card α ≤ k ^ Fintype.card ι := by
  classical
  apply power_bound x inj
  intro i
  refine ⟨C ((k:ℝ)+1)⁻¹ * pderiv i p,?_,?_⟩
  · have degree : (pderiv i p).totalDegree ≤ p.totalDegree := by
      rw [pderiv_def]
      apply (CellLie.lie_degree (K := 0) _ _).trans (Nat.le_refl _)
      intro j
      rw [Pi.single_apply]
      split <;> simp
    exact (totalDegree_mul ..).trans_lt (by simpa using degree.trans_lt deg)
  · intro a
    have h := critical (peak a) i
    have eq : pderiv i (powers (k+1) : MvPolynomial ι ℝ) = ((k:MvPolynomial ι ℝ)+1)*X i^k := by
      rw [powers,map_sum,Finset.sum_eq_single i]
      · simp
      · intro j _ ne
        simp [pderiv_X_of_ne ne]
      · simp
    rw [map_sub,eq,map_sub,map_mul,map_add,map_natCast,map_one,map_pow,eval_X,sub_eq_zero] at h
    rw [map_mul,eval_C,h,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

end ThreeBody.SignCount
