module

public import ThreeBody.BlockCheck
import ThreeBody.SpatialPrediction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-108. Converting the joint output guarantee into a rational
decision in a promised pair-distance gap. The external hardness
reduction and its input-size claims are not hypotheses of prediction. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery
open BlockArc BlockCheck Spatial

def squareRead (y : Answer) (a b : Body) : ℚ :=
  ∑ k, (y (.inl (b,k)) - y (.inl (a,k)))^2

theorem distance_gap {x v : Triple} {y : Answer} {r : ℚ} {k p : ℕ}
    (scale : (1:ℚ)/2^k ≤ r) (prec : k+4 ≤ p)
    (err : distance x v (fun i => (y i:ℝ)) ≤ 1/2^p) (a b : Body) :
    let D := separation (x a) (x b)
    (D ≤ (r:ℝ)/2 → squareRead y a b < r^2) ∧
    (2*(r:ℝ) ≤ D → r^2 < squareRead y a b) := by
  let z : Triple := fun j l => y (.inl (j,l))
  have bound : |separation (x a) (x b) - separation (z a) (z b)| ≤ 4*(1/2^p) := by
    apply change_bound _ _ _ _ (by positivity)
    intro j l
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    exact (Finset.single_le_sum (f := fun i => (physical x v i - (y i:ℝ))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (.inl (j,l)))).trans
        (Real.sqrt_le_iff.mp err).2
  have gap : (1:ℝ)/2^k ≤ r := by simpa using (Rat.cast_le (K := ℝ)).mpr scale
  have pos := lt_of_lt_of_le (by positivity : (0:ℝ) < 1/2^k) gap
  have small : (1:ℝ)/2^p ≤ (1/2^k)/16 := by
    rw [div_div,← show (2:ℝ)^4 = 16 by norm_num,← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) prec)
  have nonneg : 0 ≤ separation (z a) (z b) := Real.sqrt_nonneg _
  have exactSq : separation (z a) (z b)^2 = (squareRead y a b:ℝ) := by
    rw [separation,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [squareRead,z]
  obtain ⟨left,right⟩ := abs_le.mp bound
  constructor
  · intro low
    have le := pow_lt_pow_left₀ (show separation (z a) (z b) < (r:ℝ) by linarith)
      nonneg (by decide : (2:ℕ) ≠ 0)
    rw [exactSq] at le
    exact_mod_cast le
  · intro high
    have le := pow_lt_pow_left₀ (show (r:ℝ) < separation (z a) (z b) by linarith)
      pos.le (by decide : (2:ℕ) ≠ 0)
    rw [exactSq] at le
    exact_mod_cast le

end ThreeBody.EndpointDiscovery
