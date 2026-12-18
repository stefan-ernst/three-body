module

public import ThreeBody.EndpointPolynomial
public import ThreeBody.EndpointRationalJet
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The uncollected rational weight used by the endpoint program
is sharp. Different output coordinates can use different corners. -/
@[expose] public section
namespace ThreeBody.EndpointPolynomial
open BlockArc BlockLearn MvPolynomial EndpointDiscovery

private def corner (j : Body) : Z
  | .inl (.inl (i,_)) | .inl (.inr (i,_)) => if i = j then -1 else 1
  | .inr _ => 1

private theorem at_corner (m : Body → ℚ) (j : Body) (i : Coord) :
    |field (fun k => (m k:ℝ)) (corner j) i| ≤ Chart.mass (Cell.raw m i) := by
  have bound : ‖corner j‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    rintro ((⟨r,k⟩|⟨r,k⟩)|e) <;> simp [corner] <;> split <;> simp
  simpa only [one_pow,mul_one,Cell.map_raw,eval_C,eval_X] using
    CellLie.eval_box le_rfl bound (Cell.raw m i)

theorem sharp {m : Body → ℚ} (posMass : ∀ i, 0 < m i) :
    Signs.scale m = size m := by
  apply Rat.cast_injective (α := ℝ)
  rw [Signs.scale_eq]
  apply le_antisymm (scale_le m)
  rw [Cell.scale,size,Rat.cast_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases i with (⟨j,k⟩|⟨j,k⟩)|e
  · apply le_trans _ (at_corner m j _)
    simp [raw,weight,field,vel,var,corner]
  · apply le_trans _ (at_corner m j _)
    apply le_trans _ (le_abs_self _)
    fin_cases j <;>
      simp [field,raw,pos,corner,sum3,mul,num,sub,var,power,weight,Fin.sum_univ_three,
        Body,abs_of_pos (posMass _)] <;> ring_nf <;> exact le_rfl
  · apply le_trans _ (at_corner m (left e) _)
    have ne : right e ≠ left e := by fin_cases e <;> decide
    norm_num [field,raw,pos,vel,corner,ne,sum3,mul,num,sub,var,power,weight,
      Fin.sum_univ_three,Body]

end ThreeBody.EndpointPolynomial
