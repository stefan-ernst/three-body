module

public import ThreeBody.BlockSnapshot
public import ThreeBody.EndpointDistanceGap
import ThreeBody.SpatialPrediction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-169. Additive, rational distance from the accepted state.
`radical` rounds an inverse square root; invert its argument exactly. -/
@[expose] public section
namespace ThreeBody.PairReadout
open BlockLearn BlockArc BlockCheck EndpointDiscovery Binary Wire

def read (a b : Body) (p : ℕ) (y : Answer) : ℚ :=
  radical (p+1) (squareRead y a b)⁻¹

theorem fast (a b : Body) :
    Fast (unary.pair answers) rat (fun z => read a b z.1 z.2) := by
  have scan := Scan.unary.pair Report.answerScan
  have out := Fast.snd Scan.unary answers
  have co (i k : Fin 3) := (Fast.atIndex Scan.rat physicalIndex (.inl (i,k))).comp out
  have term (k : Fin 3) := Fraction.square.comp ((co b k).qsub (co a k) scan)
  have sq := ((term 0).qadd (term 1) scan).qadd (term 2) scan
  have p := Fast.succ.comp (Fast.fst Scan.unary Report.answerScan)
  refine (Fraction.inverseRoot.comp (p.pair (Fraction.inv.comp sq) scan)).congr ?_
  intro z
  simp only [read,squareRead,Fin.sum_univ_three]

private theorem rounded (p : ℕ) (z : ℚ) (hz : 0 ≤ z) :
    |(radical p z⁻¹:ℝ) - Real.sqrt (z:ℝ)| ≤ ulp p := by
  rcases hz.eq_or_lt with e|h
  · subst z; simpa [radical] using (ulp_pos p).le
  simpa [Real.sqrt_inv] using radical_error p z⁻¹ (inv_pos.mpr h)

theorem accurate {x v : Triple} {y : Answer} {p : ℕ}
    (err : distance x v (fun i => (y i:ℝ)) ≤ 1/2^(p+3)) (a b : Body) :
    |(read a b p y:ℝ) - separation (x a) (x b)| ≤ 1/2^p := by
  let z : Triple := fun j l => y (.inl (j,l))
  have first : |(read a b p y:ℝ) - separation (z a) (z b)| ≤ ulp (p+1) := by
    have h := rounded (p+1) (squareRead y a b) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simpa [read,squareRead,separation,z] using h
  have second : |separation (x a) (x b) - separation (z a) (z b)| ≤ 4*(1/2^(p+3)) := by
    apply Spatial.change_bound _ _ _ _ (by positivity)
    intro j l
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    exact (Finset.single_le_sum (f := fun i => (physical x v i - (y i:ℝ))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (.inl (j,l)))).trans
        (Real.sqrt_le_iff.mp err).2
  rw [abs_sub_comm] at second
  refine ((abs_sub_le _ _ _).trans (add_le_add first second)).trans ?_
  rw [ulp,pow_add,pow_add]
  field_simp
  norm_num

end ThreeBody.PairReadout
