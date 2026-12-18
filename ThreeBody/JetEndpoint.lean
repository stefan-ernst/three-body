module

public import ThreeBody.JetMap
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! TB-75. Pass the exact graph and volume identities through the seam
between two reference cells. No composition of finite truncations. -/
@[expose] public noncomputable section
namespace ThreeBody.BlockLearn.Reference
open BlockArc BlockVolume
abbrev S := PowerSeries ℝ
abbrev FM := Matrix Coord Coord S

def EndValue (s : S) (x : ℝ) := HasSum (fun i => PowerSeries.coeff i s) x

theorem at_constant (x : ℝ) : EndValue (PowerSeries.C x) x := by
  simpa only [EndValue, PowerSeries.coeff_C] using hasSum_ite_eq (0:ℕ) x

theorem endMap : JetMap EndValue := by
  refine ⟨by simpa using at_constant 0, by simpa using at_constant 1, ?_, ?_, ?_⟩
  · intro a b x y ha hb
    simpa only [EndValue,map_add] using HasSum.add ha hb
  · intro a b x y ha hb
    simpa only [EndValue,map_sub] using HasSum.sub ha hb
  · intro a b x y ha hb
    unfold EndValue at *
    have sa := ha.summable.norm
    have sb := hb.summable.norm
    simp only [PowerSeries.coeff_mul]
    rw [← ha.tsum_eq, ← hb.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm sa sb]
    exact (summable_norm_sum_mul_antidiagonal_of_summable_norm sa sb).of_norm.hasSum

def base (U : FM) := U.map PowerSeries.constantCoeff

def Valid (x y : Z) (U : BlockVolume.Tangent) :=
  onGraph y ∧ U.det * weight x = weight y

theorem pass {x y : Z} {U : FM} {W : BlockVolume.Tangent} {z : Coord → S}
    (hz : ∀ l, EndValue (z l) (y l)) (hu : ∀ l b, EndValue (U l b) (W l b))
    (graph : ∀ e, z (.inr e)^2 * gaps z e = 1)
    (vol : U.det * weight (fun l => PowerSeries.C (x l)) = weight z) : Valid x y W := by
  constructor
  · intro e
    have h := endMap.mul (endMap.pow (hz (.inr e)) 2) (endMap.gaps hz e)
    rw [graph] at h
    exact HasSum.unique h endMap.one
  · have h := endMap.mul (endMap.det hu) (endMap.weight fun l => at_constant (x l))
    rw [vol] at h
    exact HasSum.unique h (endMap.weight hz)

theorem at_launch {q : BlockCheck.Query} (apart : ∀ i j, i ≠ j → 0 < q.square i j)
    {x : Z} (hx : x = graph q.input.p q.input.v) : onGraph x := by
  rw [hx]
  apply graph_eq
  intro i j h
  rw [BlockCheck.square_eq]
  exact Real.sqrt_pos_of_pos (by exact_mod_cast apart i j h)

theorem first_matrix {c : Setup} {q : BlockCheck.Query} {mesh : ℕ → Z} {flow : ℕ → Z → Z}
    {R : ℝ} (motion : Cell.Motion c q mesh flow R) {U : FM}
    (h : ∀ l b, PowerSeries.coeff 0 (U l b) =
      deriv (fun s : ℝ => MvPolynomial.eval (flow 0 (mesh 0 + Pi.single b s))
        (Cell.poly q.m (c.step q) 0 l)) 0) : base U = 1 := by
  ext l b
  rw [base, Matrix.map_apply, ← PowerSeries.coeff_zero_eq_constantCoeff, h, Matrix.one_apply]
  by_cases e : l = b
  · subst l
    simp only [motion.origin, Cell.poly, CellLie.term_zero, MvPolynomial.eval_X,
      Pi.add_apply, Pi.single_eq_same, ite_true]
    exact ((hasDerivAt_id' (0:ℝ)).const_add _).deriv
  · simp [motion.origin, Cell.poly, e]

end ThreeBody.BlockLearn.Reference
