module

public import ThreeBody.PredictionAlignment
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-73. Independent reciprocal errors are conserved by the actual
undamped cell. Use a polynomial defect to exclude a crossing of zero. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Filter Topology Set Metric
open Chart (CZ)

def squareGap {𝕜 : Type} [CommRing 𝕜] (x : Coord → 𝕜) (e : Body) :=
  ∑ j, (pos x (right e) j - pos x (left e) j)^2

def bias {𝕜 : Type} [Field 𝕜] (x : Coord → 𝕜) (e : Body) :=
  (x (.inr e)^2)⁻¹ - squareGap x e

private theorem frozen {q w b : ℝ → ℝ}
    (dq : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt q (2*b t) t)
    (dw : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt w (-(w t)^3*b t) t)
    (cb : ContinuousOn b (Icc 0 1)) (hw : w 0 ≠ 0)
    {T : ℝ} (ht : T ∈ Icc (0:ℝ) 1) :
    w T ≠ 0 ∧ (w T ^ 2)⁻¹ - q T = (w 0 ^ 2)⁻¹ - q 0 := by
  let c := (w 0 ^ 2)⁻¹ - q 0
  let e := fun t => w t ^ 2 * (q t + c) - 1
  let A := fun t => -2*w t^2*b t
  have cw : ContinuousOn w (Icc 0 1) := fun t ht => (dw t ht).continuousAt.continuousWithinAt
  have ca : ContinuousOn A (Icc 0 1) := by unfold A; fun_prop
  have de (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt e (A t * e t) t := by
    apply ((((dw t ht).pow 2).mul ((dq t ht).add_const c)).sub_const 1).congr_deriv
    simp [A,e]
    ring
  have init : e 0 = 0 := by simp [e,c,hw]
  obtain ⟨L,hL⟩ := (isCompact_Icc.image_of_continuousOn ca).isBounded.exists_norm_le
  have last := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun t ht => (de t ht).continuousAt.continuousWithinAt)
    (fun t ht => (de t (Ico_subset_Icc_self ht)).hasDerivWithinAt) init
    (K := L) (fun t ht => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hL _ (mem_image_of_mem _ (Ico_subset_Icc_self ht)))
        (norm_nonneg _)) T ht
  have eq : w T^2*(q T+c) = 1 := sub_eq_zero.mp last
  have ne : w T ≠ 0 := by intro h; simp [h] at eq
  refine ⟨ne,?_⟩
  have inv : (w T^2)⁻¹ = q T + c := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ne)
    rw [eq,mul_inv_cancel₀ (pow_ne_zero 2 ne)]
  rw [inv,add_sub_cancel_left]

theorem path_bias {m : Body → ℚ} {h : ℚ} {R : ℝ} {z : ℝ → Z}
    (dz : ∀ t ∈ Icc (0:ℝ) 1, ‖z t‖ ≤ R ∧ HasDerivAt z (vector m h (z t)) t)
    (e : Body) (hx : z 0 (.inr e) ≠ 0) {T : ℝ} (ht : T ∈ Icc (0:ℝ) 1) :
    z T (.inr e) ≠ 0 ∧ bias (z T) e = bias (z 0) e := by
  let p := fun j t => pos (z t) (right e) j - pos (z t) (left e) j
  let v := fun j t => vel (z t) (right e) j - vel (z t) (left e) j
  let b := fun t => (h:ℝ) * ∑ j, p j t * v j t
  have cont : ContinuousOn z (Icc 0 1) := fun t ht => (dz t ht).2.continuousAt.continuousWithinAt
  have cb : ContinuousOn b (Icc 0 1) := by unfold b p v pos vel; fun_prop
  refine frozen (q := fun t => squareGap (z t) e) (w := fun t => z t (.inr e))
    ?_ ?_ cb hx ht
  · intro t ht
    have dp (j) : HasDerivAt (p j) ((h:ℝ)*v j t) t := by
      have d := hasDerivAt_pi.mp (dz t ht).2
      apply ((d (.inl (.inl (right e,j)))).sub (d (.inl (.inl (left e,j))))).congr_deriv
      simp [v,vector,field,mul_sub]
    apply (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (dp j).pow 2)).congr_deriv
    simp only [b,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by norm_num; ring)
  · intro t ht
    apply (hasDerivAt_pi.mp (dz t ht).2 (.inr e)).congr_deriv
    simp only [vector,field,Pi.smul_apply,smul_eq_mul,b,p,v]
    ring

theorem cell_bias {m : Body → ℚ} {h : ℚ} {R : ℝ} {x y : Z}
    (arc : Cell.Arc m h R x y) (e : Body) (hx : x (.inr e) ≠ 0) :
    y (.inr e) ≠ 0 ∧ bias y e = bias x e := by
  obtain ⟨z,rfl,rfl,dz⟩ := arc
  exact path_bias (m := m) (h := h) dz e hx (right_mem_Icc.mpr zero_le_one)

theorem graph_bias (x v : Body → Vec 3) (e : Body) : bias (graph x v) e = 0 := by
  unfold bias squareGap pos
  simp only [graph,physical,inv_pow,inv_inv,separation]
  rw [Real.sq_sqrt (by positivity),sub_self]

theorem embed_bias (x : Z) : bias (Chart.embed x) = Chart.embed (bias x) := by
  funext e
  simp [bias,squareGap,pos]

theorem bias_analytic {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {x : Coord → 𝕜} (hx : ∀ e, x (.inr e) ≠ 0) : AnalyticAt 𝕜 bias x := by
  refine analyticAt_pi_iff.mpr fun e => ?_
  have coord (i) := (ContinuousLinearMap.proj (R := 𝕜)
    (φ := fun _ : Coord => 𝕜) i).analyticAt x
  refine AnalyticAt.sub (((coord (.inr e)).pow 2).inv (pow_ne_zero 2 (hx e))) ?_
  unfold squareGap pos
  refine Finset.univ.analyticAt_fun_sum fun j _ => ?_
  exact ((coord (.inl (.inl (right e,j)))).sub (coord (.inl (.inl (left e,j))))).pow 2

theorem bias_hol {x : CZ} (hx : ∀ e, x (.inr e) ≠ 0) :
    AnalyticAt ℂ bias x := bias_analytic hx

end ThreeBody.PredictionTarget
