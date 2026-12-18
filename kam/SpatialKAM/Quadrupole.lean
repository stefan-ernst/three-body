module

public import SpatialKAM.UnitOrbit
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Remove the zero-mean dipole before passing to zero axis ratio.
The rationalized integrand extends jointly C² in the ratio and
both signed Poincaré coordinates. -/
@[expose] public noncomputable section
namespace SpatialKAM.RPS.Hierarchy
open KAM.Planetary KAM.Kepler SecularForm Real Set Filter Topology
open MeasureTheory (volume)

def divided (a : ℝ) (x y : Fast) :=
  let D := planeLength (a • x - y)
  let d := planeLength y
  let p := planeDot x y
  p * (2*p - a*planeSq x) * (D^2 + D*d + d^2) / (D^3 * d^3 * (D+d))

def integrand (w : ℝ × Fast) (t : Fast) :=
  divided w.1 (orbit (w.2 0) (t 0)) (orbit (w.2 1) (t 1))

def potential (w : ℝ × Fast) := avg (integrand w)

def region : Set (ℝ × Fast) :=
  {w | |w.1| < 1/4 ∧ |w.2 0| < 1/2 ∧ |w.2 1| < 1/2}

theorem region_open : IsOpen region := by
  change IsOpen ({w : ℝ × Fast | |w.1| < 1/4} ∩
    ({w : ℝ × Fast | |w.2 0| < 1/2} ∩ {w : ℝ × Fast | |w.2 1| < 1/2}))
  apply IsOpen.inter _ (IsOpen.inter _ _)
  all_goals exact isOpen_lt (by fun_prop) continuous_const

theorem bounds {s : ℝ} (hs : |s| < 1/2) (t : ℝ) :
    1/2 < planeLength (orbit s t) ∧ planeLength (orbit s t) < 2 := by
  have he : |ecc s| < 1/2 := by
    rw [ecc,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg s)
      (Real.sqrt_le_one.mpr (by linarith [sq_nonneg s]))) hs
  rw [radius (by linarith : |s| < 1),jac]
  have h := abs_lt.mp (lt_of_le_of_lt (show |ecc s * cos (anomaly s t)| ≤ |ecc s| by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)) he)
  constructor <;> linarith

theorem separated {w : ℝ × Fast} (hw : w ∈ region) (t : Fast) :
    0 < planeLength (w.1 • orbit (w.2 0) (t 0) - orbit (w.2 1) (t 1)) := by
  rw [planeLength_pos_iff,sub_ne_zero]
  intro e
  have h := congrArg planeLength e
  rw [planeLength_smul] at h
  have hb := (bounds hw.2.1 (t 0)).2
  linarith [(bounds hw.2.2 (t 1)).1,mul_le_mul_of_nonneg_left hb.le (abs_nonneg w.1),hw.1]

theorem divided_eq {a : ℝ} {x y : Fast} (hD : 0 < planeLength (a • x - y))
    (hd : 0 < planeLength y) :
    planeDot x y / planeLength (a • x - y)^3 =
      planeDot x y / planeLength y^3 + a * divided a x y := by
  have h : planeLength y ^ 2 - planeLength (a • x - y)^2 =
      a * (2 * planeDot x y - a * planeSq x) := by
    simp only [planeLength_sq,planeSq_fin2,planeDot_fin2,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  unfold divided
  dsimp only
  field_simp
  linear_combination planeDot x y * (planeLength (a • x - y)^2 +
    planeLength (a • x - y)*planeLength y + planeLength y^2) * h

theorem at_zero (x : Fast) {y : Fast} (hy : 0 < planeLength y) :
    divided 0 x y = 3 * planeDot x y ^ 2 / planeLength y ^ 5 := by
  simp only [divided,zero_smul,zero_sub,planeLength_neg,zero_mul,sub_zero,← two_mul]
  field_simp
  ring

theorem smooth_integrand {w : ℝ × Fast} (hw : w ∈ region) (t : Fast) :
    ContDiffAt ℝ 2 (Function.uncurry integrand) (w,t) := by
  let X := fun (i : Fin 2) (p : (ℝ × Fast) × Fast) => orbit (p.1.2 i) (p.2 i)
  have hx (i : Fin 2) : ContDiffAt ℝ 2 (X i) (w,t) := by
    have hi : |w.2 i| < 1 := by
      fin_cases i
      · exact hw.2.1.trans (by norm_num)
      · exact hw.2.2.trans (by norm_num)
    exact (smooth hi (t := t i)).comp (w,t) (f := fun p => (p.1.2 i,p.2 i)) (by fun_prop)
  have hD : 0 < planeLength (w.1 • X 0 (w,t) - X 1 (w,t)) := separated hw t
  have hd : 0 < planeLength (X 1 (w,t)) := lt_trans (by norm_num) (bounds hw.2.2 _).1
  have h₁ : ContDiffAt ℝ 2 (fun p => planeLength (p.1.1 • X 0 p - X 1 p)) (w,t) :=
    (analyticAt_planeLength (planeLength_pos_iff.mp hD)).contDiffAt.comp (w,t)
      (f := fun p => p.1.1 • X 0 p - X 1 p) (by fun_prop)
  have h₂ : ContDiffAt ℝ 2 (fun p => planeLength (X 1 p)) (w,t) :=
    (analyticAt_planeLength (planeLength_pos_iff.mp hd)).contDiffAt.comp (w,t) (hx 1)
  have hp : ContDiffAt ℝ 2 (fun p => planeDot (X 0 p) (X 1 p)) (w,t) := by
    simp only [planeDot_fin2]; fun_prop
  have hq : ContDiffAt ℝ 2 (fun p => planeSq (X 0 p)) (w,t) := by
    simp only [planeSq_fin2]; fun_prop
  exact ((hp.mul ((contDiffAt_const.mul hp).sub (contDiffAt_fst.fst.mul hq))).mul
    (((h₁.pow 2).add (h₁.mul h₂)).add (h₂.pow 2))).div
      (((h₁.pow 3).mul (h₂.pow 3)).mul (h₁.add h₂))
      (mul_pos (mul_pos (pow_pos hD _) (pow_pos hd _)) (add_pos hD hd)).ne'

theorem smooth_potential {w : ℝ × Fast} (hw : w ∈ region) : ContDiffAt ℝ 2 potential w := by
  have hc : ContDiffOn ℝ 2 (Function.uncurry integrand) (region ×ˢ SecularForm.cell 2) :=
    fun p hp => (smooth_integrand hp.1 p.2).contDiffWithinAt
  have h := ContDiffOn.parametric_integral (𝕜 := ℝ) (μ := volume) (f := integrand)
    (n := 2) region_open isCompact_cell (Subset.refl _) hc isCompact_cell.measure_lt_top.ne
  exact contDiffAt_const.mul (h.contDiffAt (region_open.mem_nhds hw))

theorem continuous_integrand {w : ℝ × Fast} (hw : w ∈ region) : Continuous (integrand w) :=
  continuous_iff_continuousAt.mpr fun t => (smooth_integrand hw t).continuousAt.comp
    (f := fun t => (w,t)) (continuousAt_const.prodMk continuousAt_id)

theorem trace_mean {a : ℝ} {v : Fast} (h : (a,v) ∈ region) :
    avg (fun t : Fast => planeDot (orbit (v 0) (t 0)) (orbit (v 1) (t 1)) /
      planeLength (a • orbit (v 0) (t 0) - orbit (v 1) (t 1))^3) = a * potential (a,v) := by
  let g := fun t : Fast => planeDot (orbit (v 0) (t 0)) (orbit (v 1) (t 1)) /
    planeLength (orbit (v 1) (t 1))^3
  have hs : |v 1| < 1 := h.2.2.trans (by norm_num)
  have hy (t : ℝ) : 0 < planeLength (orbit (v 1) t) := lt_trans (by norm_num) (bounds h.2.2 t).1
  have hx := (continuous_orbit (show |v 0| < 1 from h.2.1.trans (by norm_num))).comp
    (continuous_apply (0 : Fin 2) (A := fun _ => ℝ))
  have hz := (continuous_orbit hs).comp (continuous_apply (1 : Fin 2) (A := fun _ => ℝ))
  have hc : Continuous g := (continuous_planeDot_comp hx hz).div
    ((show Continuous planeLength by unfold planeLength; simp only [planeSq_fin2]; fun_prop).comp hz |>.pow 3)
    (fun t => pow_ne_zero 3 (hy (t 1)).ne')
  have he : avg g = 0 := by
    rw [avg,integral_cell_two hc.continuousOn]
    simp only [g,Matrix.cons_val_zero,Matrix.cons_val_one,dipole hs,intervalIntegral.integral_zero,
      smul_zero]
  have e (t : Fast) := divided_eq (separated h t) (hy (t 1))
  simp_rw [e]
  change avg (fun t => g t + a * integrand (a,v) t) = _
  rw [avg_add (f := g) (g := fun t => a * integrand (a,v) t)
    (hc.continuousOn.integrableOn_compact isCompact_cell)
    (continuous_const.mul (continuous_integrand h)),he,zero_add,avg_const_mul]
  rfl

end SpatialKAM.RPS.Hierarchy
