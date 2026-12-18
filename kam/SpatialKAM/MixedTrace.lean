module

public import SpatialKAM.TraceHessian
import Mathlib.Tactic.Ring

/-! Return to the actual mixed action coefficients. Summing the
parallel and transverse Hessians takes the trace of the numerator;
this is where both projections acquire the same horizontal orbit. -/
@[expose] public noncomputable section
namespace SpatialKAM.RPS.Hierarchy
open KAM.Planetary KAM.Kepler SecularForm Real Set Filter Topology Projected Gram

def normal (r : ℝ) (v : Fast) : Fast := ![v 0 / √r,v 1]

theorem point_eq {r : ℝ} (hr : 0 < r) (s : ℝ) (v t : Fast) :
    point (s • v,path r,s • (0:Fast)) t 0 =
      r^2 • orbit ((s • normal r v) 0) (t 0) ∧
    point (s • v,path r,s • (0:Fast)) t 1 =
      orbit ((s • normal r v) 1) (t 1) := by
  simp only [point,path,mul_zero,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,
    Matrix.cons_val_zero,Matrix.cons_val_one,normal,← mul_div_assoc]
  exact ⟨rescale hr (s*v 0) (t 0),rfl⟩

theorem trace_eq {r : ℝ} (hr : 0 < r) (s : ℝ) (v : Fast)
    (h : (r^2,s • normal r v) ∈ region) :
    mean Projected.axis (s • v,path r,s • (0:Fast)) +
      mean (0,1) (s • v,path r,s • (0:Fast)) =
      r^4 * potential (r^2,s • normal r v) := by
  let z := (s • v,path r,s • (0:Fast))
  let x := fun t : Fast => orbit ((s • normal r v) 0) (t 0)
  let y := fun t : Fast => orbit ((s • normal r v) 1) (t 1)
  have hx : Continuous x :=
    (continuous_orbit (h.2.1.trans (by norm_num))).comp (continuous_apply 0)
  have hy : Continuous y :=
    (continuous_orbit (h.2.2.trans (by norm_num))).comp (continuous_apply 1)
  have hd : Continuous (fun t => planeLength (r^2 • x t - y t)) :=
    (show Continuous planeLength by unfold planeLength; simp only [planeSq_fin2]; fun_prop).comp
      (f := fun t => r^2 • x t - y t) (by fun_prop)
  have hc (u : Node) : Continuous (Projected.kernel u z) := by
    unfold Projected.kernel z
    simp_rw [fun t => (point_eq hr s v t).1,fun t => (point_eq hr s v t).2]
    change Continuous (fun t => project u (r^2 • x t) * project u (y t) /
      planeLength (r^2 • x t - y t)^3)
    apply Continuous.div _ (hd.pow 3) (fun t => pow_ne_zero _ (separated h t).ne')
    simp only [project,Pi.smul_apply,smul_eq_mul]
    fun_prop
  have he (t) : Projected.kernel Projected.axis z t + Projected.kernel (0,1) z t =
      r^2 * (planeDot (x t) (y t) / planeLength (r^2 • x t - y t)^3) := by
    simp only [Projected.kernel,z,(point_eq hr s v t).1,(point_eq hr s v t).2,
      Projected.axis,project,Pi.smul_apply,smul_eq_mul,planeDot_fin2,x,y]
    ring
  rw [mean,mean,← avg_add ((hc Projected.axis).continuousOn.integrableOn_compact isCompact_cell)
    (hc (0,1)),funext he,avg_const_mul]
  unfold x y
  rw [trace_mean h]
  ring

theorem trace_hessian {r : ℝ} (hr : 0 < r) (ha : |r^2| < 1/4) (v : Fast) :
    form (path r) Projected.axis v 0 + form (path r) Projected.axis 0 v =
      r^4 * B (r^2) (normal r v) := by
  have hi (i) : 0 < path r i := by fin_cases i; exact hr; exact one_pos
  have hg : path r 0^2 < path r 1^2 := by
    change r^2 < (1:ℝ)^2
    linarith [le_abs_self (r^2)]
  have ho : form (path r) (0,1) v 0 = form (path r) Projected.axis 0 v := by
    rw [orient hi hg]
    simp only [along,across,zero_smul,one_smul,add_zero,zero_sub]
    unfold form
    rw [show ((0:Fast),0,-v) = -((0,0,v) : Args) by simp,map_neg,map_neg,neg_apply,neg_neg]
  have hd (u : Node) : ContDiffAt ℝ 2
      (fun s : ℝ => mean u (s • v,path r,s • (0:Fast))) 0 := by
    let g := fun s : ℝ => (s • v,path r,s • (0:Fast))
    have hf : AnalyticAt ℝ (mean u) (g 0) := by
      simpa [g,origin] using analytic hi hg u
    exact hf.contDiffAt.comp (f := g) 0 (by unfold g; fun_prop)
  have ht : ∀ᶠ s : ℝ in 𝓝 0, (r^2,s • normal r v) ∈ region :=
    (show Continuous (fun s : ℝ => (r^2,s • normal r v)) by fun_prop).continuousAt.eventually
      (region_open.eventually_mem (by simpa [region] using ha))
  rw [← ho,form_eq hi hg,form_eq hi hg,← iteratedDeriv_fun_add (hd _) (hd _),
    B_eq ha,← iteratedDeriv_const_mul_field]
  exact EventuallyEq.iteratedDeriv_eq 2 (ht.mono fun s hs => trace_eq hr s v hs)

theorem last_trace {r : ℝ} (hr : 0 < r) (ha : |r^2| < 1/4) (i : Fin 2) :
    let v := col (path r) i
    lastColumn (Projected.tilt (path r)) i.castSucc =
      Ray.scale (path r) * (r^4 * B (r^2) (normal r v)) +
      (v 0 ^ 2 / (2*r^2) + v 1 ^ 2 / 2) * Ray.firstMode (path r) := by
  intro v
  rw [last_eq,← trace_hessian hr ha]
  change 2 * (Q (path r) true v + Q (path r) false v) = _
  simp only [Q,Projected.pack,ite_true,Bool.false_eq_true,ite_false,form,
    show path r 0 = r from rfl,show path r 1 = 1 from rfl]
  ring

end SpatialKAM.RPS.Hierarchy
