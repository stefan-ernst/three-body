module

public import ThreeBody.ReturnCancellation
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! TB-98. A commuting vector field supplies a column of the launch
derivative at every visit. Work on the independent reciprocal lift. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open BlockArc BlockLearn PredictionTarget Filter Topology Set

variable {p : Body → ℚ} {h : ℚ} {R : ℝ} {x : Z}

structure Symmetry (p : Body → ℚ) (h : ℚ) (W : Z → Z) : Prop where
  hol : ∀ z, AnalyticAt ℝ W z
  bracket : ∀ z, fderiv ℝ W z (vector p h z) = fderiv ℝ (vector p h) z (W z)

namespace Symmetry

private theorem rate (safe : Cell.Safe p h R) (small : ‖x‖+1 ≤ R)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    fderiv ℝ (PredictionTarget.slice p h) (t,x) (1,0) =
      vector p h (PredictionTarget.slice p h (t,x)) := by
  let F := PredictionTarget.slice p h
  have c (s : ℝ) : ContinuousAt (fun r => (r,x)) s :=
    continuousAt_id.prodMk_nhds continuousAt_const
  have left : ContinuousOn (fun s => fderiv ℝ F (s,x) (1,0)) (Icc (0:ℝ) 1) := fun s hs =>
    (((slice_smooth safe hs small).continuousAt_fderiv (by norm_num) |>.comp
      (f := fun r => (r,x)) (c s)).clm_apply
      continuousAt_const).continuousWithinAt
  have cv : ContDiff ℝ 1 (vector p h) := smooth_field _ _
  have right : ContinuousOn (fun s => vector p h (F (s,x))) (Icc (0:ℝ) 1) := fun s hs =>
    (cv.continuous.continuousAt.comp ((slice_smooth safe hs small).continuousAt.comp (f := fun r => (r,x))
      (c s))).continuousWithinAt
  have eq : EqOn (fun s => fderiv ℝ F (s,x) (1,0)) (fun s => vector p h (F (s,x)))
      (Ioo (0:ℝ) 1) := by
    intro s hs
    exact (((slice_smooth safe (Ioo_subset_Icc_self hs) small).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt (f := fun r => (r,x)) s ((hasDerivAt_id' s).prodMk
      (hasDerivAt_const s x))).unique (slice_rate safe small hs)
  exact eq.of_subset_closure left right Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one]) ht

private def push (p : Body → ℚ) (h : ℚ) (x u : Z) (t : ℝ) :=
  fderiv ℝ (PredictionTarget.slice p h) (t,x) (0,u)

private theorem linear (safe : Cell.Safe p h R) (small : ‖x‖+1 < R)
    (u : Z) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (push p h x u)
      (fderiv ℝ (vector p h) (PredictionTarget.slice p h (t,x)) (push p h x u t)) t := by
  let F := PredictionTarget.slice p h
  let H := fderiv ℝ (fderiv ℝ F) (t,x)
  have sm : ContDiffAt ℝ 2 F (t,x) := slice_smooth safe ht small.le
  have d := ((sm.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt
  have ds := d.comp_hasDerivAt t (f := fun r => (r,x)) ((hasDerivAt_id' t).prodMk
    (hasDerivAt_const t x))
  have dr := d.comp_hasDerivAt_of_eq 0 (launch_line u x t) (by simp)
  have mixed : HasDerivAt (fun r : ℝ => vector p h (F (t,x+r • u)))
      (H (0,u) (1,0)) 0 := by
    have e := dr.clm_apply (hasDerivAt_const (0:ℝ) ((1,0) : ℝ × Z))
    apply (e.congr_deriv (show _ = H (0,u) (1,0) by simp [H])).congr_of_eventuallyEq
    have near : Tendsto (fun r : ℝ => ‖x+r • u‖+1) (𝓝 0) (𝓝 (‖x‖+1)) := by
      simpa using (show Continuous (fun r : ℝ => ‖x+r • u‖+1) by fun_prop).tendsto 0
    filter_upwards [near.eventually (gt_mem_nhds small)] with r hr
    exact (rate safe (le_of_lt hr) t ht).symm
  have line := (sm.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (launch_line u x t) (by simp)
  have cv : ContDiff ℝ 1 (vector p h) := smooth_field _ _
  have sym : H (1,0) (0,u) = H (0,u) (1,0) := sm.isSymmSndFDerivAt (by simp) _ _
  have e := ds.clm_apply (hasDerivAt_const t (0,u))
  exact (e.congr_deriv (show _ = H (1,0) (0,u) by simp [H])).congr_deriv (sym.trans
    (mixed.unique ((cv.differentiable (by norm_num) (F (t,x))).hasFDerivAt.comp_hasDerivAt_of_eq
      0 line (by simp))))

variable {W : Z → Z} (a : Symmetry p h W)
include a

theorem step (safe : Cell.Safe p h R) (small : ‖x‖+1 < R) :
    fderiv ℝ (realStep p h) x (W x) = W (realStep p h x) := by
  let F := PredictionTarget.slice p h
  let z (t : ℝ) := F (t,x)
  let v := push p h x (W x)
  let D (t) := fderiv ℝ (vector p h) (z t)
  let e (t) := v t - W (z t)
  have line (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun r : ℝ => F (t,x+r • W x)) (v t) 0 :=
    ((slice_smooth safe ht small.le).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (launch_line _ _ _) (by simp)
  have start : e 0 = 0 := by
    have l := line 0 (by simp)
    simp only [F,slice_zero] at l
    exact sub_eq_zero.mpr (by simpa [z,F] using l.unique (launch_line (W x) x 0).snd)
  have dz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt z (vector p h (z t)) t :=
    (((slice_smooth safe ht small.le).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      (f := fun r => (r,x)) t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).congr_deriv
      (rate safe small.le t ht)
  have de (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt e (D t (e t)) t := by
    change HasDerivAt e (D t (v t - W (z t))) t
    rw [map_sub]
    exact (linear safe small (W x) t ht).sub
      ((((a.hol _).differentiableAt.hasFDerivAt).comp_hasDerivAt t (dz t ht)).congr_deriv
        (a.bracket _))
  have cv : ContDiff ℝ 1 (vector p h) := smooth_field _ _
  have cd : ContinuousOn D (Icc (0:ℝ) 1) :=
    (cv.continuous_fderiv (by norm_num)).comp_continuousOn fun t ht =>
      (dz t ht).continuousAt.continuousWithinAt
  obtain ⟨K,bd⟩ := isCompact_Icc.exists_bound_of_continuousOn cd
  have last := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := e) (f' := fun t => D t (e t)) (K := K)
    (fun t ht => (de t ht).continuousAt.continuousWithinAt)
    (fun t ht => (de t (Ico_subset_Icc_self ht)).hasDerivWithinAt) start
    (fun t ht => ((D t).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (bd t (Ico_subset_Icc_self ht)) (norm_nonneg _))) 1 (by simp)
  have l := line 1 (by simp)
  simp only [F,slice_one] at l
  have sm : DifferentiableAt ℝ (realStep p h) x := by
    simpa only [Function.comp_def,slice_one] using
      ((slice_smooth safe (by simp : (1:ℝ) ∈ Icc 0 1) small.le).differentiableAt
        (by norm_num)).comp x (f := fun y => ((1:ℝ),y)) (by fun_prop)
  have der := sm.hasFDerivAt.comp_hasDerivAt_of_eq
    0 (launch_line (W x) x 0).snd (by simp)
  exact (der.unique l).trans (by simpa [e,z,F] using sub_eq_zero.mp last)

theorem along {M : Set Z} {S : M → M} {k : ℕ} (m : Mesh p h S k) (y : M) (j : ℕ) :
    fderiv ℝ (samples p h j) y.val (W y) = W (S^[j] y) := by
  induction j with
  | zero => simp [samples]
  | succ j ih =>
    have eq : samples p h j y = (S^[j] y).val := m.along j y
    have sm : DifferentiableAt ℝ (realStep p h) (samples p h j y) := by
      rw [eq]; exact (analyticStep m.safe (m.small _).le).differentiableAt
    rw [show samples p h (j+1) = realStep p h ∘ samples p h j from Function.iterate_succ' ..,
      fderiv_comp _ sm (m.hol j y).differentiableAt,ContinuousLinearMap.comp_apply,ih,eq,
      a.step m.safe (add_lt_add_left (m.small _) 1),m.step,Function.iterate_succ_apply']

end Symmetry
end ThreeBody.ReturnRows
