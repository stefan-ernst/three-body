module

public import ThreeBody.ReturnCone
import Mathlib.Tactic.Linarith

/-! TB-98. Nearest projected points cannot lie over a hole. The
second sign in the extremum test came from the inverse translation. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows.Series
open BlockArc PredictionTarget ReturnGroup Filter Topology Metric Set Mixed

variable {M : Set Z} {S : M → M} {x y : M} {P : Rows5} {F : Five → Record}

def loss (z w : Five) : ℝ := ∑ b, (w b - z b)^2

theorem loss_hol (z w : Five) : AnalyticAt ℝ (loss z) w :=
  Finset.univ.analyticAt_fun_sum fun b _ =>
    (((ContinuousLinearMap.proj b : Five →L[ℝ] ℝ).analyticAt w).sub analyticAt_const).pow 2

theorem loss_bound {z w : Five} {r : ℝ} (hr : 0 ≤ r) (le : loss z w ≤ r^2) :
    dist w z ≤ r := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro b
  have bd := (Finset.single_le_sum (f := fun i => (w i-z i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ b)).trans le
  rw [Pi.sub_apply,Real.norm_eq_abs]
  nlinarith [sq_abs (w b-z b)]

theorem stationary {z w : Five} (zero : ∀ v, fderiv ℝ (loss z) w v = 0) : w = z := by
  let v := w-z
  have line : HasDerivAt (fun t : ℝ => w+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add w
  have diff := (loss_hol z w).differentiableAt.hasFDerivAt
  have val : w+(0:ℝ) • v = w := by simp
  have d : HasDerivAt (fun t : ℝ => loss z (w+t • v)) 0 0 := by
    have e := (show HasFDerivAt (loss z) (fderiv ℝ (loss z) w) (w+(0:ℝ) • v) by
      rw [val]; exact diff).comp_hasDerivAt 0 line
    rw [zero] at e
    exact e
  have eq : (fun t : ℝ => loss z (w+t • v)) = fun t => (1+t)^2 * loss z w := by
    funext t
    unfold loss
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp only [v,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  rw [eq] at d
  have e := d.unique ((((hasDerivAt_id' (0:ℝ)).const_add 1).fun_pow 2).mul_const (loss z w))
  norm_num at e
  exact dist_le_zero.mp (loss_bound le_rfl (by linarith : loss z w ≤ (0:ℝ)^2))

theorem Both.nonneg {w : M → Five} {v z : Five} (hv : Both w y v) (c : Continuous w)
    (low : ∀ᶠ b in 𝓝 y, loss z (w y) ≤ loss z (w b)) :
    0 ≤ fderiv ℝ (loss z) (w y) v := by
  obtain ⟨b,s,pos,t,lim⟩ := hv
  have d := strict (loss_hol z (w y)).hasStrictFDerivAt ((c.tendsto _).comp t)
    tendsto_const_nhds lim
  exact ge_of_tendsto d ((t.eventually low).mono fun n hn =>
    mul_nonneg (pos n) (sub_nonneg.mpr hn))

theorem minimum {w : M → Five} {z : Five} (c : Continuous w)
    (low : ∀ᶠ b in 𝓝 y, loss z (w y) ≤ loss z (w b)) {D : Matrix5} (unit : IsUnit D)
    (dirs : ∀ b, Both w y (D (axis b)) ∧ Both w y (-(D (axis b)))) : w y = z := by
  let L := fderiv ℝ (loss z) (w y)
  have kill (b) : L (D (axis b)) = 0 := by
    have h := (dirs b).2.nonneg c low
    rw [map_neg,neg_nonneg] at h
    exact le_antisymm h ((dirs b).1.nonneg c low)
  apply stationary
  intro u
  let v := Ring.inverse D u
  have decomp : ∑ b, v b • D (axis b) = u := by
    change columns (fun b => D (axis b)) v = u
    rw [assemble]
    change (D * Ring.inverse D) u = u
    rw [Ring.mul_inverse_cancel _ unit]; rfl
  change L u = 0
  rw [← decomp,map_sum]
  simp only [map_smul,kill,smul_zero,Finset.sum_const_zero]

theorem landing_of_frame [CompactSpace M] (cut : Cut S x P) (R : Rotation S x)
    (frame : ∀ᶠ y in 𝓝 x, ∃ D : Matrix5, IsUnit D ∧ ∀ b,
      Both (obs P x) y (D (axis b)) ∧ Both (obs P x) y (-(D (axis b)))) :
    ∃ K, Landing x K (observe P x) := by
  classical
  obtain ⟨G,hol,base,read⟩ := cut.inverse R (observe_hol P x) (observe_zero P x)
    (observe_deriv P x)
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (read.and frame)
  have near := hol.continuousAt.tendsto
  rw [base] at near
  obtain ⟨δ,hd,small⟩ := Metric.mem_nhds_iff.mp (near.eventually (ball_mem_nhds _ hr))
  have cz : Continuous (fun z : Five => loss z 0) := by unfold loss; fun_prop
  have eps := (cz.tendsto 0).eventually (gt_mem_nhds
    (show loss 0 0 < (δ/3)^2 by simp [loss]; positivity))
  have full : ∀ᶠ z in 𝓝 (0:Five), ∃ y : M, G z = y.val ∧ obs P x y = z := by
    filter_upwards [eps,ball_mem_nhds _ (by positivity : 0 < δ/3)] with z hz close
    have cf : Continuous (fun y => loss z (obs P x y)) :=
      (continuous_iff_continuousAt.mpr fun w => (loss_hol z w).continuousAt).comp (obs_cont P x)
    have hx : x ∈ closedBall x r := mem_closedBall_self hr.le
    obtain ⟨y,hy,low⟩ := (isCompact_closedBall x r).exists_isMinOn ⟨x,hx⟩ cf.continuousOn
    obtain ⟨back,D,unit,dirs⟩ := sub hy
    have le : loss z (obs P x y) ≤ loss z (obs P x x) := low hx
    rw [obs_zero] at le
    have bd := loss_bound (by positivity) (le.trans (le_of_lt hz))
    have inty : y ∈ ball x r := by
      have mem : obs P x y ∈ ball 0 δ := mem_ball.mpr ((dist_triangle _ z _).trans_lt
        (by linarith [mem_ball.mp close]))
      have b : G (obs P x y) ∈ ball x.val r := small mem
      rw [show G (obs P x y) = y.val from back] at b
      exact b
    have e := minimum (obs_cont P x) (z := z)
      ((eventually_mem_set.mpr (isOpen_ball.mem_nhds inty)).mono fun _ h =>
        low (ball_subset_closedBall h)) unit dirs
    exact ⟨y,by rw [← e]; exact back,e⟩
  let K (w : Five) : M := if h : G w ∈ M then ⟨G w,h⟩ else x
  have val : ∀ᶠ w in 𝓝 0, G w = (K w).val ∧ obs P x (K w) = w := by
    filter_upwards [full] with w hw
    obtain ⟨y,e,h⟩ := hw
    have k : K w = y := by simp [K,e,y.property]
    exact ⟨by rw [k,e],by rw [k,h]⟩
  refine ⟨K,Subtype.ext (val.self_of_nhds.1.symm.trans base),
    hol.congr (val.mono fun _ h => h.1),observe_hol P x,val.mono fun _ h => h.2,?_⟩
  have t := (obs_cont P x).tendsto x
  rw [obs_zero] at t
  filter_upwards [t.eventually val,read] with y h e
  exact Subtype.ext (h.1.symm.trans e)

theorem States.landing [CompactSpace M] (a : States S x P F) (R : Rotation S x)
    (axes : ∀ b, Secant S x P (axis b)) : ∃ K, Landing x K (observe P x) :=
  landing_of_frame a.cut R (a.frame R axes)

end ThreeBody.ReturnRows.Series
