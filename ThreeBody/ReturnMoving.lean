module

public import ThreeBody.ReturnFrame
import Mathlib.Tactic.Positivity

/-! TB-98. Integrate the exact lag derivative along a short path at
launch. Approximate either end by a visit to get both tangent signs. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows.Frame
open BlockArc PredictionTarget ReturnGroup Filter Topology Set Series Mixed Metric
open ShiftTest.Patch (lag)

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {x y : M} {k : ℕ}
  {P : Rows5} {B : Five → Matrix5} {G : Five → Z} {V : Set M} {L : ℝ}
  (a : Frame p h S x P B G V) (m : Mesh p h S k) (R : Rotation S x)
  (links : Links x L) (hl : 1 ≤ L)

include a m R links hl

theorem send (hy : y ∈ V) {z : ℕ → M} {s : ℕ → ℝ} {u : Five} {j : ℕ → ℕ}
    (near : Tendsto z atTop (𝓝 x)) (lim : Tendsto (fun n => s n • obs P x (z n)) atTop (𝓝 u))
    (arrive : Tendsto (fun n => S^[j n] x) atTop (𝓝 y)) :
    Tendsto (fun n => S^[j n] (z n)) atTop (𝓝 y) ∧
    Tendsto (fun n => s n • (obs P x (S^[j n] (z n)) - obs P x (S^[j n] x)))
      atTop (𝓝 (B (obs P x y) u)) := by
  have read := (eventually_mem_set.mpr (a.opened.mem_nhds a.start)).mono a.read
  have l : Tendsto (fun n => s n • (obs P x (z n) - obs P x x)) atTop (𝓝 u) := by
    simpa only [obs_zero,sub_zero] using lim
  obtain ⟨γ,w,C,hc,left,right,src,der⟩ := ShiftTest.Patch.segment hl links near
    (a.back x a.start) read l
  have dst : Tendsto (fun q : ℕ × ℝ => S^[j q.1] (γ q.1 q.2)) strip (𝓝 y) := by
    have t := (R.joint.tendsto (y,x)).comp ((Mixed.start arrive).prodMk_nhds src)
    simpa only [Function.comp_def,Function.uncurry_apply_pair,R.shift,R.comm y x,R.zero] using! t
  refine ⟨by simpa only [right] using! finish dst,?_⟩
  let c (n : ℕ) (t : ℝ) := obs P x (γ n t)
  let d (n : ℕ) (t : ℝ) := obs P x (S^[j n] (γ n t))
  let T (n : ℕ) (t : ℝ) := (B (d n t)).comp (dual B (c n t))
  have inv : AnalyticAt ℝ Ring.inverse (B (obs P x x)) := by
    rw [obs_zero,a.base]; exact analyticAt_inverse (𝕜 := ℝ) (1 : Matrix5ˣ)
  have cp : Continuous (fun b : Matrix5 × Matrix5 => b.1.comp b.2) :=
    continuous_fst.clm_comp continuous_snd
  have bound : Tendsto (fun q : ℕ × ℝ => (1:ℝ) • T q.1 q.2) strip (𝓝 (B (obs P x y))) := by
    have t := (cp.tendsto _).comp
      (((a.field y hy).continuousAt.tendsto.comp (((obs_cont P x).tendsto _).comp dst)).prodMk_nhds
        ((inv.comp (a.field x a.start)).continuousAt.tendsto.comp
          (((obs_cont P x).tendsto _).comp src)))
    simpa only [T,dual,one_smul,Function.comp_apply,obs_zero,a.base,Ring.inverse_one,
      ContinuousLinearMap.comp_id] using! t
  have diff : ∀ᶠ q in strip,
      HasDerivWithinAt (c q.1) (P (w q.1 q.2)) (Icc 0 1) q.2 ∧
      HasDerivWithinAt (d q.1) (T q.1 q.2 (P (w q.1 q.2))) (Icc 0 1) q.2 ∧
      ‖s q.1 • P (w q.1 q.2)‖ ≤ C := by
    filter_upwards [der,src.eventually (a.opened.mem_nhds a.start),
      dst.eventually (a.opened.mem_nhds hy)] with q hq e f
    have dc : HasDerivWithinAt (c q.1) (P (w q.1 q.2)) (Icc 0 1) q.2 :=
      P.hasFDerivAt.comp_hasDerivWithinAt _ (hq.1.sub_const x.val)
    refine ⟨dc,?_,hq.2⟩
    have cont : ContinuousWithinAt (γ q.1) (Icc 0 1) q.2 :=
      tendsto_subtype_rng.mpr hq.1.continuousWithinAt
    unfold T c d
    rw [ContinuousLinearMap.comp_apply,← a.transfer m R.orbit _ e f]
    apply ((a.analytic m _ e).differentiableAt.hasFDerivAt.comp_hasDerivWithinAt q.2 dc
      ).congr_of_eventuallyEq _ (a.value m _ e).symm
    filter_upwards [cont.eventually (a.opened.mem_nhds e)] with t ht
    exact (a.value m _ ht).symm
  have result := (finish (integrate (scale := s) (w := fun n t => P (w n t))
    (μ := fun _ => 1) hc diff bound)).add (((B (obs P x y)).continuous.tendsto _).comp l)
  simpa only [Function.comp_def,one_smul,d,c,left,right,sub_add_cancel,zero_add] using! result

omit a m links hl in
private theorem target (z : ℕ → M) (s : ℕ → ℝ) (y : M) (P : Rows5) :
    ∃ j : ℕ → ℕ, Tendsto (fun n => S^[j n] (z n)) atTop (𝓝 y) ∧
      Tendsto (fun n => s n • (obs P x (S^[j n] (z n)) - obs P x y)) atTop (𝓝 0) := by
  let r (n : ℕ) := 1/((n:ℝ)+1)
  have hit (n : ℕ) : ∃ j : ℕ, dist (S^[j] (z n)) y < r n ∧
      dist (s n • (obs P x (S^[j] (z n)) - obs P x y)) 0 < r n := by
    have pos : 0 < r n := by unfold r; positivity
    have t := (tendsto_const_nhds (x := s n)).smul
      (((obs_cont P x).tendsto y).sub (tendsto_const_nhds (x := obs P x y)))
    rw [sub_self,smul_zero] at t
    exact (denseFrom R (z n)).mem_nhds
      ((eventually_mem_set.mpr (ball_mem_nhds _ pos)).and (t.eventually (ball_mem_nhds _ pos)))
  choose j hj using hit
  exact ⟨j,tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun n => (hj n).1.le) tendsto_one_div_add_atTop_nhds_zero_nat),
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (hj n).2.le) tendsto_one_div_add_atTop_nhds_zero_nat)⟩

theorem both (hy : y ∈ V) (b : Fin 5) : Both (obs P x) y (B (obs P x y) (axis b)) ∧
    Both (obs P x) y (-(B (obs P x y) (axis b))) := by
  obtain ⟨i,s,pos,near,lim⟩ := a.axes b
  constructor
  · obtain ⟨j,t,small⟩ := target R (fun _ => x) s y P
    obtain ⟨arrive,shift⟩ := a.send m R links hl hy near lim t
    exact ⟨_,s,pos,arrive,by simpa only [smul_sub,sub_add_sub_cancel,add_zero] using! shift.add small⟩
  obtain ⟨j,t,small⟩ := target R (fun n => S^[i n] x) s y P
  have arrive : Tendsto (fun n => S^[j n] x) atTop (𝓝 y) := by
    let _ := R.group
    let _ := R.topological
    have l := t.sub near
    rw [show y - x = y from sub_zero y] at l
    refine l.congr' (Eventually.of_forall fun n => ?_)
    rw [← R.shift (j n)]
    exact add_sub_cancel_right _ _
  have shift := (a.send m R links hl hy near lim arrive).2
  exact ⟨_,s,pos,arrive,by
    simpa only [smul_sub,sub_sub_sub_cancel_left,zero_sub] using! small.sub shift⟩

theorem landing [CompactSpace M] : ∃ K, Landing x K (observe P x) :=
  landing_of_frame a.cut R ((eventually_mem_set.mpr
    (a.opened.mem_nhds a.start)).mono fun _ hy =>
      ⟨_,a.unit _ hy,a.both m R links hl hy⟩)

omit links hl in
theorem shifts {K : Five → M} (l : Landing x K (observe P x)) : ∃ i, ShiftTest S x P B i := by
  choose i ray using l.rays R
  have hol := a.field _ a.start
  rw [obs_zero] at hol
  refine ⟨i,a.cut,hol,a.base,fun u => (ray u).1,?_⟩
  filter_upwards [a.opened.mem_nhds a.start] with y hy
  rintro j rfl u
  simpa only [← Function.iterate_add_apply,add_comm j] using!
    a.push m j hy (ray u).1 (ray u).2

end ThreeBody.ReturnRows.Frame
