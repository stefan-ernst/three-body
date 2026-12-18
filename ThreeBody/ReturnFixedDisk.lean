module

public import ThreeBody.ReturnContinuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-98. One step at coarse tolerance, then return to fine
tolerance by the continued derivative bound. No paths in M. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open BlockArc PredictionTarget Filter Topology Metric Set Series
open Chart (CZ)

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {x : M} {k : ℕ}
  {P : Rows5} {B : Five → Matrix5} {G : Five → Z} {V : Set M} {g : CTrack → CZ}
  (a : Frame p h S x P B G V) (m : Mesh p h S k)

namespace Frame
include m

theorem sustain {r : ℝ} (hr : 0 < r) (control : ∀ z, Control p h S x g r z)
    (hol : AnalyticAt ℂ g 0) (zero : g 0 = Chart.embed x.val) :
    ∃ s : ℝ, 0 < s ∧ ∀ j : ℕ, AnalyticOnNhd ℂ (image p h g j) (ball 0 s) ∧
      ∀ w ∈ ball 0 s, ‖image p h g j w‖ ≤ 2^k := by
  have step : AnalyticOnNhd ℂ (complexStep p h) (closedBall 0 (2^k)) :=
    fun _ hw => step_analytic m.safe (add_le_add_left (mem_closedBall_zero_iff.mp hw) _)
  obtain ⟨δ,hδ,move⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous step.continuousOn) (r/2)
      (half_pos hr)
  let ε := min δ ((2:ℝ)^k/2)
  have he : 0 < ε := by unfold ε; positivity
  have stay (y : M) (w : CZ) (hw : dist w (Chart.embed y.val) < ε) :
      w ∈ closedBall 0 (2^k) := by
    have le := hw.trans_le (min_le_right ..)
    rw [dist_eq_norm] at le
    apply mem_closedBall_zero_iff.mpr
    have hy := m.inside y
    rw [← Chart.norm_embed] at hy
    linarith [norm_le_norm_sub_add w (Chart.embed y.val)]
  obtain ⟨d,hd,sub⟩ := Metric.mem_nhds_iff.mp (hol.eventually_analyticAt.and
    (hol.continuousAt.eventually (ball_mem_nhds _ he)))
  let s := min d (min r (r*ε))
  have hs : 0 < s := by unfold s; positivity
  have small : s ≤ r := (min_le_right ..).trans (min_le_left ..)
  have room : s ≤ r*ε := (min_le_right ..).trans (min_le_right ..)
  have center (j : ℕ) : image p h g j 0 = Chart.embed (S^[j] x).val := by
    simp only [image,Function.comp_apply,zero,iterate_real,m.along]
  have all (j : ℕ) : AnalyticOnNhd ℂ (image p h g j) (ball 0 s) ∧
      ∀ w ∈ ball 0 s, dist (image p h g j w) (Chart.embed (S^[j] x).val) < ε := by
    induction j with
    | zero =>
      have ok := fun w (hw : w ∈ ball (0:CTrack) s) => sub (ball_subset_ball (min_le_left ..) hw)
      exact ⟨fun w hw => (ok w hw).1,fun w hw => by
        rw [← center]; exact mem_ball.mp (ok w hw).2⟩
    | succ j ih =>
      have mem := fun w hw => stay _ _ (ih.2 w hw)
      have next : image p h g (j+1) = complexStep p h ∘ image p h g j := by
        rw [image,image,Function.iterate_succ',Function.comp_assoc]
      have new : AnalyticOnNhd ℂ (image p h g (j+1)) (ball 0 s) := by
        rw [next]
        exact fun w hw => (step _ (mem w hw)).comp (ih.1 w hw)
      have coarse (w) (hw : w ∈ ball (0:CTrack) s) :
          dist (image p h g (j+1) w) (Chart.embed (S^[j+1] x).val) < r := by
        rw [← center,next,Function.comp_apply,Function.comp_apply]
        apply lt_of_le_of_lt _ (half_lt_self hr)
        apply move _ (mem w hw) _ (mem 0 (mem_ball_self hs))
        rw [center]
        exact (ih.2 w hw).le.trans (min_le_left ..)
      have bound := control _ (j+1) rfl s hs small new coarse
      refine ⟨new,fun w hw => ?_⟩
      have le := (convex_ball (0:CTrack) s).norm_image_sub_le_of_norm_fderiv_le
        (fun u hu => (new u hu).differentiableAt)
        (fun u hu => (le_div_iff₀' hr).mpr (bound u hu)) (mem_ball_self hs) hw
      rw [← center,dist_eq_norm]
      apply le.trans_lt
      rw [one_div,inv_mul_lt_iff₀ hr]
      exact (mem_ball_iff_norm.mp hw).trans_le room
  exact ⟨s,hs,fun j => ⟨(all j).1,fun w hw =>
    mem_closedBall_zero_iff.mp (stay _ _ ((all j).2 w hw))⟩⟩

variable [CompactSpace M] (minimal : ∀ y : M, DenseRange (fun j : ℕ => S^[j] y))
include a minimal

theorem width :
    ∃ (g : CTrack → CZ) (s : ℝ), 0 < s ∧
      (∀ᶠ y in 𝓝 x, g (Chart.embed (obs P x y)) = Chart.embed y.val) ∧
      ∀ j : ℕ, AnalyticOnNhd ℂ (image p h g j) (ball 0 s) ∧
        ∀ w ∈ ball 0 s, ‖image p h g j w‖ ≤ 2^k := by
  have back := a.back _ a.start
  rw [obs_zero] at back
  obtain ⟨g,hol,real⟩ := extend_real back
  have t := (obs_cont P x).tendsto x
  rw [obs_zero] at t
  have eq : ∀ᶠ y in 𝓝 x, g (Chart.embed (obs P x y)) = Chart.embed y.val := by
    filter_upwards [t.eventually real,a.opened.mem_nhds a.start] with y hy h
    rw [hy,a.read _ h]
  have zero := eq.self_of_nhds
  rw [obs_zero] at zero
  change AnalyticAt ℂ g (Series.slice 0) at hol
  change g (Series.slice 0) = _ at zero
  rw [map_zero] at hol zero
  obtain ⟨r,hr,bound⟩ := a.control m real minimal
  obtain ⟨s,hs,all⟩ := sustain m hr bound hol zero
  exact ⟨g,s,hs,eq,all⟩

theorem windows : ∃ s : ℝ, 0 < s ∧ Windows S x (s⁻¹ • P) := by
  obtain ⟨g,d,hd,eq,all⟩ := a.width m minimal
  let s := d/2
  have hs := half_pos hd
  let T : CTrack → CTrack := fun w => (s:ℂ) • w
  have good (w) (hw : w ∈ closedBall (0:CTrack) 1) : T w ∈ ball (0:CTrack) d := by
    rw [mem_ball_zero_iff]
    unfold T
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    exact (mul_le_of_le_one_right hs.le (mem_closedBall_zero_iff.mp hw)).trans_lt (half_lt_self hd)
  refine ⟨s,hs,_,(2:ℝ)^k,eq,by positivity,fun l j => ⟨image p h g j ∘ T,
    fun w hw => ((all j).1 _ (good w hw)).comp (f := T) (by unfold T; fun_prop),
    fun w hw => (all j).2 _ (good w hw),?_⟩⟩
  intro i _ hi
  let y := S^[i] x
  have cancel : T (Chart.embed (obs (s⁻¹ • P) x y)) = Chart.embed (obs P x y) := by
    change (s:ℂ) • Series.slice (s⁻¹ • obs P x y) = Series.slice (obs P x y)
    rw [Complex.coe_smul,← map_smul,smul_inv_smul₀ hs.ne']
  change g (Chart.embed (obs P x y)) = Chart.embed y.val at hi
  change dist (part (image p h g j (T (Chart.embed (obs (s⁻¹ • P) x y))))) (S^[j] y).val ≤ _
  rw [cancel,image,Function.comp_apply,hi,iterate_real,m.along]
  have part_real (z : Z) : part (Chart.embed z) = z := by funext b; exact Complex.ofReal_re _
  rw [part_real,dist_self]
  positivity

end Frame
end ThreeBody.ReturnRows
