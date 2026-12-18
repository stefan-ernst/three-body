module

public import ThreeBody.ReturnCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-98. Choose uniformly small representatives of the real sheet values
even before knowing that the tangents have constant rank. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget BlockArc BlockLearn Filter Metric Topology Set

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {k : ℕ}
  {G H : M → Slide → Z} {r ε : ℝ}

structure Shifts (S : M → M) (G H : M → Slide → Z) (r ε : ℝ) : Prop where
  pos : 0 < r
  same : ∀ y, H y =ᶠ[𝓝 0] G y
  hol : ∀ y, AnalyticOnNhd ℝ (H y) (ball 0 r)
  close : ∀ y : M, ∀ a ∈ ball 0 r, dist (H y a) y.val < ε
  follow : ∀ y z : M, ∀ a ∈ ball 0 r, H y a = z.val →
    ∀ n : ℕ, H (S^[n] y) a = (S^[n] z).val

private theorem analyticStep (safe : Cell.Safe p h (2^k+1)) {z : Z} (bd : ‖z‖ ≤ 2^k) :
    AnalyticAt ℝ (realStep p h) z := by
  have hol : AnalyticAt ℂ (complexStep p h) (embedL z) :=
    step_analytic safe (by change ‖Chart.embed z‖+1 ≤ _; rw [Chart.norm_embed]; linarith)
  have a := (hol.restrictScalars (𝕜 := ℝ)).comp (embedL.analyticAt z)
  refine analyticAt_pi_iff.mpr fun i => ?_
  have c := (Complex.reCLM.analyticAt _).comp (analyticAt_pi_iff.mp a i)
  have eq (x : Z) : embedL x = Chart.embed x := rfl
  simpa [Function.comp_def,eq,step_real] using c

namespace Pattern
variable (t : Pattern p h S k G)
include t

theorem shifts [CompactSpace M] (safe : Cell.Safe p h (2^k+1)) (he : 0 < ε) :
    ∃ H r, Shifts S G H r ε := by
  let δ := min ε ((2:ℝ)^k/2)
  have hd : 0 < δ := by unfold δ; positivity
  let Q (r : ℝ) (y : M) := ∃ g : Slide → Z, g =ᶠ[𝓝 0] G y ∧
    AnalyticOnNhd ℝ g (ball 0 r) ∧ ∀ a ∈ ball 0 r, dist (g a) y.val < δ
  have near (y : M) : ∃ r : ℝ, 0 < r ∧ ∀ᶠ z in 𝓝 y, Q r z := by
    have hol := t.hol y
    have small := hol.continuousAt.eventually (ball_mem_nhds _ (half_pos hd))
    obtain ⟨b,hb,sub⟩ := Metric.mem_nhds_iff.mp (hol.eventually_analyticAt.and small)
    refine ⟨b/2,half_pos hb,?_⟩
    filter_upwards [t.overlap y _ (ball_mem_nhds 0 (half_pos hb))] with z hz
    obtain ⟨a,ha,same⟩ := hz
    have mem (u : Slide) (hu : u ∈ ball 0 (b/2)) : a+u ∈ ball 0 b :=
      mem_ball_zero_iff.mpr ((norm_add_le ..).trans_lt
        (by linarith [mem_ball_zero_iff.mp ha,mem_ball_zero_iff.mp hu]))
    have eq : z.val = G y a := by simpa [t.center] using same.eq_of_nhds
    refine ⟨fun u => G y (a+u),same.symm,fun u hu =>
      (sub (mem u hu)).1.comp (f := fun w => a+w) (analyticAt_const.add analyticAt_id),?_⟩
    intro u hu
    rw [eq]
    apply (dist_triangle _ (G y 0) _).trans_lt
    rw [dist_comm (G y 0)]
    linarith [mem_ball.mp (sub (mem u hu)).2,
      mem_ball.mp (sub (ball_subset_ball (by linarith : b/2 ≤ b) ha)).2]
  have shrink {r s : ℝ} {y : M} (q : Q r y) (le : s ≤ r) : Q s y := by
    obtain ⟨g,same,hol,small⟩ := q
    exact ⟨g,same,hol.mono (ball_subset_ball le),fun _ hu => small _ (ball_subset_ball le hu)⟩
  obtain ⟨r,hr,all⟩ := commonRadius Q shrink near
  unfold Q at all
  choose H prop using all
  have law (y : M) : EqOn (realStep p h ∘ H y) (H (S y)) (ball 0 r) := by
    have hol : AnalyticOnNhd ℝ (realStep p h ∘ H y) (ball 0 r) := by
      intro a ha
      have small := ((prop y).2.2 _ ha).trans_le (min_le_right ..)
      rw [dist_eq_norm] at small
      exact (analyticStep safe (by linarith [norm_le_norm_sub_add (H y a) y.val,t.inside y] :
        ‖H y a‖ ≤ 2^k)).comp ((prop y).2.1 a ha)
    apply hol.eqOn_of_preconnected_of_eventuallyEq (prop (S y)).2.1
      (convex_ball _ _).isPreconnected (mem_ball_self hr)
    filter_upwards [(prop y).1,(prop (S y)).1,t.graph y,t.move y] with u a b fix step
    rw [Function.comp_apply,graphStep,Function.comp_apply,fix] at step
    rw [Function.comp_apply,a,b,step]
  refine ⟨H,r,hr,fun y => (prop y).1,fun y => (prop y).2.1,
    fun y a ha => ((prop y).2.2 a ha).trans_le (min_le_left ..),?_⟩
  intro y z a ha eq n
  induction n with
  | zero => exact eq
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' S n z,
      ← law (S^[n] y) ha,Function.comp_apply,ih,t.step]

theorem stable [CompactSpace M] (safe : Cell.Safe p h (2^k+1)) (y : M) (he : 0 < ε) :
    ∀ᶠ z in 𝓝 y, ∀ n : ℕ, dist (S^[n] z) (S^[n] y) < ε := by
  obtain ⟨H,r,b⟩ := t.shifts safe he
  filter_upwards [t.overlap y _ (inter_mem (ball_mem_nhds 0 b.pos) (b.same y))] with z hz
  obtain ⟨a,⟨ha,eq⟩,same⟩ := hz
  have e : H y a = z.val := eq.trans (by simpa [t.center] using same.eq_of_nhds.symm)
  intro n
  rw [Subtype.dist_eq,← b.follow y z a ha e n]
  exact b.close _ a ha

end Pattern

theorem Shifts.continuous (b : Shifts S G H r ε) (overlap : Overlap G)
    {a : Slide} (ha : a ∈ ball 0 (r/2)) : Continuous (fun z => H z a) := by
  have hr := half_pos b.pos
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have translate : Tendsto (fun u => u+a) (𝓝 0) (𝓝 a) := by
    simpa using (show Continuous (fun u => u+a) by fun_prop).tendsto 0
  have cont := (b.hol y a (ball_subset_ball (by linarith : r/2 ≤ r) ha)).continuousAt
  refine tendsto_def.mpr fun V hv => ?_
  have good := (cont.tendsto.comp translate).eventually hv
  filter_upwards [overlap y _ (inter_mem (ball_mem_nhds 0 hr)
    (inter_mem good (b.same y).eventuallyEq_nhds))] with z hz
  obtain ⟨u,⟨hu,mem,eq⟩,same⟩ := hz
  have shifted : AnalyticOnNhd ℝ (fun v => H y (u+v)) (ball 0 (r/2)) := by
    intro v hv
    have room : u+v ∈ ball 0 r := mem_ball_zero_iff.mpr ((norm_add_le ..).trans_lt
      (by linarith [mem_ball_zero_iff.mp hu,mem_ball_zero_iff.mp hv]))
    exact (b.hol y _ room).comp (f := fun w => u+w) (analyticAt_const.add analyticAt_id)
  have move : Tendsto (fun v => u+v) (𝓝 0) (𝓝 u) := by
    simpa using (show Continuous (fun v => u+v) by fun_prop).tendsto 0
  have hol := (b.hol z).mono (ball_subset_ball (by linarith : r/2 ≤ r))
  have matchAt := hol.eqOn_of_preconnected_of_eventuallyEq
    shifted (convex_ball _ _).isPreconnected (mem_ball_self hr)
    ((b.same z).trans (same.trans (move.eventually eq.symm))) ha
  change H z a ∈ V
  rw [matchAt]
  exact mem

end ThreeBody.ReturnRows
