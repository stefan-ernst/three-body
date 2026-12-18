module

public import ThreeBody.PredictionIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-73. Uniform phase germs on the entire real cover. No
representative is required to be periodic off its own ball. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open Set Metric Filter Topology
open Chart (CZ)

theorem embed_add (x y : Five) : Chart.embed (x+y) = Chart.embed x + Chart.embed y := by
  funext j
  simp

theorem embed_cont : Continuous (Chart.embed : Five → CTrack) :=
  continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)

structure Strip (g : Five → BlockArc.Z) (r : ℝ) (F : Five → CTrack → CZ) : Prop where
  pos : 0 < r
  hol : ∀ θ, AnalyticOnNhd ℂ (F θ) (ball 0 r)
  cap : ∀ θ, ∀ v ∈ ball 0 r, ‖F θ v‖ ≤ 3/4
  real : ∀ θ, ∀ᶠ y in 𝓝 (0:Five), F θ (Chart.embed y) = Chart.embed (g (θ+y))

theorem PeriodicImage.strip {g : Five → BlockArc.Z} (a : PeriodicImage g)
    (small : ∀ t, ‖g t‖ ≤ 1/2) : ∃ r F, Strip g r F := by
  have loc (t : Five) : ∃ (F : CTrack → CZ) (r : ℝ), 0 < r ∧
      (∀ u ∈ ball (Chart.embed t) r, AnalyticAt ℂ F u ∧ ‖F u‖ ≤ 3/4) ∧
      ∀ v, Chart.embed v ∈ ball (Chart.embed t) r → F (Chart.embed v) = Chart.embed (g v) := by
    obtain ⟨F,hf,eq⟩ := a.extension t
    have lt : ‖F (Chart.embed t)‖ < 3/4 := by
      rw [eq.self_of_nhds,Chart.norm_embed]
      linarith [small t]
    obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp
      (hf.eventually_analyticAt.and (hf.continuousAt.norm.eventually (gt_mem_nhds lt)))
    obtain ⟨s,hs,k⟩ := Metric.mem_nhds_iff.mp eq
    refine ⟨F,min r s,by positivity,fun u hu => ?_,fun v hv => ?_⟩
    · have m := h (ball_subset_ball (min_le_left _ _) hu)
      exact ⟨m.1,le_of_lt m.2⟩
    · apply k
      rw [mem_ball,dist_eq_norm,← Chart.embed_sub,Chart.norm_embed] at hv
      exact mem_ball_iff_norm.mpr (hv.trans_le (min_le_right ..))
  choose f r hr good eq using loc
  have compact := (isCompact_Icc (a := (0:Five)) (b := 1)).image embed_cont
  obtain ⟨δ,hδ,cover⟩ := lebesgue_number_lemma_of_metric
    (c := fun t => ball (Chart.embed t) (r t)) compact (fun _ => isOpen_ball) (by
      rintro _ ⟨x,_,rfl⟩
      exact mem_iUnion.mpr ⟨x,mem_ball_self (hr _)⟩)
  let u := fun (θ : Five) (i : Fin 5) => Int.fract (θ i)
  choose t sub using fun θ => cover (Chart.embed (u θ)) (mem_image_of_mem _
    (show u θ ∈ Icc (0:Five) 1 from ⟨fun _ => Int.fract_nonneg _,fun _ => (Int.fract_lt_one _).le⟩))
  let shift := fun θ (v : CTrack) => Chart.embed (u θ) + v
  have inc (θ) (v) (hv : v ∈ ball 0 δ) : shift θ v ∈ ball (Chart.embed (t θ)) (r (t θ)) := by
    apply sub θ
    simpa [shift,mem_ball,dist_eq_norm] using hv
  refine ⟨δ,fun θ => f (t θ) ∘ shift θ,hδ,fun θ v hv => ?_,
    fun θ v hv => (good _ _ (inc θ v hv)).2,fun θ => ?_⟩
  · exact (good _ _ (inc θ v hv)).1.comp (f := shift θ) (by unfold shift; fun_prop)
  · filter_upwards [ball_mem_nhds (0:Five) hδ] with y hy
    have mem := inc θ (Chart.embed y) (by simpa [mem_ball_zero_iff] using hy)
    change Chart.embed (u θ) + Chart.embed y ∈ _ at mem
    rw [← embed_add] at mem
    have period := a.period (u θ+y) (fun i => ⌊θ i⌋)
    have sh : u θ + y + (fun i => (⌊θ i⌋:ℝ)) = θ+y := by
      rw [add_right_comm]
      exact congrArg (· + y) (funext fun i => Int.fract_add_floor _)
    rw [sh] at period
    simp only [Function.comp_apply,shift,← embed_add,eq _ _ mem,period]

theorem Strip.unique {g : Five → BlockArc.Z} {r : ℝ} {F : Five → CTrack → CZ}
    (s : Strip g r F) {θ : Five} {G : CTrack → CZ} (h : ExtendsPhase g θ G) :
    ∀ᶠ v in 𝓝 (Chart.embed θ), G v = F θ (v - Chart.embed θ) := by
  let T := fun v => Chart.embed θ + v
  have hol : AnalyticAt ℂ (G ∘ T) 0 := by
    have e : AnalyticAt ℂ G (T 0) := by simpa [T] using h.1
    exact e.comp (by unfold T; fun_prop)
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp hol.eventually_analyticAt
  have eq : EqOn (G ∘ T) (F θ) (ball 0 (min δ r)) := by
    apply phase_identity (lt_min hδ s.pos) (fun _ hv => sub (ball_subset_ball (min_le_left ..) hv))
      ((s.hol θ).mono (ball_subset_ball (min_le_right ..)))
    have sh : Tendsto (fun y => θ+y) (𝓝 0) (𝓝 θ) := by
      simpa using (show Continuous (fun y => θ+y) by fun_prop).tendsto 0
    filter_upwards [sh.eventually h.2,s.real θ] with y h1 h2
    exact (congrArg G (embed_add θ y).symm).trans (h1.trans h2.symm)
  filter_upwards [ball_mem_nhds (Chart.embed θ) (lt_min hδ s.pos)] with v hv
  have hv' : v - Chart.embed θ ∈ ball 0 (min δ r) := by
    rwa [mem_ball_zero_iff,← dist_eq_norm]
  simpa only [Function.comp_apply,T,add_sub_cancel] using eq hv'

end ThreeBody.PredictionTarget
