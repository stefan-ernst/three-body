module

public import ThreeBody.PredictionLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-73. A common domain for all nearby recenterings of one germ.
Both sides of the coordinate change are shifted, preserving the rows. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc Filter Topology Set Metric
open Chart (CZ)

structure Panel (m : Body → ℚ) (G : Slide → Z) (read : Reader) (r : ℝ)
    (D : Frame → CZ) (P : CZ → Frame) : Prop where
  chart : ∀ z, ‖z‖ ≤ 2*r → AnalyticAt ℂ D z ∧ ‖D z - Chart.embed (G 0)‖ ≤ 1 ∧ P (D z) = z
  inverse : ∀ x, ‖x - Chart.embed (G 0)‖ ≤ 2*r →
    AnalyticAt ℂ P x ∧ ‖P x‖ ≤ 1 ∧ D (P x) = x
  ground : ∀ᶠ y in 𝓝 (0:Slide), D (layer (Chart.embed y)) = Chart.embed (G y)
  cal : ∀ᶠ z in 𝓝 (G 0), (P (Chart.embed z)).2.2 = Chart.embed (bias z)
  row : ∀ᶠ y in 𝓝 (0:Slide), ∀ u : Z,
    (fderiv ℂ P (Chart.embed (G y)) (launchD (G y) u)).2.1 = Chart.embed (read (stamp m G y u))

def Covered (m : Body → ℚ) (read : Reader) (r : ℝ) (G : Slide → Z) :=
  ∃ D P, Panel m G read r D P

variable {m : Body → ℚ} {G : Slide → Z} {read : Reader} {D : Frame → CZ} {P : CZ → Frame}

theorem Covered.shrink {r r' : ℝ} (h : Covered m read r G) (le : r' ≤ r) :
    Covered m read r' G := by
  obtain ⟨D,P,a⟩ := h
  exact ⟨D,P,fun z hz => a.chart z (by linarith),fun x hx => a.inverse x (by linarith),
    a.ground,a.cal,a.row⟩

private theorem slide_add (x y : Slide) :
    layer (Chart.embed (x+y)) = layer (Chart.embed x) + layer (Chart.embed y) := by
  rw [← map_add]
  congr 1
  funext i; simp

theorem LocalCoordinates.recenterOn (l : LocalCoordinates m G read D P)
    (cont : ContinuousAt G 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ V ∈ 𝓝 (0:Slide), ∀ᶠ a in 𝓝 (0:Slide),
      ∃ D' P', Panel m (fun y => G (a+y)) read r D' P' ∧
        ∀ v ∈ V, (P' (Chart.embed (G v))).2 = 0 := by
  let x := Chart.embed (G 0)
  have start : D 0 = x := by simpa only [l.zero] using l.right.self_of_nhds
  have d : ∀ᶠ z in 𝓝 (0:Frame), AnalyticAt ℂ D z ∧ ‖D z - x‖ ≤ 1/2 ∧ P (D z) = z := by
    have near := l.chart.continuousAt.eventually (closedBall_mem_nhds _ (by norm_num : (0:ℝ)<1/2))
    rw [start] at near
    filter_upwards [l.chart.eventually_analyticAt,near,l.left] with z hz n e
    exact ⟨hz,mem_closedBall_iff_norm.mp n,e⟩
  have p : ∀ᶠ u in 𝓝 x, AnalyticAt ℂ P u ∧ ‖P u‖ ≤ 1/2 ∧ D (P u) = u := by
    have near := l.inverse.continuousAt.eventually (closedBall_mem_nhds _ (by norm_num : (0:ℝ)<1/2))
    rw [l.zero] at near
    filter_upwards [l.inverse.eventually_analyticAt,near,l.right] with u hu n e
    exact ⟨hu,mem_closedBall_zero_iff.mp n,e⟩
  obtain ⟨δ,hδ,hd⟩ := nhds_basis_closedBall.mem_iff.mp d
  obtain ⟨ε,hε,hp⟩ := nhds_basis_closedBall.mem_iff.mp p
  let r := min δ ε / 4
  have low : 2*r ≤ δ/2 := by unfold r; linarith [min_le_left δ ε]
  have high : 2*r ≤ ε/2 := by unfold r; linarith [min_le_right δ ε]
  have cg : ContinuousAt (fun a => Chart.embed (G a)) 0 :=
    embedL.continuous.continuousAt.comp cont
  have flat : ∀ᶠ v in 𝓝 (0:Slide), P (Chart.embed (G v)) = layer (Chart.embed v) := by
    filter_upwards [l.ground,slide_near.eventually l.left] with v hv eq
    exact (congrArg P hv.symm).trans eq
  refine ⟨r,by unfold r; positivity,{v | P (Chart.embed (G v)) = layer (Chart.embed v)},flat,?_⟩
  filter_upwards [slide_near.eventually (closedBall_mem_nhds _ (by positivity :
      (0:ℝ) < min (δ/2) (1/2))),cg.eventually (closedBall_mem_nhds _ (by positivity :
      (0:ℝ) < min (ε/2) (1/2))),l.ground.eventually_nhds,l.row.eventually_nhds,
      cont.eventually l.cal.eventually_nhds] with a ha hb ground row cal
  let b := layer (Chart.embed a)
  have ba : ‖b‖ ≤ δ/2 ∧ ‖b‖ ≤ 1/2 := le_min_iff.mp (mem_closedBall_zero_iff.mp ha)
  have bx : ‖Chart.embed (G a) - x‖ ≤ ε/2 ∧ ‖Chart.embed (G a) - x‖ ≤ 1/2 :=
    le_min_iff.mp (mem_closedBall_iff_norm.mp hb)
  have shift : Tendsto (fun y => a+y) (𝓝 0) (𝓝 a) := by
    simpa using (show Continuous (fun y => a+y) by fun_prop).tendsto 0
  refine ⟨fun z => D (b+z),fun u => P u-b,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro z hz
    have mem : b+z ∈ closedBall 0 δ := mem_closedBall_zero_iff.mpr
      ((norm_add_le ..).trans (by linarith [ba.1]))
    obtain ⟨h,n,e⟩ := hd mem
    rw [add_zero,e,add_sub_cancel_left]
    refine ⟨h.comp (f := fun v => b+v) (by fun_prop),?_,rfl⟩
    exact (norm_sub_le_norm_sub_add_norm_sub _ x _).trans
      (by rw [norm_sub_rev x]; linarith [bx.2])
  · intro u hu
    rw [add_zero] at hu
    have mem : u ∈ closedBall x ε := mem_closedBall_iff_norm.mpr
      ((norm_sub_le_norm_sub_add_norm_sub _ (Chart.embed (G a)) _).trans (by linarith [bx.1]))
    obtain ⟨h,n,e⟩ := hp mem
    exact ⟨h.sub analyticAt_const,(norm_sub_le ..).trans (by linarith [ba.2]),
      by rw [add_sub_cancel,e]⟩
  · filter_upwards [shift.eventually ground] with y h
    rw [slide_add] at h
    exact h
  · rw [add_zero]
    filter_upwards [cal] with u hu
    change (P (Chart.embed u)).2.2 - (0:Offset) = _
    rw [sub_zero,hu]
  · filter_upwards [shift.eventually row] with y h
    intro u
    rw [fderiv_sub_const]
    change (fderiv ℂ P _ _).2.1 = _
    simp only [stamp,fderiv_comp_add_left]
    exact h u
  · intro v hv
    change P (Chart.embed (G v)) = layer (Chart.embed v) at hv
    change (P (Chart.embed (G v)) - b).2 = 0
    rw [hv]
    exact sub_self (0:Middle × Offset)

theorem LocalCoordinates.recenter (l : LocalCoordinates m G read D P)
    (cont : ContinuousAt G 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in 𝓝 (0:Slide), Covered m read r (fun y => G (a+y)) := by
  obtain ⟨r,hr,_,_,near⟩ := l.recenterOn cont
  refine ⟨r,hr,?_⟩
  filter_upwards [near] with a h
  obtain ⟨D',P',panel,_⟩ := h
  exact ⟨D',P',panel⟩

end ThreeBody.PredictionTarget
