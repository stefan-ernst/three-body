module

public import ThreeBody.PredictionSlice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-73. Compose a local coordinate map and its inverse with the
actual signed cell. A common radius follows from compactness of the
state box, not from uniform continuity in the unbounded angle label. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Filter Metric Topology
open Chart (CZ)

def base (μ : ℚ) (K : Five → Relative) (t : Five) := Chart.embed (reference μ (K t))

def transition (μ : ℚ) (w : Five) (D : Five → Frame → CZ) (P : Five → CZ → Frame)
    (h : ℚ) (t : Five) := P (t+(h:ℝ) • w) ∘ complexStep (masses μ) h ∘ D t

/-- The inverse is required only as a germ of fixed size. The two
unit bounds lose nothing since the radius is free to shrink. -/
structure Atlas (μ : ℚ) (K : Five → Relative) (J : CTrack →L[ℂ] Sliding)
    (D : Five → Frame → CZ) (P : Five → CZ → Frame) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  real : ∀ t, ∀ᶠ y in 𝓝 (0:Five), D t (layer (J (Chart.embed y))) = base μ K (t+y)
  chart : ∀ t, AnalyticOnNhd ℂ (D t) (closedBall 0 (2*ρ))
  small : ∀ t x, ‖x‖ ≤ 2*ρ → ‖D t x - base μ K t‖ ≤ 1
  inverse : ∀ t, AnalyticOnNhd ℂ (P t) (closedBall (base μ K t) (2*ρ))
  cap : ∀ t y, ‖y-base μ K t‖ ≤ 2*ρ → ‖P t y‖ ≤ 1
  left : ∀ t x, ‖x‖ ≤ ρ → P t (D t x) = x
  right : ∀ t y, ‖y-base μ K t‖ ≤ ρ → D t (P t y) = y

theorem local_lip {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {f : E → G} {ρ : ℝ} {b x y : E} (hp : 0 < ρ)
    (hol : AnalyticOnNhd ℂ f (closedBall b (2*ρ)))
    (bd : ∀ z ∈ closedBall b (2*ρ), ‖f z‖ ≤ 1)
    (hx : ‖x-b‖ ≤ ρ) (hy : ‖y-b‖ ≤ ρ) : ‖f x - f y‖ ≤ ρ⁻¹ * ‖x-y‖ := by
  have sub : closedBall b ρ ⊆ closedBall b (2*ρ) := closedBall_subset_closedBall (by linarith)
  apply (convex_closedBall b ρ).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hol z (sub hz)).differentiableAt) _
    (mem_closedBall_iff_norm.mpr hy) (mem_closedBall_iff_norm.mpr hx)
  intro z hz
  have inc : closedBall z ρ ⊆ closedBall b (2*ρ) :=
    closedBall_subset_closedBall' (by linarith [mem_closedBall.mp hz])
  simpa only [norm_iteratedFDeriv_one,pow_one,one_mul] using
    Chart.derivative_bound zero_le_one hp 1 (by simp : (1:ℕ)*ρ ≤ ρ)
      (hol.mono inc) (fun u hu => bd u (inc hu))

namespace Atlas
variable {μ : ℚ} {K : Five → Relative} {w : Five} {J : CTrack →L[ℂ] Sliding}
    {D : Five → Frame → CZ} {P : Five → CZ → Frame} {ρ : ℝ}
    (a : Atlas μ K J D P ρ)
include a

theorem origin (t : Five) : D t 0 = base μ K t := by
  have zero : Chart.embed (0:Five) = 0 := by funext i; simp
  simpa only [zero,map_zero,add_zero] using (a.real t).self_of_nhds

theorem lip (t : Five) {x y : Frame} (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) :
    ‖D t x - D t y‖ ≤ ρ⁻¹ * ‖x-y‖ := by
  have hol : AnalyticOnNhd ℂ (fun z => D t z - base μ K t) (closedBall 0 (2*ρ)) :=
    fun z hz => (a.chart _ _ hz).sub analyticAt_const
  simpa using local_lip a.pos hol (fun z hz => a.small _ _ (by simpa using hz))
    (x := x) (y := y) (by simpa) (by simpa)

theorem near (t : Five) {x : Frame} (hx : ‖x‖ ≤ ρ) :
    ‖D t x - base μ K t‖ ≤ ρ⁻¹ * ‖x‖ := by
  simpa [a.origin] using a.lip t hx (y := 0) (by simpa using a.pos.le)

theorem center {k : ℕ} {F : Five → CTrack → CZ} {r : ℝ}
    (s : Strip (angles μ k K) r F) :
    ∀ᶠ v in 𝓝 (0:CTrack), ∀ t, D t (layer (J v)) = centerAt k F v t := by
  have hr := a.pos
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp ((J.continuous.tendsto 0).eventually
    (show ∀ᶠ u in 𝓝 (J 0), ‖u‖ ≤ 2*ρ by
      rw [map_zero]
      filter_upwards [closedBall_mem_nhds (0:Sliding) (by positivity : 0 < 2*ρ)] with x hx
      exact mem_closedBall_zero_iff.mp hx))
  have hp := lt_min hδ s.pos
  filter_upwards [ball_mem_nhds (0:CTrack) hp] with v hv
  intro t
  have hol : AnalyticOnNhd ℂ (fun u => D t (layer (J u))) (ball 0 (min δ r)) := by
    intro u hu
    have small : ‖J u‖ ≤ 2*ρ := sub (ball_subset_ball (min_le_left ..) hu)
    exact (a.chart t (layer (J u)) (by simpa)).comp (f := layer ∘ J)
      ((layer.analyticAt _).comp (J.analyticAt u))
  have hol' : AnalyticOnNhd ℂ (fun u => centerAt k F u t) (ball 0 (min δ r)) :=
    fun u hu => (show AnalyticAt ℂ (fun _ : CTrack => (2:ℂ)^k) u from analyticAt_const).smul
      (s.hol t u (ball_subset_ball (min_le_right ..) hu))
  refine phase_identity hp hol hol' ?_ hv
  filter_upwards [a.real t,s.real t] with y hd hf
  rw [hd,centerAt,hf]
  funext j
  simp [base,angles,scaled]
  field_simp

theorem step {h : ℚ} {k : ℕ} (hk : 2 ≤ k) (turn : Turns μ K w)
    (safe : Cell.Safe (masses μ) h (2^k+1)) (bd : ∀ t, ‖base μ K t‖ ≤ 2^k*(3/4:ℝ))
    (real : ∀ t, RealFlag (transition μ w D P h t)) :
    ∃ r > (0:ℝ), ∀ t, Flag (transition μ w D P h t) r 1 ∧
      ∀ x : Frame, ‖x‖ ≤ r →
        complexStep (masses μ) h (D t x) = D (t+(h:ℝ) • w) (transition μ w D P h t x) := by
  let S := complexStep (masses μ) h
  have hol : AnalyticOnNhd ℂ S (closedBall 0 (2^k)) :=
    fun x hx => step_analytic safe (add_le_add_left (mem_closedBall_zero_iff.mp hx) _)
  have hp := a.pos
  obtain ⟨δ,hδ,close⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous hol.continuousOn) ρ hp
  let r := min ρ (δ*ρ) / 2
  have hr : 0 < r := by unfold r; positivity
  have big : (2:ℝ)^2 ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
  have inside (t) : base μ K t ∈ closedBall 0 (2^k) :=
    mem_closedBall_zero_iff.mpr (by linarith [bd t])
  have move (t) : S (base μ K t) = base μ K (t+(h:ℝ) • w) := by
    have cap (u) : ‖reference μ (K u)‖ ≤ 2^k := by
      simpa [base] using mem_closedBall_zero_iff.mp (inside u)
    have eq := sample_orbit safe (turn t) (fun _ => cap _) 1
    simp only [Nat.cast_one,one_mul,zero_smul,add_zero] at eq
    exact (step_real _).trans (congrArg Chart.embed eq)
  have room : 2*r ≤ ρ := by unfold r; linarith [min_le_left ρ (δ*ρ)]
  have inc (t) (x : Frame) (hx : ‖x‖ ≤ 2*r) :
      D t x ∈ closedBall 0 (2^k) ∧ ‖S (D t x) - base μ K (t+(h:ℝ) • w)‖ ≤ ρ := by
    have small : D t x ∈ closedBall 0 (2^k) := by
      rw [mem_closedBall_zero_iff]
      linarith [norm_le_norm_sub_add (D t x) (base μ K t),bd t,a.small t x (by linarith)]
    refine ⟨small,?_⟩
    rw [← move,← dist_eq_norm]
    apply close _ small _ (inside t)
    rw [dist_eq_norm]
    exact (a.near t (hx.trans room)).trans ((inv_mul_le_iff₀ hp).mpr
      (by unfold r at hx; linarith [min_le_right ρ (δ*ρ)]))
  refine ⟨r,hr,fun t => ⟨(real t).extend hr le_rfl ?_ ?_,?_⟩⟩
  · intro x hx
    have hD := a.chart t x (mem_closedBall_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hx).trans (by linarith)))
    obtain ⟨small,near⟩ := inc t x (mem_closedBall_zero_iff.mp hx)
    exact (a.inverse (t+(h:ℝ) • w) (S (D t x)) (mem_closedBall_iff_norm.mpr
      (by linarith))).comp (f := S ∘ D t) ((hol _ small).comp hD)
  · intro x hx
    exact a.cap _ _ ((inc t x (mem_closedBall_zero_iff.mp hx)).2.trans (by linarith))
  · intro x hx
    exact (a.right _ _ (inc t x (by linarith)).2).symm

end Atlas
end ThreeBody.PredictionTarget
