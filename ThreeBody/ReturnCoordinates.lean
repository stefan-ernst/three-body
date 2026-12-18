module

public import ThreeBody.ReturnRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-98. Local coordinates over a forward invariant carrier.
Recover the entire reciprocal row from Newtonian conservation. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget BlockArc BlockLearn Metric Set Filter Topology
open Chart (CZ)

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {s m k : ℕ}
  {D : M → Box s m → CZ} {P : M → CZ → Box s m} {ρ : ℝ}

def cell (p : Body → ℚ) (h : ℚ) (S : M → M) (D : M → Box s m → CZ)
    (P : M → CZ → Box s m) (y : M) := P (S y) ∘ complexStep p h ∘ D y

structure Charts (p : Body → ℚ) (h : ℚ) (S : M → M) (k : ℕ)
    (D : M → Box s m → CZ) (P : M → CZ → Box s m) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  step : ∀ y : M, realStep p h y = (S y).val
  inside : ∀ y : M, ‖(y:Z)‖ ≤ 2^k/2
  nonzero : ∀ y : M, ∀ e, y.val (.inr e) ≠ 0
  origin : ∀ y : M, D y 0 = Chart.embed y.val
  chart : ∀ y, AnalyticOnNhd ℂ (D y) (closedBall 0 (2*ρ))
  small : ∀ y x, ‖x‖ ≤ 2*ρ → ‖D y x - Chart.embed y.val‖ ≤ 1
  inverse : ∀ y, AnalyticOnNhd ℂ (P y) (closedBall (Chart.embed y.val) (2*ρ))
  cap : ∀ y z, ‖z - Chart.embed y.val‖ ≤ 2*ρ → ‖P y z‖ ≤ 1
  left : ∀ y x, ‖x‖ ≤ ρ → P y (D y x) = x
  right : ∀ y z, ‖z - Chart.embed y.val‖ ≤ ρ → D y (P y z) = z
  layer : ∀ y z : M, ‖z.val - y.val‖ ≤ ρ → (P y (Chart.embed z.val)).2 = 0
  calibration : ∀ y : M, ∀ᶠ z in 𝓝 y.val, (P y (Chart.embed z)).2.2 = Chart.embed (bias z)

structure Coordinates (p : Body → ℚ) (h : ℚ) (S : M → M) (k : ℕ)
    (D : M → Box s m → CZ) (P : M → CZ → Box s m) (ρ : ℝ) : Prop
    extends Charts p h S k D P ρ where
  rows : ∀ y, RealRows (cell p h S D P y)

theorem Charts.cal (a : Charts p h S k D P ρ) (t : M) :
    (fun z => (P t z).2.2) =ᶠ[𝓝 (Chart.embed t.val)] bias := by
  have hp := a.pos
  have hol := a.inverse t _ (mem_closedBall_self (by positivity))
  apply ambient_identity (analyticAt_snd.comp (analyticAt_snd.comp hol))
    (bias_hol (by simpa using a.nonzero t))
  filter_upwards [a.calibration t] with z hz
  exact hz.trans (embed_bias z).symm

namespace Coordinates
variable (a : Coordinates p h S k D P ρ)
include a

theorem centered (y : M) : P y (Chart.embed y.val) = 0 := by
  rw [← a.origin]
  exact a.left _ _ (by simpa using a.pos.le)

theorem lip (y : M) {u v : CZ} (hu : ‖u-Chart.embed y.val‖ ≤ ρ)
    (hv : ‖v-Chart.embed y.val‖ ≤ ρ) : ‖P y u - P y v‖ ≤ ρ⁻¹ * ‖u-v‖ :=
  local_lip a.pos (a.inverse y) (fun _ hz => a.cap _ _ (mem_closedBall_iff_norm.mp hz)) hu hv

theorem near (y : M) {x : Box s m} (hx : ‖x‖ ≤ ρ) :
    ‖D y x - Chart.embed y.val‖ ≤ ρ⁻¹ * ‖x‖ := by
  have hol : AnalyticOnNhd ℂ (fun u => D y u - Chart.embed y.val) (closedBall 0 (2*ρ)) :=
    fun u hu => (a.chart _ _ hu).sub analyticAt_const
  simpa [a.origin] using local_lip a.pos hol (fun _ hu => a.small _ _ (by simpa using hu))
    (x := x) (y := 0) (by simpa) (by simpa using a.pos.le)

theorem frozen (safe : Cell.Safe p h (2^k+1)) (y : M) :
    (fun x => (cell p h S D P y x).2.2) =ᶠ[𝓝 0] fun x => x.2.2 := by
  have hp := a.pos
  have small : ‖y.val‖+1 < 2^k+1 := by linarith [a.inside y, pow_pos (by norm_num : (0:ℝ)<2) k]
  have move : Tendsto (D y) (𝓝 0) (𝓝 (Chart.embed y.val)) := by
    rw [← a.origin]
    exact (a.chart y _ (mem_closedBall_self (by positivity))).continuousAt
  have next : Tendsto (complexStep p h) (𝓝 (Chart.embed y.val)) (𝓝 (Chart.embed (S y).val)) := by
    rw [← a.step,← step_real]
    exact (step_analytic safe (by simpa using small.le)).continuousAt
  filter_upwards [(next.comp move).eventually (a.cal (S y)),move.eventually
    (step_bias safe small (a.nonzero y)),move.eventually (a.cal y),closedBall_mem_nhds 0 hp]
    with x hx eq before room
  exact hx.trans (eq.trans (before.symm.trans (congrArg (fun z : Box s m => z.2.2)
    (a.left y x (mem_closedBall_zero_iff.mp room)))))

theorem uniform (safe : Cell.Safe p h (2^k+1)) (hk : 1 ≤ k) :
    ∃ R : ℝ, 0 < R ∧ 2*R ≤ ρ ∧ 2*R ≤ ρ*ρ ∧ ∀ y : M,
      Rows (cell p h S D P y) R ∧ ∀ x, ‖x‖ ≤ R →
        complexStep p h (D y x) = D (S y) (cell p h S D P y x) := by
  let F := complexStep p h
  have hol : AnalyticOnNhd ℂ F (closedBall 0 (2^k)) :=
    fun _ hx => step_analytic safe (add_le_add_left (mem_closedBall_zero_iff.mp hx) _)
  have hp := a.pos
  obtain ⟨δ,hδ,close⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous hol.continuousOn) ρ hp
  let R := min (min ρ (ρ*ρ)) (δ*ρ) / 2
  have hr : 0 < R := by unfold R; positivity
  have minR : 2*R ≤ min (min ρ (ρ*ρ)) (δ*ρ) := by unfold R; linarith
  obtain ⟨both,narrow⟩ := le_min_iff.mp minR
  obtain ⟨room,thin⟩ := le_min_iff.mp both
  have big : (2:ℝ)^1 ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
  have inc (y : M) (x : Box s m) (hx : ‖x‖ ≤ 2*R) :
      D y x ∈ closedBall 0 (2^k) ∧ ‖F (D y x) - Chart.embed (S y).val‖ ≤ ρ := by
    have bd := a.inside y
    rw [← Chart.norm_embed] at bd
    have ok : D y x ∈ closedBall 0 (2^k) := mem_closedBall_zero_iff.mpr (by
      linarith [norm_le_norm_sub_add (D y x) (Chart.embed y.val),a.small y x (by linarith)])
    refine ⟨ok,?_⟩
    rw [← a.step,← step_real,← dist_eq_norm]
    apply close _ ok _ (mem_closedBall_zero_iff.mpr (by linarith))
    rw [dist_eq_norm]
    exact (a.near y (hx.trans room)).trans ((inv_mul_le_iff₀ hp).mpr (by linarith))
  refine ⟨R,hr,room,thin,fun y => ⟨(a.rows y).promote hr ?_ ?_ (a.frozen safe y),?_⟩⟩
  · intro x hx
    obtain ⟨small,near⟩ := inc y x (mem_closedBall_zero_iff.mp hx)
    have chart := a.chart y x (mem_closedBall_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hx).trans (by linarith)))
    exact (a.inverse (S y) _ (mem_closedBall_iff_norm.mpr (near.trans (by linarith)))).comp
      (f := F ∘ D y) ((hol _ small).comp chart)
  · exact fun x hx => a.cap _ _ ((inc y x (mem_closedBall_zero_iff.mp hx)).2.trans (by linarith))
  · exact fun x hx => (a.right _ _ (inc y x (by linarith)).2).symm

end Coordinates
end ThreeBody.ReturnRows
