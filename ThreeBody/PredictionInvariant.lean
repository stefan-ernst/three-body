module

public import ThreeBody.PredictionBias
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-73. Complex germs of the signed cell preserve the reciprocal
offsets. Calibration need only be checked on the real slice. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Filter Topology Set Metric
open Chart (CZ)

theorem ambient_identity {ι E : Type} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f g : (ι → ℂ) → E} {x : ι → ℝ}
    (hf : AnalyticAt ℂ f (Chart.embed x)) (hg : AnalyticAt ℂ g (Chart.embed x))
    (eq : ∀ᶠ y in 𝓝 x, f (Chart.embed y) = g (Chart.embed y)) :
    f =ᶠ[𝓝 (Chart.embed x)] g := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and hg.eventually_analyticAt)
  let T := fun v => Chart.embed x + v
  have inc (z) (hz : z ∈ ball 0 r) : T z ∈ ball (Chart.embed x) r := by
    simpa [mem_ball,T,dist_eq_norm] using hz
  have same : EqOn (f ∘ T) (g ∘ T) (ball 0 r) := by
    refine real_slice_identity hr
      (fun z hz => (sub (inc z hz)).1.comp (f := T) (by unfold T; fun_prop))
      (fun z hz => (sub (inc z hz)).2.comp (f := T) (by unfold T; fun_prop)) ?_
    have shift : Tendsto (fun y => x+y) (𝓝 0) (𝓝 x) := by
      simpa using (show Continuous (fun y => x+y) by fun_prop).tendsto 0
    filter_upwards [shift.eventually eq] with y hy
    have add : Chart.embed (x+y) = T (Chart.embed y) := by funext i; simp [T]
    rw [add] at hy
    exact hy
  filter_upwards [ball_mem_nhds (Chart.embed x) hr] with y hy
  have mem : y - Chart.embed x ∈ ball 0 r := by rwa [mem_ball_zero_iff,← dist_eq_norm]
  simpa [T] using same mem

theorem step_bias {m : Body → ℚ} {h : ℚ} {R : ℝ} {x : Z}
    (safe : Cell.Safe m h R) (small : ‖x‖+1 < R) (ne : ∀ e, x (.inr e) ≠ 0) :
    bias ∘ complexStep m h =ᶠ[𝓝 (Chart.embed x)] bias := by
  have start : ∀ e, Chart.embed x (.inr e) ≠ 0 := by simpa
  have last : ∀ e, complexStep m h (Chart.embed x) (.inr e) ≠ 0 := by
    intro e
    rw [step_real,Chart.embed_apply]
    exact_mod_cast (cell_bias (step_arc safe small.le) e (ne e)).1
  refine ambient_identity ((bias_hol last).comp (step_analytic safe (by simpa using small.le)))
    (bias_hol start) ?_
  have ok : ∀ᶠ y in 𝓝 x, ∀ e, y (.inr e) ≠ 0 :=
    eventually_all.mpr fun e => (show Continuous (fun y : Z => y (.inr e)) from
      continuous_apply _).continuousAt.eventually_ne (ne e)
  filter_upwards [ok,(continuous_norm.add continuous_const).continuousAt.eventually
    (gt_mem_nhds small)] with y hy le
  have arc := step_arc safe (show ‖y‖+1 < R from le).le
  rw [Function.comp_apply,step_real,embed_bias,embed_bias]
  exact congrArg Chart.embed (funext fun i => (cell_bias arc i (hy i)).2)

def Calibrated (μ : ℚ) (K : Five → Relative) (P : Five → CZ → Frame) : Prop :=
  ∀ t, ∀ᶠ y in 𝓝 (reference μ (K t)), (P t (Chart.embed y)).2.2 = Chart.embed (bias y)

variable {μ : ℚ} {K : Five → Relative} {w : Five} {J : CTrack →L[ℂ] Sliding}
    {D : Five → Frame → CZ} {P : Five → CZ → Frame} {ρ : ℝ}

theorem Turns.nonzero (turn : Turns μ K w) (t : Five) (e : Body) :
    reference μ (K t) (.inr e) ≠ 0 := by
  have h := (turn t).apart 0 trivial (left e) (right e) (by fin_cases e <;> decide)
  simp only [zero_smul,add_zero] at h
  exact inv_ne_zero h.ne'

theorem Atlas.calibration (a : Atlas μ K J D P ρ) (turn : Turns μ K w)
    (cal : Calibrated μ K P) (t : Five) :
    (fun y => (P t y).2.2) =ᶠ[𝓝 (base μ K t)] bias := by
  have hp := a.pos
  have hol := a.inverse t (base μ K t) (mem_closedBall_self (by positivity))
  apply ambient_identity (analyticAt_snd.comp (analyticAt_snd.comp hol))
    (bias_hol (by simpa using turn.nonzero t))
  filter_upwards [cal t] with y hy
  exact hy.trans (embed_bias y).symm

theorem Atlas.onGraph (a : Atlas μ K J D P ρ) (turn : Turns μ K w)
    (cal : Calibrated μ K P) : OnGraph μ K P := by
  intro t
  let x := reference μ (K t)
  have smooth := regraph_smooth 0 (x := x) (by
    simpa only [zero_smul,add_zero] using! (turn t).apart 0 trivial)
  have eq (y : Z) : regraph 0 y = Chart.embed (graph (BlockArc.pos y) (vel y)) := by
    funext i; simp [regraph,inputPoint,scaled]
  have fixed : regraph 0 x = base μ K t := eq x
  have near := a.calibration turn cal t
  rw [← fixed] at near
  filter_upwards [smooth.continuousAt.eventually near] with y hy
  rw [hy,eq,embed_bias]
  funext e
  simp [graph_bias]

end ThreeBody.PredictionTarget
