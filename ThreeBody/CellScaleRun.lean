module
public import ThreeBody.CellScale
public import ThreeBody.CellScalePhase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-153. Open the launch and restart budgets in physical units.
`l` is the reciprocal of the number of cells, not the step duration. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget.CellScale
open BlockArc BlockLearn Metric Filter Topology Set
open Chart (CZ)

variable {μ h : ℚ} {K : Five → Relative} {w : Five} {J : CTrack →L[ℂ] Sliding}
    {D : Five → Frame → CZ} {P : Five → CZ → Frame} {ρ R r B : ℝ} {k : ℕ}

/-- Continue after clearing the reciprocal denominator. The continued
identity itself excludes zeros throughout the inverse box. -/
theorem calibration (a : Atlas μ K J D P ρ) (turn : Turns μ K w)
    (cal : Calibrated μ K P) (t : Five) {x : CZ} (hx : ‖x-base μ K t‖ ≤ 2*ρ) :
    AnalyticAt ℂ bias x ∧ (P t x).2.2 = bias x := by
  have hp := a.pos
  have id (e : Body) : x (.inr e)^2 * ((P t x).2.2 e + squareGap x e) = 1 := by
    let f := fun y : CZ => y (.inr e)^2 * ((P t y).2.2 e + squareGap y e)
    have hol : AnalyticOnNhd ℂ f (closedBall (base μ K t) (2*ρ)) := by
      intro y hy
      have j (i) := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Coord => ℂ) i).analyticAt y
      have last := analyticAt_snd.comp (analyticAt_snd.comp (a.inverse t y hy))
      have ev := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Body => ℂ) e).analyticAt
        (P t y).2.2
      have gap : AnalyticAt ℂ (fun z : CZ => squareGap z e) y := by
        refine Finset.univ.analyticAt_fun_sum fun i _ => ?_
        exact ((j (.inl (.inl (right e,i)))).sub (j (.inl (.inl (left e,i))))).pow 2
      exact ((j (.inr e)).pow 2).mul
        ((ev.comp (f := fun z => (P t z).2.2) last).add gap)
    have ne : base μ K t (.inr e) ≠ 0 := by simpa [base] using turn.nonzero t e
    have eq : f =ᶠ[𝓝 (base μ K t)] (fun _ => 1) := by
      filter_upwards [a.calibration turn cal t,
        (continuous_apply (.inr e)).continuousAt.eventually_ne ne] with y hy nz
      unfold f
      change (P t y).2.2 = bias y at hy
      rw [hy,bias,sub_add_cancel,mul_inv_cancel₀ (pow_ne_zero _ nz)]
    exact hol.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
      (convex_closedBall _ _).isPreconnected (mem_closedBall_self (by positivity))
      eq (mem_closedBall_iff_norm.mpr hx)
  have nonzero (e) : x (.inr e) ≠ 0 := by
    intro z
    simpa [z] using id e
  refine ⟨bias_hol nonzero,funext fun e => ?_⟩
  have eq : (x (.inr e)^2)⁻¹ = (P t x).2.2 e + squareGap x e := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (nonzero e))
    rw [id,mul_inv_cancel₀ (pow_ne_zero _ (nonzero e))]
  rw [bias,eq,add_sub_cancel_right]

theorem inverse_lip (a : Atlas μ K J D P ρ) {t : Five} {x y : CZ}
    (hx : ‖x-base μ K t‖ ≤ ρ) (hy : ‖y-base μ K t‖ ≤ ρ) :
    ‖P t x-P t y‖ ≤ ρ⁻¹*‖x-y‖ :=
  local_lip a.pos (a.inverse t) (fun _ hz => a.cap _ _ (mem_closedBall_iff_norm.mp hz)) hx hy

theorem bias_lip (a : Atlas μ K J D P ρ) (turn : Turns μ K w)
    (cal : Calibrated μ K P) {t : Five} {x y : CZ}
    (hx : ‖x-base μ K t‖ ≤ ρ) (hy : ‖y-base μ K t‖ ≤ ρ) :
    ‖bias x-bias y‖ ≤ ρ⁻¹*‖x-y‖ := by
  have hp := a.pos
  rw [← (calibration a turn cal t (x := x) (by linarith)).2,
      ← (calibration a turn cal t (x := y) (by linarith)).2]
  exact (norm_snd_le (P t x-P t y).2).trans ((norm_snd_le _).trans (inverse_lip a hx hy))

theorem chooseSmall {f : ℝ → ℝ} (c : Continuous f) (z : f 0 = 0) {b : ℝ} (p : 0 < b) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), f x ≤ b :=
  eventually_nhdsWithin_of_eventually_nhds
    ((c.continuousAt.eventually (gt_mem_nhds (z.trans_lt p))).mono (fun _ h => le_of_lt h))

structure Control (μ h : ℚ) (K : Five → Relative) (w : Five)
    (J : CTrack →L[ℂ] Sliding) (D : Five → Frame → CZ) (P : Five → CZ → Frame)
    (k : ℕ) (ρ R : ℝ) : Prop where
  atlas : Atlas μ K J D P ρ
  turns : Turns μ K w
  ground : Ground μ K D
  cal : Calibrated μ K P
  exactStep : Exact μ h w D P R
  safe : Cell.Safe (masses μ) h (2^k+1)
  large : 2 ≤ k
  bound : ∀ t, ‖reference μ (K t)‖ ≤ 2^k/2

def cap (μ h : ℚ) (k : ℕ) (l : ℝ) (z : CZ) :=
  ∀ i : ℕ, i*l ≤ 1 → ‖(complexStep (masses μ) h)^[i] z‖ ≤ 2^k

namespace Control
variable (c : Control μ h K w J D P k ρ R)
include c

theorem enter {δ : ℝ} (hd : 0 < δ) (dr : δ ≤ R) (dp : δ ≤ ρ)
    (box : ρ⁻¹*δ ≤ ρ/2) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ l : ℝ, 0 < l → l ≤ 1 → ∀ t b, ‖b‖ ≤ δ/2 →
      ∀ z : CZ, ‖z-D t (layer b)‖ ≤ ρ*(e*l) → ‖bias z‖ ≤ (e*l)^2 →
      ∀ i : ℕ, i*l ≤ 1 →
      ‖(complexStep (masses μ) h)^[i] z‖ ≤ 2^k ∧
      ∃ y, (complexStep (masses μ) h)^[i] z = D (advanceBy w h t i) y ∧
        ‖y‖ ≤ δ ∧ ‖y.2‖ ≤ 2*(e*l) ∧ y.2.2 = bias z := by
  let C := Flag.cost R 1
  have a := c.atlas
  have hp := a.pos
  have hc : 0 ≤ C := zero_le_one.trans (Flag.cost_ge (c.exactStep.flag 0).pos le_rfl)
  filter_upwards [self_mem_nhdsWithin,chooseSmall (f := fun e => 2*e) (by fun_prop) (by simp)
    (lt_min zero_lt_one (by positivity : 0 < δ/2)),
    chooseSmall (f := fun e => 5*C*e) (by fun_prop) (by simp) zero_lt_one,
    chooseSmall (f := fun e => e+2*C*e) (by fun_prop) (by simp)
      (by positivity : 0 < δ/2)] with e he small time budget
  intro l hl low t b hb z near off i hi
  change 0 < e at he
  obtain ⟨h1,h2⟩ := le_min_iff.mp small
  have el : e*l ≤ e := mul_le_of_le_one_right he.le low
  have bl : ‖layer b‖ ≤ ρ := by rw [layer_norm]; linarith
  have db := (a.near t bl).trans ((mul_le_mul_of_nonneg_left
    (show ‖layer b‖ ≤ δ by rw [layer_norm]; linarith) (by positivity)).trans box)
  have loc : ‖z-base μ K t‖ ≤ ρ := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (D t (layer b)) _).trans
    linarith [mul_le_mul_of_nonneg_left (show e*l ≤ 1/2 by linarith) hp.le]
  have err := (inverse_lip a loc (db.trans (by linarith))).trans
    (mul_le_mul_of_nonneg_left near (by positivity))
  rw [a.left t _ bl,inv_mul_cancel_left₀ hp.ne'] at err
  have shift : ‖(P t z).1-b‖ ≤ e*l := (norm_fst_le _).trans err
  have mid : ‖(P t z).2.1‖ ≤ e*l := by
    simpa [layer] using (norm_fst_le (P t z - layer b).2).trans
      ((norm_snd_le _).trans err)
  have last : ‖(P t z).2.2‖ ≤ (e*l)^2 := by
    rw [(calibration a c.turns c.cal t (x := z) (by linarith)).2]; exact off
  have it : i*(e*l) ≤ e := by
    rw [mul_left_comm]; exact mul_le_of_le_one_right he.le hi
  obtain ⟨y,eq,slide,pair,keep⟩ := c.exactStep.run (a := e*l) (by positivity)
    (by linarith) (by linarith) dr (i := i)
    ((mul_le_mul_of_nonneg_left it (by positivity : 0 ≤ 5*C)).trans time)
    t (P t z) (by
      change ‖(P t z).1‖ + 2*C*_ ≤ _
      linarith [norm_le_norm_sub_add (P t z).1 b,
        mul_le_mul_of_nonneg_left it (by positivity : 0 ≤ 2*C)]) mid last
  rw [a.right _ _ loc] at eq
  have size : ‖y‖ ≤ δ := by rw [Prod.norm_def]; exact max_le slide (by linarith)
  refine ⟨?_,y,eq,size,pair,keep.trans (calibration a c.turns c.cal t (by linarith)).2⟩
  rw [eq]
  let u := advanceBy w h t i
  have big : (2:ℝ)^2 ≤ 2^k := pow_le_pow_right₀ (by norm_num) c.large
  apply (norm_le_norm_sub_add _ (base μ K u)).trans
  have bd : ‖base μ K u‖ ≤ 2^k/2 := by rw [base,Chart.norm_embed]; exact c.bound _
  exact (add_le_add (a.small u y (by linarith)) bd).trans (by linarith)

theorem margin : ∃ δ > (0:ℝ), δ ≤ R ∧ δ ≤ ρ ∧ ρ⁻¹*δ ≤ ρ/2 := by
  have hp := c.atlas.pos
  have hr := (c.exactStep.flag 0).pos
  let δ := min (min R ρ) (ρ*(ρ/2))
  exact ⟨δ,by unfold δ; positivity,(min_le_left ..).trans (min_le_left ..),
    (min_le_left ..).trans (min_le_right ..),(inv_mul_le_iff₀ hp).mpr (min_le_right ..)⟩

end Control
end ThreeBody.PredictionTarget.CellScale
