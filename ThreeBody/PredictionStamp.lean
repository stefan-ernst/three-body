module

public import ThreeBody.PredictionSheet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-73. Static readout of the middle coordinates from symplectic
and momentum rows implies the full signed derivative test. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Metric Filter Topology Set
open Chart (CZ)

theorem step_launchD {m : Body → ℚ} {h : ℚ} {R : ℝ} {x : Z}
    (a : Room x R) (safe : Cell.Safe m h R) (fix : liftState x = x) (u : Z) :
    fderiv ℂ (complexStep m h) (Chart.embed x) (launchD x u) =
      launchD (graphStep m h x) (fderiv ℝ (graphStep m h) x u) := by
  have graph {y : Z} (b : Room y R) :
      liftState (graphStep m h y) = graphStep m h y ∧ Regular (graphStep m h y) := by
    simpa [physicalFlow,graphStep] using b.graph safe (right_mem_Icc.mpr zero_le_one)
  have small := a.2.le
  rw [fix] at small
  have s := (step_analytic safe (x := Chart.embed x) (by simpa)).differentiableAt
  have d := (s.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 (launchD_line a.1 u)
    (by simp [fix])
  have right := (((graph a).2.smooth.differentiableAt (by norm_num)).hasFDerivAt.comp
    x (a.diff safe).hasFDerivAt).comp_hasDerivAt_of_eq 0 (launch_line u x 0).snd (by simp)
  have path : Tendsto (fun r : ℝ => x+r • u) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun r : ℝ => x+r • u) by fun_prop).tendsto 0
  apply d.unique
  apply (embedL.hasFDerivAt.comp_hasDerivAt 0 right).congr_of_eventuallyEq
  filter_upwards [path.eventually a.near] with r hr
  simp only [Function.comp_apply,step_real,(graph hr).1]
  rfl

def StaticRows (μ : ℚ) (K : Five → Relative) (P : Five → CZ → Frame) : Prop :=
  ∃ read : ((Slide → ℝ) × Vec 3) → Middle, ∀ t, ∀ᶠ y in 𝓝 (0:Slide), ∀ u : Z,
    let x := sheet μ K t y
    (fderiv ℂ (P t) (Chart.embed x) (launchD x u)).2.1 =
      read (stamp (masses μ) (sheet μ K t) y u)

def StaticGeometry (μ : ℚ) (K : Five → Relative) : Prop :=
  ∃ J D P ρ, Atlas μ K J D P ρ ∧ Ground μ K D ∧ Calibrated μ K P ∧ StaticRows μ K P

variable {μ h : ℚ} {K : Five → Relative} {w : Five} {J : CTrack →L[ℂ] Sliding}
    {D : Five → Frame → CZ} {P : Five → CZ → Frame} {ρ : ℝ} {k : ℕ}

theorem StaticRows.pushed (rows : StaticRows μ K P) (turn : Turns μ K w)
    (image : PeriodicImage (angles μ 0 K))
    (safe : Cell.Safe (masses μ) h (2^k+1)) (hn : h ≠ 0)
    (bd : ∀ t, ‖reference μ (K t)‖+1 ≤ 2^k) (t : Five) :
    ∀ᶠ y in 𝓝 (0:Slide), let x := Chart.embed (sheet μ K t y)
      ∀ z, fderiv ℂ bias x z = 0 →
        (fderiv ℂ (P (t+(h:ℝ) • w)) (complexStep (masses μ) h x)
          (fderiv ℂ (complexStep (masses μ) h) x z)).2.1 =
        (fderiv ℂ (P t) x z).2.1 := by
  obtain ⟨read,row⟩ := rows
  let t' := t+(h:ℝ) • w
  filter_upwards [row t,row t',sheet_step turn safe bd t,sheet_stamp turn image safe hn bd t]
    with y before after moved hy
  let s := sheet μ K t y
  let S := complexStep (masses μ) h
  have fix : liftState s = s := rfl
  have step : graphStep (masses μ) h s = sheet μ K t' y := moved
  have carry (u : Z) :
      (fderiv ℂ (P t') (S (Chart.embed s))
        (fderiv ℂ S (Chart.embed s) (launchD s u))).2.1 =
      (fderiv ℂ (P t) (Chart.embed s) (launchD s u)).2.1 := by
    have eq : S (Chart.embed s) = Chart.embed (sheet μ K t' y) :=
      (step_real _).trans (congrArg Chart.embed step)
    rw [eq,step_launchD hy.1 safe fix,step,after,before,hy.2]
  intro x z ker
  obtain ⟨u,v,rfl⟩ := launch_span hy.1.1 fix (sheet_ne turn t y) z ker
  simp only [map_add,map_smul,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst]
  exact congrArg₂ (· + ·) (carry u) (congrArg (Complex.I • ·) (carry v))

theorem Atlas.middle (a : Atlas μ K J D P ρ) (turn : Turns μ K w)
    (image : PeriodicImage (angles μ 0 K)) (ground : Ground μ K D)
    (cal : Calibrated μ K P) (rows : StaticRows μ K P)
    (safe : Cell.Safe (masses μ) h (2^k+1)) (hn : h ≠ 0)
    (bd : ∀ t, ‖reference μ (K t)‖+1 ≤ 2^k) (t : Five) :
    ∀ᶠ y : Slide in 𝓝 0, ∀ u : Frame, u.2.2 = 0 →
      (fderiv ℂ (transition μ w D P h t) (layer (Chart.embed y)) u).2.1 = u.2.1 := by
  let S := complexStep (masses μ) h
  let t' := t+(h:ℝ) • w
  have hp := a.pos
  have dom := a.chart t 0 (mem_closedBall_self (by positivity))
  have hd : Tendsto (D t) (𝓝 0) (𝓝 (base μ K t)) := by
    rw [← a.origin]; exact dom.continuousAt
  have hs : AnalyticAt ℂ S (base μ K t) :=
    step_analytic safe (by simp [base]; linarith [bd t])
  have hs' : Tendsto S (𝓝 (base μ K t)) (𝓝 (base μ K t')) := by
    have eq : S (base μ K t) = base μ K t' :=
      center_step turn safe (fun u => by linarith [bd u]) t
    rw [← eq]; exact hs.continuousAt
  have inv (v) := (a.inverse v _ (mem_closedBall_self (by positivity))).eventually_analyticAt
  have left : P t ∘ D t =ᶠ[𝓝 0] id := by
    filter_upwards [closedBall_mem_nhds 0 hp] with z hz
    exact a.left _ _ (mem_closedBall_zero_iff.mp hz)
  have aux : ∀ᶠ z in 𝓝 (0:Frame),
      AnalyticAt ℂ (D t) z ∧ AnalyticAt ℂ S (D t z) ∧ AnalyticAt ℂ (P t) (D t z) ∧
      AnalyticAt ℂ (P t') (S (D t z)) ∧ P t ∘ D t =ᶠ[𝓝 z] id ∧
      (fun v => (P t v).2.2) =ᶠ[𝓝 (D t z)] bias :=
    dom.eventually_analyticAt.and ((hd.eventually hs.eventually_analyticAt).and
      ((hd.eventually (inv t)).and ((hd.eventually (hs'.eventually (inv t'))).and
        (left.eventuallyEq_nhds.and (hd.eventually (a.calibration turn cal t).eventuallyEq_nhds)))))
  filter_upwards [slide_near.eventually aux,ground t,rows.pushed turn image safe hn bd t]
    with y hy real push
  intro u hu
  let z := layer (Chart.embed y)
  obtain ⟨dd,ds,dp,dq,l,c⟩ := hy
  have d := dd.differentiableAt.hasFDerivAt
  have back := dp.differentiableAt.hasFDerivAt.comp z d
  have idu := DFunLike.congr_fun (back.unique
    ((hasFDerivAt_id (𝕜 := ℂ) z).congr_of_eventuallyEq l)) u
  let v := fderiv ℂ (D t) z u
  change fderiv ℂ (P t) (D t z) v = u at idu
  have zero : fderiv ℂ bias (D t z) v = 0 := by
    rw [(dp.differentiableAt.hasFDerivAt.snd.snd.congr_of_eventuallyEq c.symm).fderiv]
    exact (congrArg (fun w : Frame => w.2.2) idu).trans hu
  have der := dq.differentiableAt.hasFDerivAt.comp z (f := S ∘ D t)
    (ds.differentiableAt.hasFDerivAt.comp z d)
  rw [transition,der.fderiv]
  change (fderiv ℂ (P t') (S (D t z)) (fderiv ℂ S (D t z) v)).2.1 = _
  refine Eq.trans ?_ (congrArg (fun w : Frame => w.2.1) idu)
  change D t z = Chart.embed (sheet μ K t y) at real
  rw [real] at zero ⊢
  exact push v zero

theorem angles_zero (μ : ℚ) (K : Five → Relative) (t : Five) :
    angles μ 0 K t = reference μ (K t) := by funext i; simp [angles,scaled]

theorem angles_bound (image : PeriodicImage (angles μ 0 K)) :
    ∃ k : ℕ, ∀ t, ‖reference μ (K t)‖+1 ≤ 2^k := by
  obtain ⟨R,bound⟩ := image.compact.isBounded.exists_norm_le
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (R+1) (by norm_num : (1:ℝ) < 2)
  refine ⟨k,fun t => ?_⟩
  have e := bound _ (mem_image_of_mem Chart.embed (mem_range_self (f := angles μ 0 K) t))
  rw [Chart.norm_embed,angles_zero] at e
  linarith

theorem StaticGeometry.geometry (g : StaticGeometry μ K) (turn : Turns μ K w)
    (image : PeriodicImage (angles μ 0 K)) : Geometry μ K w := by
  obtain ⟨J,D,P,ρ,a,ground,cal,rows⟩ := g
  refine ⟨J,D,P,ρ,a,ground,cal,?_⟩
  obtain ⟨k,bd⟩ := angles_bound image
  obtain ⟨j,safe⟩ := Cell.depth (masses μ)
    (show 1 ≤ (2:ℝ)^k+1 from le_add_of_nonneg_left (by positivity))
  intro d₀
  let d := max j d₀
  refine ⟨d,le_max_right ..,fun σ unit => a.middle turn image ground cal rows
    (safe d (le_max_left ..) σ unit.le) (div_ne_zero ?_ (by positivity)) bd⟩
  intro eq; simp [eq] at unit

end ThreeBody.PredictionTarget
