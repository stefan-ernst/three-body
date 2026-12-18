module

public import ThreeBody.ReturnProjection
public import ThreeBody.PredictionStamp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-98. A static test using tangent pairings and angular momentum.
The only transport input on the sheets concerns values, not derivatives. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget BlockArc BlockLearn BlockCheck Metric Set Filter Topology
open Chart (CZ)

abbrev Params (s : ℕ) := Fin s → ℝ
variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {s m k : ℕ}
  {D : M → Box s m → CZ} {P : M → CZ → Box s m} {ρ : ℝ}
  {G : M → Params s → Z}

def dataAt (p : Body → ℚ) (g : Params s → Z) (a : Params s) (v : Z) :=
  ((fun b => omega p (fderiv ℝ g a b) v), fderiv ℝ (moment p) (g a) v)

structure Sheets (p : Body → ℚ) (h : ℚ) (S : M → M) (D : M → Box s m → CZ)
    (P : M → CZ → Box s m) (G : M → Params s → Z) : Prop where
  real : ∀ y, ∀ᶠ a in 𝓝 (0:Params s), D y (slide s m (Chart.embed a)) = Chart.embed (G y a)
  physical : ∀ y, ∀ᶠ a in 𝓝 (0:Params s),
    DifferentiableAt ℝ (G y) a ∧ Regular (G y a) ∧ liftState (G y a) = G y a
  move : ∀ y, graphStep p h ∘ G y =ᶠ[𝓝 0] G (S y)
  readout : ∃ read : ((Params s → ℝ) × Vec 3) → Row m, ∀ y, ∀ᶠ a in 𝓝 (0:Params s),
    ∀ u : Z, (fderiv ℂ (P y) (Chart.embed (G y a)) (launchD (G y a) u)).2.1 =
      read (dataAt p (G y) a u)

private theorem pairing {g g' : Params s → Z} {a : Params s}
    (dg : DifferentiableAt ℝ g a) (move : graphStep p h ∘ g =ᶠ[𝓝 a] g')
    (safe : Cell.Safe p h (2^k+1)) (hn : h ≠ 0) (room : Room (g a) (2^k+1)) (v : Z) :
    dataAt p g' a (fderiv ℝ (graphStep p h) (g a) v) = dataAt p g a v := by
  unfold dataAt
  rw [← move.eq_of_nhds]
  refine Prod.ext (funext fun b => ?_) (step_moment room safe v)
  rw [(((room.diff safe).hasFDerivAt.comp a dg.hasFDerivAt).congr_of_eventuallyEq move.symm).fderiv]
  exact step_symplectic room safe hn _ _

theorem Sheets.carry (t : Sheets p h S D P G) (safe : Cell.Safe p h (2^k+1))
    (hn : h ≠ 0) (y : M) :
    ∀ᶠ a in 𝓝 (0:Params s), let x := G y a
      ‖x‖+1 < 2^k+1 → (∀ e, x (.inr e) ≠ 0) →
      ∀ v, fderiv ℂ bias (Chart.embed x) v = 0 →
        (fderiv ℂ (P (S y)) (complexStep p h (Chart.embed x))
          (fderiv ℂ (complexStep p h) (Chart.embed x) v)).2.1 =
        (fderiv ℂ (P y) (Chart.embed x) v).2.1 := by
  obtain ⟨read,row⟩ := t.readout
  filter_upwards [t.physical y,(t.move y).eventuallyEq_nhds,row y,row (S y)]
    with a phys move before after
  intro x small ne v hv
  obtain ⟨dg,reg,fix⟩ := phys
  have room : Room x (2^k+1) := ⟨reg,by rw [show liftState x = x from fix]; exact small⟩
  have step : graphStep p h x = G (S y) a := move.eq_of_nhds
  have eq : complexStep p h (Chart.embed x) = Chart.embed (G (S y) a) := by
    rw [step_real,← step,graphStep,Function.comp_apply,show liftState x = x from fix]
  have law (u : Z) :
      (fderiv ℂ (P (S y)) (complexStep p h (Chart.embed x))
        (fderiv ℂ (complexStep p h) (Chart.embed x) (launchD x u))).2.1 =
      (fderiv ℂ (P y) (Chart.embed x) (launchD x u)).2.1 := by
    rw [eq,step_launchD room safe fix,step,after,before,pairing dg move safe hn room]
  obtain ⟨u,w,rfl⟩ := launch_span reg fix ne v hv
  simp only [map_add,map_smul,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst]
  exact congrArg₂ (· + ·) (law u) (congrArg (Complex.I • ·) (law w))

private theorem atSlide : Tendsto (fun a : Params s => slide s m (Chart.embed a)) (𝓝 0) (𝓝 0) := by
  have cont : Continuous (Chart.embed : Params s → Row s) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have zero : Chart.embed (0:Params s) = 0 := by funext i; simp
  simpa [zero,Function.comp_def] using ((slide s m).continuous.comp cont).tendsto 0

theorem Sheets.coordinates (t : Sheets p h S D P G) (c : Charts p h S k D P ρ)
    (safe : Cell.Safe p h (2^k+1)) (hn : h ≠ 0) : Coordinates p h S k D P ρ := by
  refine ⟨c,fun y => ?_⟩
  have one (d : ℕ) : ‖ContinuousLinearMap.id ℂ (Row d)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp)
  refine ⟨_,_,one s,one m,?_⟩
  let F := complexStep p h
  have hp := c.pos
  have small : ‖y.val‖+1 < 2^k+1 := by linarith [c.inside y,pow_pos (by norm_num : (0:ℝ)<2) k]
  have dom := c.chart y 0 (mem_closedBall_self (by positivity))
  have hd : Tendsto (D y) (𝓝 0) (𝓝 (Chart.embed y.val)) := by
    rw [← c.origin]; exact dom.continuousAt
  have hs : AnalyticAt ℂ F (Chart.embed y.val) := step_analytic safe (by simpa using small.le)
  have next : Tendsto F (𝓝 (Chart.embed y.val)) (𝓝 (Chart.embed (S y).val)) := by
    rw [← c.step,← step_real]; exact hs.continuousAt
  have inv (u) := (c.inverse u _ (mem_closedBall_self (by positivity))).eventually_analyticAt
  have left (u) : P u ∘ D u =ᶠ[𝓝 0] id := by
    filter_upwards [closedBall_mem_nhds 0 hp] with z hz
    exact c.left _ _ (mem_closedBall_zero_iff.mp hz)
  have close : ∀ᶠ z in 𝓝 (Chart.embed y.val), ‖z‖+1 < 2^k+1 ∧ ∀ e, z (.inr e) ≠ 0 := by
    refine Eventually.and ((continuous_norm.add continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using small))) (eventually_all.mpr fun e => ?_)
    exact (show Continuous (fun z : CZ => z (.inr e)) from continuous_apply _).continuousAt.eventually_ne
      (by simpa using c.nonzero y e)
  have near := atSlide (s := s) (m := m)
  filter_upwards [near.eventually dom.eventually_analyticAt,(hd.comp near).eventually close,
    (hd.comp near).eventually hs.eventually_analyticAt,(hd.comp near).eventually (inv y),
    (next.comp (hd.comp near)).eventually (inv (S y)),near.eventually (left y).eventuallyEq_nhds,
    near.eventually (left (S y)),(hd.comp near).eventually (c.cal y).eventuallyEq_nhds,
    t.real y,t.real (S y),t.physical y,t.move y,t.carry safe hn y]
    with a dd bound ds dp dq l l' cal real real' phys move push
  let z := slide s m (Chart.embed a)
  change D y z = Chart.embed (G y a) at real
  change D (S y) z = Chart.embed (G (S y) a) at real'
  change graphStep p h (G y a) = G (S y) a at move
  rw [graphStep,Function.comp_apply,phys.2.2] at move
  constructor
  · change P (S y) (complexStep p h (D y z)) = z
    rw [real,step_real,move,← real']
    exact l'
  intro b
  let u : Box s m := (0,Chart.embed b,0)
  let v := fderiv ℂ (D y) z u
  have d := dd.differentiableAt.hasFDerivAt
  have back := dp.differentiableAt.hasFDerivAt.comp z d
  have idu : fderiv ℂ (P y) (D y z) v = u := DFunLike.congr_fun (back.unique
    ((hasFDerivAt_id (𝕜 := ℂ) z).congr_of_eventuallyEq l)) u
  have zero : fderiv ℂ bias (D y z) v = 0 := by
    have e := (dp.differentiableAt.hasFDerivAt.snd.snd.congr_of_eventuallyEq cal.symm).fderiv
    exact (DFunLike.congr_fun e v).trans (congrArg (fun w : Box s m => w.2.2) idu)
  have der := dq.differentiableAt.hasFDerivAt.comp z (f := F ∘ D y)
    (ds.differentiableAt.hasFDerivAt.comp z d)
  rw [cell,der.fderiv]
  change (fderiv ℂ (P (S y)) (F (D y z)) (fderiv ℂ F (D y z) v)).2.1 = u.2.1
  refine Eq.trans ?_ (congrArg (fun w : Box s m => w.2.1) idu)
  change ‖D y z‖+1 < 2^k+1 ∧ ∀ e, D y z (.inr e) ≠ 0 at bound
  rw [real] at zero bound ⊢
  exact push (by simpa using bound.1) (by simpa using bound.2) v zero

def Static (q : Query) (σ : ℚ) : Prop :=
  ∃ (M : Set Z) (S : M → M) (d k s m : ℕ) (D : M → Box s m → CZ)
    (P : M → CZ → Box s m) (ρ : ℝ) (G : M → Params s → Z),
    graph q.input.p q.input.v ∈ M ∧ 1 ≤ k ∧ σ ≠ 0 ∧ Cell.Safe q.m (σ/2^d) (2^k+1) ∧
    Charts q.m (σ/2^d) S k D P ρ ∧ Sheets q.m (σ/2^d) S D P G

theorem Static.criterion {q : Query} {σ : ℚ} (a : Static q σ) : Criterion q σ := by
  obtain ⟨M,S,d,k,s,m,D,P,ρ,G,start,hk,hn,safe,c,t⟩ := a
  exact ⟨M,S,d,k,s,m,D,P,ρ,start,hk,safe,t.coordinates c safe (div_ne_zero hn (by positivity))⟩

theorem static_predict : ReturnCell.Prediction Static :=
  ReturnCell.predict_of fun _ _ a => a.criterion.patched

end ThreeBody.ReturnRows
