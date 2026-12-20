module
public import ThreeBody.ReturnCenter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-153. Real retraction after rephasing a possibly complex slide.
Only the real solution, not an arbitrary frame inverse, is centered. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget.CellScale
open BlockArc BlockLearn Metric Filter Topology Set
open Chart (CZ)

variable {μ h : ℚ} {K : Five → Relative} {w : Five} {J : CTrack →L[ℂ] Sliding}
    {D : Five → Frame → CZ} {P : Five → CZ → Frame} {ρ r B : ℝ} {k : ℕ}

def Balanced (μ : ℚ) (x : Z) := ∀ b, totalL μ b x = 0

theorem balanced_ref (hm : 0 < μ) (x : Relative) : Balanced μ (reference μ x) := by
  intro b
  simpa [angles,show scaled 0 (reference μ x) = reference μ x by funext i; simp [scaled]]
    using center_angles hm (fun _ => x) b 0

theorem balanced_step {x : Z} (hx : Balanced μ x)
    (safe : Cell.Safe (masses μ) h (2^k+1)) (small : ‖x‖ ≤ 2^k) :
    Balanced μ (realStep (masses μ) h x) := by
  obtain ⟨a,b⟩ := ReturnRows.center_arc (step_arc safe (add_le_add_left small 1))
  have z (i) : ReturnRows.total (masses μ) i x = 0 := hx i
  rw [z] at a
  rw [z,z,smul_zero,add_zero] at b
  exact fun i => by cases i; exact b; exact a

def center (μ : ℚ) (k : ℕ) : CZ →L[ℂ] CZ := LinearMap.toContinuousLinearMap {
  toFun := fun x i => (x i - (match i with
    | .inl (.inl (_,j)) =>
      (∑ b, (masses μ b:ℂ) * pos x b j) / (1+2*(μ:ℂ))
    | _ => 0)) / 2^k
  map_add' := by
    intro x y; funext i
    rcases i with ((⟨i,j⟩|⟨i,j⟩)|e) <;> simp [pos,mul_add,Finset.sum_add_distrib] <;> ring
  map_smul' := by
    intro c x; funext i
    rcases i with ((⟨i,j⟩|⟨i,j⟩)|e) <;>
      simp [pos,Fin.sum_univ_three] <;> ring }

theorem center_fix {x : Z} (hx : Balanced μ x) (k : ℕ) :
    center μ k (Chart.embed x) = inputPoint k x := by
  have z (j) : ∑ b, (masses μ b:ℂ) * pos (Chart.embed x) b j = 0 := by
    have e := congrArg Complex.ofReal (congrFun (hx false) j)
    simpa [totalL,weighted,pos] using e
  funext i
  change (Chart.embed x i - _) / 2^k = _
  rcases i with ((⟨i,j⟩|⟨i,j⟩)|e) <;> simp [z,inputPoint,scaled]

theorem center_shift (hm : 0 < μ) (x : Relative) (c : Vec 3) (k : ℕ) :
    center μ k (Chart.embed (translated μ x c)) = inputPoint k (reference μ x) := by
  rw [← center_fix (balanced_ref hm x)]
  have hp : (1+2*(μ:ℂ)) ≠ 0 := by
    have : (1+2*(μ:ℝ)) ≠ 0 := by
      have : (0:ℝ) < μ := by exact_mod_cast hm
      positivity
    exact_mod_cast this
  funext i
  rcases i with ((⟨i,j⟩|⟨i,j⟩)|e) <;>
    simp [center,translated,reference,pos,graph,physical,separation,masses,Fin.sum_univ_three]
  apply mul_left_cancel₀ hp
  field_simp [hp]
  ring

def Sheet (D : Five → Frame → CZ) (k : ℕ) (B : ℝ) (z : CZ) :=
  ∃ t a, ‖a‖ ≤ B ∧ (2:ℂ)^k • z = D t (layer a)

structure Patches (μ : ℚ) (K : Five → Relative) (D : Five → Frame → CZ)
    (k : ℕ) (B r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ 1
  charts : ∀ z ∈ range (angles μ k K), ∃ Q : CZ → CZ,
    let U := closedBall (Chart.embed z) (2*r)
    AnalyticOnNhd ℂ Q U ∧
    (∀ u ∈ U, Sheet D k B (Q u)) ∧
    (∀ u ∈ U, ∀ v ∈ U, ‖Q u-Q v‖ ≤ r⁻¹*‖u-v‖) ∧
    (∀ v ∈ range (angles μ k K), Chart.embed v ∈ U → Q (Chart.embed v) = Chart.embed v) ∧
    (∀ x, Chart.embed x ∈ U → Q (Chart.embed x) ∈ Chart.embed '' range (angles μ k K))

theorem unscale (k : ℕ) (x : Z) : (2:ℂ)^k • inputPoint k x = Chart.embed x := by
  funext i
  simp [inputPoint,scaled]
  field_simp

theorem sheet_germ (a : Atlas μ K J D P ρ) (hb : 0 < B)
    {t : Five} {F : CTrack → CZ} (hf : ExtendsPhase (angles μ k K) t F) :
    ∀ᶠ u in 𝓝 (Chart.embed t), Sheet D k B (F u) := by
  let f := fun v => (2:ℂ)^k • F (Chart.embed t + v)
  let g := fun v => D t (layer (J v))
  have h := a.pos
  have fh : AnalyticAt ℂ f 0 := (analyticAt_const (v := (2:ℂ)^k)).fun_smul
    (hf.1.comp_of_eq (f := fun v => Chart.embed t + v) (by fun_prop) (add_zero _))
  have gh : AnalyticAt ℂ g 0 :=
    (a.chart t 0 (mem_closedBall_self (by positivity))).comp_of_eq (f := layer ∘ J)
      ((layer.analyticAt _).comp (J.analyticAt _)) (by simp)
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp (fh.eventually_analyticAt.and gh.eventually_analyticAt)
  have tr : Tendsto (fun v => t+v) (𝓝 0) (𝓝 t) := by
    simpa using (show Continuous (fun v => t+v) by fun_prop).tendsto (0:Five)
  have eq : EqOn f g (ball 0 δ) := by
    apply phase_identity hδ (fun _ hv => (sub hv).1) (fun _ hv => (sub hv).2)
    filter_upwards [tr.eventually hf.2,a.real t] with v e r
    have add : Chart.embed (t+v) = Chart.embed t + Chart.embed v := by funext j; simp
    unfold f g
    rw [← add,e,r]
    exact unscale _ _
  have sh : Tendsto (fun u => u-Chart.embed t) (𝓝 (Chart.embed t)) (𝓝 0) := by
    simpa using (continuous_sub_right (Chart.embed t)).tendsto (Chart.embed t)
  have cap : ∀ᶠ v in 𝓝 (0:CTrack), ‖J v‖ ≤ B := by
    filter_upwards [J.continuous.continuousAt.eventually
      (closedBall_mem_nhds (J 0) hb)] with v hv
    simpa using hv
  filter_upwards [sh.eventually (ball_mem_nhds 0 hδ),sh.eventually cap] with u hu hv
  exact ⟨t,_,hv,by simpa [f,g] using eq hu⟩

theorem patches (a : Atlas μ K J D P ρ) (image : PeriodicImage (angles μ k K))
    (hb : 0 < B) (room : B ≤ ρ) (hk : 2 ≤ k)
    (bd : ∀ t, ‖reference μ (K t)‖ ≤ 2^k/2) :
    ∃ r, Patches μ K D k B r := by
  obtain ⟨b,all⟩ := image.uniformReal (W := fun _ => Sheet D k B)
    (fun _ _ _ _ h => h) (fun _ _ hf => ⟨0,sheet_germ a hb hf⟩)
  let r := 1/(2:ℝ)^b
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r,hr,(div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)),?_⟩
  intro z hz
  obtain ⟨Q,q⟩ := all z hz
  have inside (u) (hu : u ∈ closedBall (Chart.embed z) (4*r)) : ‖Q u‖ ≤ 1 := by
    obtain ⟨t,v,hv,e⟩ := (q u hu).2.2.1
    have small := a.small t (layer v) (by rw [layer_norm]; linarith)
    have big : (2:ℝ)^2 ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
    have h := norm_le_norm_sub_add (D t (layer v)) (base μ K t)
    rw [← e,norm_smul,norm_pow,Complex.norm_ofNat,base,Chart.norm_embed] at h
    rw [← e,base] at small
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^k)).mp
    linarith [bd t]
  have sub : closedBall (Chart.embed z) (2*r) ⊆ closedBall (Chart.embed z) (4*r) :=
    closedBall_subset_closedBall (by linarith)
  refine ⟨Q,fun u hu => (q u (sub hu)).1,fun u hu => (q u (sub hu)).2.2.1,?_,
    fun v hv h => (q _ (sub h)).2.1 (mem_image_of_mem _ hv),
    fun x hx => (q _ (sub hx)).2.2.2 x rfl⟩
  intro u hu v hv
  have lip := local_lip (ρ := 2*r) (by positivity)
    (show AnalyticOnNhd ℂ Q (closedBall (Chart.embed z) (2*(2*r))) by
      rw [show 2*(2*r) = 4*r by ring]; exact fun y hy => (q y hy).1)
    (by rw [show 2*(2*r) = 4*r by ring]; exact inside)
    (mem_closedBall_iff_norm.mp hu) (mem_closedBall_iff_norm.mp hv)
  exact lip.trans (mul_le_mul_of_nonneg_right
    (inv_anti₀ hr (by linarith : r ≤ 2*r)) (norm_nonneg _))

/-- Center before testing the phase retraction. Extend its fixed-point
identity in the eight slide variables, not in the ambient variables. -/
theorem Patches.rephase (b : Patches μ K D k B r) (a : Atlas μ K J D P ρ)
    (ground : Ground μ K D) (hm : 0 < μ) :
    ∃ δ > (0:ℝ), ∀ t (y : Frame) (x : Z), ‖y‖ ≤ δ → Balanced μ x →
      Chart.embed x = D t y →
      ∃ u ∈ range (angles μ k K), ‖scaled k x-u‖ ≤
        (1+r⁻¹)*(‖center μ k‖*(ρ⁻¹*‖y.2‖)) := by
  let C := center μ k
  have hp := a.pos
  have hr := b.pos
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp
    ((show Continuous (fun x : Frame => ‖C‖*(ρ⁻¹*‖x‖)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (show ‖C‖*(ρ⁻¹*‖(0:Frame)‖) < r by simpa)))
  let d := min δ ρ
  have hd : 0 < d := lt_min hδ hp
  refine ⟨d/2,by positivity,?_⟩
  intro t y x hy bal e
  let z := angles μ k K t
  obtain ⟨Q,hol,_,lip,fix,real⟩ := b.charts z (mem_range_self _)
  have cen : C (base μ K t) = Chart.embed z := center_fix (balanced_ref hm _) _
  have near (v : Frame) (hv : ‖v‖ < d) :
      C (D t v) ∈ closedBall (Chart.embed z) (2*r) := by
    rw [mem_closedBall_iff_norm,← cen,← map_sub]
    apply (C.le_opNorm _).trans
    apply (mul_le_mul_of_nonneg_left (a.near t (hv.le.trans (min_le_right ..)))
      (norm_nonneg C)).trans
    exact (show ‖C‖*(ρ⁻¹*‖v‖) < r from sub
      (mem_ball_zero_iff.mpr (hv.trans_le (min_le_left ..)))).le.trans (by linarith)
  let f := fun u => C (D t (layer u))
  have mem (u) (hu : u ∈ ball (0:Sliding) d) := near (layer u)
    (by rw [layer_norm]; exact mem_ball_zero_iff.mp hu)
  have hf : AnalyticOnNhd ℂ f (ball 0 d) := by
    intro u hu
    have le := (mem_ball_zero_iff.mp hu).le.trans (min_le_right δ ρ)
    exact (C.analyticAt _).comp ((a.chart t (layer u)
      (mem_closedBall_zero_iff.mpr (by rw [layer_norm]; linarith))).comp (layer.analyticAt u))
  have fixed : EqOn (Q ∘ f) f (ball 0 d) := by
    apply real_slice_identity hd (fun u hu => (hol (f u) (mem u hu)).comp (hf u hu)) hf
    filter_upwards [ground t,ball_mem_nhds (0:Slide) hd] with u h hu
    have hmem := mem (Chart.embed u) (by simpa using hu)
    have id : f (Chart.embed u) = Chart.embed (angles μ k K (t+phasePart u)) := by
      unfold f C
      rw [h,center_shift hm]
      rfl
    change f _ ∈ _ at hmem
    rw [Function.comp_apply,id]
    exact fix _ (mem_range_self _) (id ▸ hmem)
  have yt : ‖y‖ < d := by linarith
  have ht : y.1 ∈ ball 0 d := mem_ball_zero_iff.mpr ((norm_fst_le y).trans_lt yt)
  have xm := near y yt
  have eq : C (D t y) = inputPoint k x := by rw [← e]; exact center_fix bal _
  rw [eq] at xm
  obtain ⟨u,hu,eQ⟩ := real (scaled k x) xm
  have am : ‖layer y.1‖ ≤ ρ := by
    rw [layer_norm]; exact (norm_fst_le y).trans (yt.le.trans (min_le_right ..))
  have dist : ‖inputPoint k x - f y.1‖ ≤ ‖C‖*(ρ⁻¹*‖y.2‖) := by
    rw [← eq,show f y.1 = C (D t (layer y.1)) from rfl,← map_sub]
    apply (C.le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have de : y-layer y.1 = (0,y.2) := by ext <;> simp [layer]
    simpa [de] using a.lip t (yt.le.trans (min_le_right ..)) am
  refine ⟨u,hu,?_⟩
  rw [← Chart.norm_embed,Chart.embed_sub,eQ]
  have q := lip _ xm _ (mem _ ht)
  rw [show Q (C (D t (layer y.1))) = f y.1 from fixed ht] at q
  change ‖Q (inputPoint k x) - f y.1‖ ≤ r⁻¹*‖inputPoint k x - f y.1‖ at q
  change ‖inputPoint k x - Q (inputPoint k x)‖ ≤ _
  apply (norm_sub_le_norm_sub_add_norm_sub _ (f y.1) _).trans
  rw [norm_sub_rev (f y.1),add_mul,one_mul]
  exact add_le_add dist (q.trans (mul_le_mul_of_nonneg_left dist (by positivity)))

end ThreeBody.PredictionTarget.CellScale
