module

public import ThreeBody.ReturnDestination
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Positivity

/-! TB-98. Continue the local column formulas on a complex disk
as long as the decoded image stays coarsely close to its center. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows.Frame
open BlockArc PredictionTarget Filter Topology Set Series Metric
open Chart (CZ)

private theorem extend_pair {A : Five × Z → Z} {y : Z} (a : AnalyticAt ℝ A (0,y)) :
    ∃ D : CTrack × CZ → CZ, AnalyticAt ℂ D (0,Chart.embed y) ∧
      ∀ᶠ q in 𝓝 ((0,y) : Five × Z),
        D (Chart.embed q.1,Chart.embed q.2) = Chart.embed (A q) := by
  let join (q : Five × Z) : Fin 5 ⊕ Coord → ℝ := Sum.elim q.1 q.2
  let split (z : Fin 5 ⊕ Coord → ℝ) : Five × Z := (z ∘ Sum.inl,z ∘ Sum.inr)
  let glue (q : CTrack × CZ) : Fin 5 ⊕ Coord → ℂ := Sum.elim q.1 q.2
  have hs : AnalyticAt ℝ split (join (0,y)) := by
    apply AnalyticAt.prod (f := fun z => z ∘ Sum.inl) (g := fun z => z ∘ Sum.inr)
    · exact analyticAt_pi_iff.mpr fun i => (ContinuousLinearMap.proj (Sum.inl i) :
        (Fin 5 ⊕ Coord → ℝ) →L[ℝ] ℝ).analyticAt _
    exact analyticAt_pi_iff.mpr fun i => (ContinuousLinearMap.proj (Sum.inr i) :
      (Fin 5 ⊕ Coord → ℝ) →L[ℝ] ℝ).analyticAt _
  have h : AnalyticAt ℝ A (split (join (0,y))) := a
  obtain ⟨F,hf,eq⟩ := extend_real (h.comp hs)
  have hg : AnalyticAt ℂ glue (0,Chart.embed y) := by
    apply analyticAt_pi_iff.mpr
    rintro (i|i)
    · exact ((ContinuousLinearMap.proj i : CTrack →L[ℂ] ℂ).analyticAt _).comp analyticAt_fst
    exact ((ContinuousLinearMap.proj i : CZ →L[ℂ] ℂ).analyticAt _).comp analyticAt_snd
  have same (q : Five × Z) :
      glue (Chart.embed q.1,Chart.embed q.2) = Chart.embed (join q) := by
    funext i
    cases i <;> rfl
  rw [← same] at hf
  have c : Continuous join := by
    apply continuous_pi
    rintro (i|i)
    · exact (continuous_apply i).comp continuous_fst
    exact (continuous_apply i).comp continuous_snd
  refine ⟨F ∘ glue,hf.comp hg,?_⟩
  filter_upwards [(c.tendsto (0,y)).eventually eq] with q hq
  rw [Function.comp_apply,same]
  exact hq

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {x y : M} {k : ℕ}
  {P : Rows5} {B : Five → Matrix5} {G : Five → Z} {V : Set M} {g : CTrack → CZ}
  (a : Frame p h S x P B G V) (m : Mesh p h S k)
  (real : ∀ᶠ w in 𝓝 0, g (Chart.embed w) = Chart.embed (G w))

def image (p : Body → ℚ) (h : ℚ) (g : CTrack → CZ) (j : ℕ) := (complexStep p h)^[j] ∘ g

include a m real

theorem formula (i : ℕ) (hi : S^[i] y ∈ V) (b : Fin 5) :
    ∃ D : CTrack × CZ → CZ, AnalyticAt ℂ D (0,Chart.embed y.val) ∧
      ∀ᶠ z in 𝓝 y, ∀ j : ℕ, S^[j] x = z → AnalyticAt ℂ (image p h g j) 0 →
        ∀ᶠ w : Five in 𝓝 0,
          fderiv ℂ (image p h g j) (slice w) (slice (axis b)) =
            D (slice w,image p h g j (slice w)) := by
  obtain ⟨A,ha,hit⟩ := a.destination m i hi b
  obtain ⟨D,hd,eq⟩ := extend_pair ha
  have near : ∀ᶠ z in 𝓝 y, ∀ᶠ q in 𝓝 ((0,z.val) : Five × Z),
      D (Chart.embed q.1,Chart.embed q.2) = Chart.embed (A q) :=
    ((continuous_const.prodMk continuous_subtype_val).tendsto y).eventually
      (eventually_eventually_nhds.mpr eq)
  refine ⟨D,hd,?_⟩
  filter_upwards [hit,near] with z hz hz'
  rintro j rfl hol
  let H := samples p h j ∘ G
  let F := image p h g j
  have start := a.read _ a.start
  have back := a.back _ a.start
  rw [obs_zero] at start back
  have hH : AnalyticAt ℝ H 0 := by
    apply AnalyticAt.comp _ back
    rw [start]; exact m.hol j x
  have t : Tendsto H (𝓝 0) (𝓝 (S^[j] x).val) := by
    simpa only [H,Function.comp_apply,samples,start,m.along] using hH.continuousAt.tendsto
  have agree : F ∘ slice =ᶠ[𝓝 0] embedL ∘ H := by
    filter_upwards [real] with w hw
    change (complexStep p h)^[j] (g (Chart.embed w)) = Chart.embed ((realStep p h)^[j] (G w))
    rw [hw,iterate_real]
  have u := slice.continuous.tendsto 0
  rw [map_zero] at u
  filter_upwards [agree.eventuallyEq_nhds,hz j rfl,(tendsto_id.prodMk_nhds t).eventually hz',
    u.eventually hol.eventually_analyticAt,hH.eventually_analyticAt] with w same dw ew f d
  have der := ((f.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp w slice.hasFDerivAt).unique
    ((embedL.hasFDerivAt.comp w d.differentiableAt.hasFDerivAt).congr_of_eventuallyEq same)
  have val : image p h g j (slice w) = embedL (H w) := same.eq_of_nhds
  have col : fderiv ℂ (image p h g j) (slice w) (slice (axis b)) =
      embedL (fderiv ℝ (samples p h j ∘ G) w (axis b)) := DFunLike.congr_fun der _
  rw [val,col,dw]
  exact ew.symm

omit a m real in
private theorem column_bound {L : CTrack →L[ℂ] CZ} {C : ℝ} (hc : 0 ≤ C)
    (le : ∀ b, ‖L (slice (axis b))‖ ≤ C) : ‖L‖ ≤ 5*C := by
  apply L.opNorm_le_bound (by positivity)
  intro z
  have exp : ∑ b, z b • slice (axis b) = z := by
    funext i
    simp [Series.slice,axis,Pi.single_apply,apply_ite Complex.ofReal,mul_ite]
  calc
    ‖L z‖ = ‖∑ b, z b • L (slice (axis b))‖ := by simp_rw [← map_smul,← map_sum,exp]
    _ ≤ ∑ _ : Fin 5, C * ‖z‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => by
      rw [norm_smul,mul_comm]
      exact mul_le_mul (le b) (norm_le_pi_norm z b) (norm_nonneg _) hc)
    _ = _ := by simp [mul_assoc]

def Control (p : Body → ℚ) (h : ℚ) (S : M → M) (x : M) (g : CTrack → CZ)
    (r : ℝ) (z : M) : Prop :=
  ∀ j : ℕ, S^[j] x = z → ∀ s : ℝ, 0 < s → s ≤ r →
    AnalyticOnNhd ℂ (image p h g j) (ball 0 s) →
    (∀ w ∈ ball 0 s, dist (image p h g j w) (Chart.embed z.val) < r) →
    ∀ w ∈ ball 0 s, r * ‖fderiv ℂ (image p h g j) w‖ ≤ 1

theorem control [CompactSpace M] (minimal : ∀ y : M, DenseRange (fun j : ℕ => S^[j] y)) :
    ∃ r : ℝ, 0 < r ∧ ∀ z, Control p h S x g r z := by
  apply commonRadius
  · intro r r' z big le j hj s hs small hol close w hw
    exact (mul_le_mul_of_nonneg_right le (norm_nonneg _)).trans
      (big j hj s hs (small.trans le) hol (fun _ h => (close _ h).trans_le le) w hw)
  intro y
  obtain ⟨i,hi⟩ := (minimal y).mem_nhds (a.opened.mem_nhds a.start)
  choose D hd hit using a.formula m real i hi
  let q : CTrack × CZ := (0,Chart.embed y.val)
  let C := ‖fun b => D b q‖ + 1
  have hc : 0 < C := by unfold C; positivity
  have f : AnalyticAt ℂ (fun w b => D b w) q := analyticAt_pi_iff.mpr hd
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp
    (f.eventually_analyticAt.and (f.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))))
  let r := min (δ/2) (1/(5*C))
  have hr : 0 < r := by unfold r; positivity
  have half : r ≤ δ/2 := min_le_left ..
  have t := (embedL.continuous.comp (show Continuous (fun z : M => z.val) from
    continuous_subtype_val)).tendsto y
  refine ⟨r,hr,?_⟩
  filter_upwards [eventually_all.mpr hit,t.eventually (ball_mem_nhds _ (half_pos hδ))]
    with z hz close
  intro j hj s hs small hol stay w hw
  let F := image p h g j
  have inside (u) (hu : u ∈ ball (0:CTrack) s) : (u,F u) ∈ ball q δ := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    refine ⟨(mem_ball.mp hu).trans_le (small.trans (half.trans (half_le_self hδ.le))),?_⟩
    apply (dist_triangle _ (Chart.embed z.val) _).trans_lt
    change dist (Chart.embed z.val) (Chart.embed y.val) < δ/2 at close
    exact (add_lt_add ((stay u hu).trans_le half) close).trans_eq (add_halves _)
  have le (b) : ‖fderiv ℂ F w (slice (axis b))‖ ≤ C := by
    have left : AnalyticOnNhd ℂ (fun u => fderiv ℂ F u (slice (axis b))) (ball 0 s) :=
      fun u hu => ((ContinuousLinearMap.id ℂ (CTrack →L[ℂ] CZ)).analyticAt_bilinear _).comp
        (f := fun v => (fderiv ℂ F v,slice (axis b))) ((hol u hu).fderiv.prod analyticAt_const)
    have right : AnalyticOnNhd ℂ (fun u => D b (u,F u)) (ball 0 s) := fun u hu =>
      (analyticAt_pi_iff.mp (sub (inside u hu)).1 b).comp
        (f := fun v => (v,F v)) (analyticAt_id.prod (hol u hu))
    have e : fderiv ℂ F w (slice (axis b)) = D b (w,F w) :=
      real_slice_identity hs left right (hz b j hj (hol _ (mem_ball_self hs))) hw
    rw [e]
    exact (norm_le_pi_norm (fun d => D d (w,F w)) b).trans (le_of_lt (sub (inside w hw)).2)
  exact (mul_le_mul_of_nonneg_left (column_bound hc.le le) hr.le).trans
    ((le_div_iff₀ (by positivity : 0 < 5*C)).mp (min_le_right ..))

end ThreeBody.ReturnRows.Frame
