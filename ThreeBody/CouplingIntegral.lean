module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic.Linarith

/-! Parameter holomorphy of forward integrals. The integrand needs
only separate continuity in time and a uniform bound on each arc. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape.Coupling
open Metric MeasureTheory Filter Set Topology

abbrev D := ball (0:ℂ) 2
abbrev ray := Ici (0:ℝ)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
theorem onArc {f : ℝ → E} (h : ContinuousOn f ray) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable f volume a b :=
  (h.mono (show uIcc a b ⊆ ray from fun _ ht => (le_min ha hb).trans ht.1)).intervalIntegrable

def prim (f : ℝ → E) (t : ℝ) := ∫ s in (0:ℝ)..t, f s

theorem prim_cont {f : ℝ → E} (h : ContinuousOn f ray) : ContinuousOn (prim f) ray := by
  intro t ht
  have lt : t < t+1 := by linarith
  have pos : 0 ≤ t+1 := le_trans ht lt.le
  have c := intervalIntegral.continuousOn_primitive_interval' (onArc h le_rfl pos)
    (left_mem_uIcc (a := 0) (b := t+1))
  rw [uIcc_of_le pos] at c
  exact (c t ⟨ht,lt.le⟩).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ (Iic_mem_nhds lt))

private theorem prim_deriv {f : ℂ → ℝ → E} {M R t : ℝ} (ht : 0 ≤ t)
    (hc : ∀ z ∈ ball (0:ℂ) R, IntervalIntegrable (f z) volume 0 t)
    (hd : ∀ s ≥ 0, DifferentiableOn ℂ (fun z => f z s) (ball 0 R))
    (hb : ∀ z ∈ ball (0:ℂ) R, ∀ s ≥ 0, ‖f z s‖ ≤ M) {z : ℂ} (hz : z ∈ ball 0 R) :
    let g := fun s => deriv (fun x => f x s) z
    IntervalIntegrable g volume 0 t ∧
      HasDerivAt (fun x => prim (f x) t) (prim g t) z := by
  let r := (R-dist z 0)/3
  have pr : 0 < r := by unfold r; linarith [mem_ball.mp hz]
  have sub (x : ℂ) (hx : x ∈ ball z r) : closedBall x r ⊆ ball 0 R := by
    apply closedBall_subset_ball'
    have h := mem_ball.mp hx
    unfold r at *
    linarith [dist_triangle x z 0, mem_ball.mp hz]
  have inside (x : ℂ) (hx : x ∈ ball z r) := sub x hx (mem_closedBall_self pr.le)
  let df (s : ℝ) := deriv (fun x => f x s) z
  have meas (x : ℂ) (hx : x ∈ ball 0 R) :
      AEStronglyMeasurable (f x) (volume.restrict (uIoc 0 t)) := by
    rw [uIoc_of_le ht]
    exact (hc x hx).aestronglyMeasurable
  have dm : AEStronglyMeasurable df (volume.restrict (uIoc 0 t)) := by
    obtain ⟨a,ha⟩ := exists_seq_tendsto (𝓝[≠] (0:ℂ))
    have ha' := (tendsto_const_nhds (x := z)).add (ha.mono_right nhdsWithin_le_nhds)
    rw [add_zero] at ha'
    obtain ⟨N,hN⟩ := eventually_atTop.1 (ha'.eventually (isOpen_ball.mem_nhds hz))
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n s => (a (n+N))⁻¹ • (f (z+a (n+N)) s - f z s))
      (fun n => ((meas _ (hN _ (Nat.le_add_left _ _))).sub (meas _ hz)).const_smul _)
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [uIoc_of_le ht] at hs
    exact ((hd s hs.1.le).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.tendsto_slope_zero.comp
      (ha.comp (tendsto_add_atTop_nat N))
  have lip (s : ℝ) (hs : 0 ≤ s) :
      LipschitzOnWith (Real.nnabs (M/r)) (fun x => f x s) (ball z r) := by
    apply Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun x hx => (hd s hs).differentiableAt (isOpen_ball.mem_nhds (inside x hx))) _ (convex_ball _ _)
    intro x hx
    change ‖deriv (fun x => f x s) x‖ ≤ (Real.nnabs (M/r) : ℝ)
    rw [Real.coe_nnabs]
    exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le pr
      ((hd s hs).mono (closure_ball_subset_closedBall.trans (sub x hx))).diffContOnCl
      (fun y hy => hb y (sub x hx (sphere_subset_closedBall hy)) s hs)).trans (le_abs_self _)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
    (bound := fun _ => M/r) (F := f) (ball_mem_nhds z pr)
    ((isOpen_ball.eventually_mem hz).mono meas) (hc z hz) dm
    (Eventually.of_forall fun s h => lip s (by rw [uIoc_of_le ht] at h; exact h.1.le))
    intervalIntegrable_const (Eventually.of_forall fun s h => by
      rw [uIoc_of_le ht] at h
      exact ((hd s h.1.le).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt))

theorem prim_holo {f : ℂ → ℝ → E} {M : ℝ} (hc : ∀ z ∈ D, ContinuousOn (f z) ray)
    (hd : ∀ t ≥ 0, DifferentiableOn ℂ (fun z => f z t) D)
    (hb : ∀ z ∈ D, ∀ t ≥ 0, ‖f z t‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    DifferentiableOn ℂ (fun z => prim (f z) t) D :=
  fun _ hz => (prim_deriv ht (fun x hx => onArc (hc x hx) le_rfl ht) hd hb hz).2.differentiableAt.differentiableWithinAt

private theorem analytic_jet [CompleteSpace E] {f : ℂ → E} {z : ℂ}
    (h : AnalyticAt ℂ f z) (n : ℕ) : AnalyticAt ℂ (iteratedDeriv n f) z := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem prim_jet [CompleteSpace E] {f : ℂ → ℝ → E} {M : ℝ}
    (hc : ∀ z ∈ D, ContinuousOn (f z) ray)
    (hd : ∀ t ≥ 0, DifferentiableOn ℂ (fun z => f z t) D)
    (hb : ∀ z ∈ D, ∀ t ≥ 0, ‖f z t‖ ≤ M) {t : ℝ} (ht : 0 ≤ t)
    (n : ℕ) {z : ℂ} (hz : z ∈ D) :
    let g := fun s => iteratedDeriv n (fun x => f x s) z
    IntervalIntegrable g volume 0 t ∧
      iteratedDeriv n (fun x => prim (f x) t) z = prim g t := by
  induction n generalizing z with
  | zero => simpa using onArc (hc z hz) le_rfl ht
  | succ n ih =>
    let g := fun x s => iteratedDeriv n (fun y => f y s) x
    let r := (2-dist z 0)/2
    let R := 2-r
    have pr : 0 < r := by unfold r; linarith [mem_ball.mp hz]
    have hR : z ∈ ball 0 R := by rw [mem_ball]; unfold R r; linarith [mem_ball.mp hz]
    have sub : ball (0:ℂ) R ⊆ D := ball_subset_ball (by unfold R; linarith)
    have d (s : ℝ) (hs : 0 ≤ s) : DifferentiableOn ℂ (fun x => g x s) (ball 0 R) := by
      intro x hx
      exact (analytic_jet ((hd s hs).analyticAt
        (isOpen_ball.mem_nhds (sub hx))) n).differentiableAt.differentiableWithinAt
    have b (x : ℂ) (hx : x ∈ ball 0 R) (s : ℝ) (hs : 0 ≤ s) :
        ‖g x s‖ ≤ n.factorial*M/r^n := by
      have i : closedBall x r ⊆ D := closedBall_subset_ball' (by
        have h := mem_ball.mp hx; unfold R at h; linarith)
      exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n pr
        ((hd s hs).mono (closure_ball_subset_closedBall.trans i)).diffContOnCl
        (fun y hy => hb _ (i (sphere_subset_closedBall hy)) _ hs)
    have a := prim_deriv ht (fun x hx => (ih (sub hx)).1) d b hR
    simp only [iteratedDeriv_succ]
    exact ⟨a.1,(a.2.congr_of_eventuallyEq
      ((isOpen_ball.eventually_mem hz).mono fun _ hx => (ih hx).2)).deriv⟩

omit [NormedSpace ℂ E] in
theorem uniform_limit [CompleteSpace E] {ι α : Type} [Nonempty ι] [SemilatticeSup ι] {f : ι → α → E}
    {s : Set α} (h : UniformCauchySeqOn f atTop s) :
    TendstoUniformlyOn f (fun x => limUnder atTop (fun i => f i x)) atTop s :=
  h.tendstoUniformlyOn_of_tendsto fun _ hx =>
    tendsto_nhds_limUnder (cauchy_iff_exists_le_nhds.mp (h.cauchy_map hx))

end ThreeBody.Escape.Coupling
