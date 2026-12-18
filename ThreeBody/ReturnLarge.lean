module

public import ThreeBody.ReturnTriangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-98. Enlarge a local additive chart to any prescribed ball
by dividing its argument and adding in the carrier. Its derivative
at each site is the original translated tangent. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows.LocalLaw
open PredictionTarget ReturnGroup BlockArc Filter Topology Metric Set

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {k : ℕ}
  {x : M} {K : Five → M} {Q : Z → Five} {R : Rotation S x} {r : ℝ}
  (a : LocalLaw R K Q r) (m : Mesh p h S k)
include a

private theorem multiples (n : ℕ) :
    let _ := R.group
    ∀ᶠ u in 𝓝 (0:Five), n • K u = K (n • u) := by
  let _ := R.group
  induction n with
  | zero =>
    exact Eventually.of_forall fun u => by rw [zero_smul,zero_smul,a.chart.start]; rfl
  | succ n ih =>
    have c : Tendsto (fun u : Five => n • u) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun u : Five => n • u) by fun_prop).tendsto 0
    filter_upwards [ih,c.eventually (ball_mem_nhds _ a.pos),ball_mem_nhds _ a.pos] with u e hu hv
    rw [succ_nsmul,succ_nsmul,e]
    exact a.add _ hu _ hv

theorem large (s : ℝ) (hs : 0 < s) :
    ∃ f : Five → M, ∀ t ∈ ball 0 s,
      (fun v => point f (t+v)) =ᶠ[𝓝 0] orbitMap R K (f t) := by
  let _ := R.group
  obtain ⟨n,hn⟩ := exists_nat_gt (s/r)
  have hp := a.pos
  have pos : 0 < (n:ℝ) := lt_trans (by positivity) hn
  let d (t : Five) := (n:ℝ)⁻¹ • t
  have c : Tendsto d (𝓝 0) (𝓝 0) := by
    simpa [d] using (show Continuous d by unfold d; fun_prop).tendsto 0
  let f (t : Five) := n • K (d t)
  refine ⟨f,fun t ht => ?_⟩
  have small : d t ∈ ball 0 r := by
    unfold d
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (inv_mul_lt_iff₀ pos).mpr ((mem_ball_zero_iff.mp ht).trans ((div_lt_iff₀ hp).mp hn))
  filter_upwards [c.eventually (a.multiples n),c.eventually (ball_mem_nhds _ hp)] with v e hv
  have law : K (d (t+v)) = K (d t) + K (d v) := by
    rw [show d (t+v) = d t + d v from smul_add ..]
    exact (a.add _ small _ hv).symm
  have cancel : n • d v = v := by
    unfold d
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ pos.ne']
  change (n • K (d (t+v)) : M).val = (n • K (d t) + K v : M).val
  rw [law,smul_add,e,cancel]

include m

theorem isotropic [CompactSpace M] (bal : Balanced p x) (hn : h ≠ 0) (y : M) (u v : Five) :
    massForm p (fderiv ℝ (orbitMap R K y) 0 u) (fderiv ℝ (orbitMap R K y) 0 v) = 0 := by
  rw [a.constant m bal hn y u v]
  let T := fun z => fderiv ℝ (orbitMap R K z) 0
  let A : Form := ((ContinuousLinearMap.compL ℝ Five Z ℝ).flip (T x)).comp
    ((massForm p).comp (T x))
  have diag (t) : A t t = 0 := by
    change massForm p (T x t) (T x t) = 0
    linarith [mass_skew p (T x t) (T x t)]
  have c : Continuous (fun y : M => (massForm p y.val).comp (T y)) :=
    ((massForm p).continuous.comp continuous_subtype_val).clm_comp (a.tangent m)
  obtain ⟨B,bd⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  apply vanishing (p := p) (B := B) diag _ u v
  intro s hs
  obtain ⟨f,hf⟩ := a.large s hs
  have deriv (t) (ht : t ∈ ball 0 s) : fderiv ℝ (point f) t = T (f t) := by
    have d := (hf t ht).fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp_add_left,add_zero] at d
    exact d
  refine ⟨point f,?_,?_,?_⟩
  · intro t ht
    have hol := (a.hol m (f t)).congr (hf t ht).symm
    have shift : AnalyticAt ℝ (fun v => point f (t+v)) (t-t) := by simpa using hol
    simpa [Function.comp_def] using shift.comp (f := fun w => w-t) (analyticAt_id.sub analyticAt_const)
  · intro t ht b d
    rw [deriv t ht]
    exact a.constant m bal hn _ _ _
  · intro t ht
    rw [deriv t ht]
    exact bd (f t) trivial

end ThreeBody.ReturnRows.LocalLaw
