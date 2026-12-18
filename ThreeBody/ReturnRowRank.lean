module

public import ThreeBody.ReturnSpan
import Mathlib.Tactic.Positivity

/-! TB-98. Continuous rows may be checked just on the orbit.
Eventual joint rank replaces long-time estimates. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open BlockArc PredictionTarget ReturnGroup Filter Topology Metric Set Module

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {x : M} {k : ℕ}
  {A : Z → Rows5} {n : ℕ} {g : Z → Fin n → ℝ}

structure OrbitRows (p : Body → ℚ) (h : ℚ) (S : M → M) (x : M)
    (A : Z → Rows5) (g : Z → Fin n → ℝ) : Prop where
  dense : DenseRange (fun i : ℕ => S^[i] x)
  cont : Continuous (fun y : M => A y.val)
  smooth : ContDiff ℝ 1 g
  initial : g x.val = 0
  cofactor : ∃ U : Z → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ), Continuous U ∧
    ∀ z : Z, fderiv ℝ g z (field (fun i => (p i:ℝ)) z) = U z (g z)
  rank : ∀ y z : M, finrank ℝ (fderiv ℝ g y).range = finrank ℝ (fderiv ℝ g z).range
  step : ∀ i : ℕ, ∀ v : Z, fderiv ℝ g (S^[i] x) v = 0 →
    A (S (S^[i] x)) (fderiv ℝ (realStep p h) (S^[i] x) v) = A (S^[i] x) v

def Joint (A : Z → Rows5) (g : Z → Fin n → ℝ) (y : Z) : Prop :=
  ∀ v, A y v = 0 → fderiv ℝ g y v = 0 → v = 0

private def cone (M : Set Z) : Set (M × Z) :=
  closure {z | ∃ (t : ℝ) (v : Z), Velocity z.1 v ∧ z.2 = t • v}

private def push (p : Body → ℚ) (h : ℚ) (S : M → M) (z : M × Z) : M × Z :=
  (S z.1, fderiv ℝ (realStep p h) z.1 z.2)

private theorem Mesh.nocollapse (m : Mesh p h S k) (y : M) (v : Z)
    (eq : fderiv ℝ (realStep p h) y v = 0) : v = 0 := by
  have back : AnalyticAt ℝ (realStep p (-h)) (realStep p h y) := by
    rw [m.step]; exact analyticStep (opposite m.safe) (m.small _).le
  have chain := back.differentiableAt.hasFDerivAt.comp y.val
    (analyticStep m.safe (m.small y).le).differentiableAt.hasFDerivAt
  have e := chain.unique ((hasFDerivAt_id (𝕜 := ℝ) y.val).congr_of_eventuallyEq (m.retract y))
  simpa only [ContinuousLinearMap.comp_apply,eq,map_zero,ContinuousLinearMap.id_apply] using
    (DFunLike.congr_fun e v).symm

namespace OrbitRows
variable (a : OrbitRows p h S x A g) (m : Mesh p h S k)
include a

theorem nearby (joint : Joint A g x.val) : ∀ᶠ y in 𝓝 x, Joint A g y.val := by
  let f (z : M × Z) := ‖A z.1 z.2‖ + ‖fderiv ℝ g z.1 z.2‖
  have cf : Continuous f := ((a.cont.comp continuous_fst).clm_apply continuous_snd).norm.add
    (((a.smooth.continuous_fderiv (by norm_num)).comp
      (continuous_subtype_val.comp continuous_fst)).clm_apply continuous_snd).norm
  have near : ∀ᶠ y in 𝓝 x, ∀ v ∈ sphere (0:Z) 1, f (y,v) ≠ 0 := by
    apply (isCompact_sphere (0:Z) 1).eventually_forall_of_forall_eventually
    intro v hv
    apply cf.continuousAt.eventually_ne
    intro eq
    obtain ⟨l,r⟩ := (add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _)).mp eq
    have e := joint v (norm_eq_zero.mp l) (norm_eq_zero.mp r)
    simp [e] at hv
  filter_upwards [near] with y hy
  intro v l r
  by_contra z
  apply hy (‖v‖⁻¹ • v)
  · rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr z)]
  simp [f,l,r]

include m

theorem fixed (y : M) : g y.val = 0 := by
  obtain ⟨U,cu,law⟩ := a.cofactor
  apply a.dense.induction_on y (p := fun z => g z.val = 0)
    (isClosed_eq (a.smooth.continuous.comp continuous_subtype_val) continuous_const)
  intro i
  induction i with
  | zero => exact a.initial
  | succ i ih =>
    rw [Function.iterate_succ_apply',← m.step]
    exact ReturnCell.preserve m.safe (m.small _).le ih
      (a.smooth.differentiable (by norm_num)) U cu law

theorem carries : Carries p h S A := by
  intro y v hv
  have ker := hv.kernel (a.fixed m) (a.smooth.differentiable (by norm_num) _)
  have cg := (a.smooth.continuous_fderiv (by norm_num)).comp
    (continuous_subtype_val (p := fun z => z ∈ M))
  obtain ⟨w,e,cw,near⟩ := section_at _ cg a.rank y v ker
  have cd : ContinuousAt (fun z : M => fderiv ℝ (realStep p h) z.val) y :=
    (analyticStep m.safe (m.small y).le).fderiv.continuousAt.comp continuous_subtype_val.continuousAt
  have left := (a.cont.comp m.cont).continuousAt.clm_apply (cd.clm_apply cw)
  have right := a.cont.continuousAt.clm_apply cw
  rw [← e]
  by_contra bad
  obtain ⟨_,⟨i,rfl⟩,mem,ne⟩ :=
    ((mem_closure_iff_frequently.mp (a.dense y)).and_eventually
      (near.and ((left.sub right).eventually_ne (sub_ne_zero.mpr bad)))).exists
  exact ne (sub_eq_zero.mpr (a.step i _ mem))

private theorem coneStep (z : M × Z) (hz : z ∈ cone M) :
    fderiv ℝ g z.1 z.2 = 0 ∧ push p h S z ∈ cone M ∧
    A (push p h S z).1 (push p h S z).2 = A z.1 z.2 := by
  have cd : Continuous (fun y : M => fderiv ℝ (realStep p h) y.val) :=
    continuous_iff_continuousAt.mpr fun y =>
      (analyticStep m.safe (m.small y).le).fderiv.continuousAt.comp continuous_subtype_val.continuousAt
  have cp : Continuous (push p h S) :=
    (m.cont.comp continuous_fst).prodMk ((cd.comp continuous_fst).clm_apply continuous_snd)
  have ca : Continuous (fun z : M × Z => A z.1 z.2) :=
    (a.cont.comp continuous_fst).clm_apply continuous_snd
  have cg : Continuous (fun z : M × Z => fderiv ℝ g z.1 z.2) :=
    ((a.smooth.continuous_fderiv (by norm_num)).comp
      (continuous_subtype_val.comp continuous_fst)).clm_apply continuous_snd
  refine closure_minimal ?_ ((isClosed_eq cg continuous_const).inter
    ((isClosed_closure.preimage cp).inter (isClosed_eq (ca.comp cp) ca))) hz
  rintro ⟨y,w⟩ ⟨t,v,hv,e⟩
  change w = t • v at e
  subst w
  have ker := hv.kernel (a.fixed m) (a.smooth.differentiable (by norm_num) _)
  have eq := a.carries m y v hv
  refine ⟨by simp [ker],?_,by simp [push,eq]⟩
  refine subset_closure ⟨t,fderiv ℝ (realStep p h) y.val v,?_,by simp [push]⟩
  obtain ⟨γ,s,hs,rfl,d⟩ := hv
  refine ⟨S ∘ γ,s,hs,rfl,?_⟩
  simpa only [Function.comp_def,m.step] using!
    (analyticStep m.safe (m.small (γ s)).le).differentiableAt.hasFDerivAt.comp_hasDerivWithinAt s d

private theorem detect (i : ℕ) (y : M) (v : Z) (hz : (y,v) ∈ cone M)
    (hit : Joint A g (S^[i] y).val) (zero : A y v = 0) : v = 0 := by
  induction i generalizing y v with
  | zero => exact hit v zero (a.coneStep m (y,v) hz).1
  | succ i ih =>
    obtain ⟨_,next,eq⟩ := a.coneStep m (y,v) hz
    rw [Function.iterate_succ_apply] at hit
    apply m.nocollapse y v
    exact ih (S y) _ next hit (eq.trans zero)

theorem comparable [CompactSpace M]
    (reach : ∀ y : M, ∃ i : ℕ, Joint A g (S^[i] y).val) : ComparableRows M A := by
  let f (z : M × Z) := ‖A z.1 z.2‖
  have cf : Continuous f := ((a.cont.comp continuous_fst).clm_apply continuous_snd).norm
  have compact := ((isCompact_univ (X := M)).prod (isCompact_sphere (0:Z) 1)).inter_right
    (show IsClosed (cone M) from isClosed_closure)
  have nz : ∀ z ∈ ((univ : Set M) ×ˢ sphere (0:Z) 1) ∩ cone M, f z ≠ 0 := by
    rintro ⟨y,v⟩ ⟨⟨_,hv⟩,mem⟩ eq
    obtain ⟨i,hit⟩ := reach y
    have e := a.detect m i y v mem hit (norm_eq_zero.mp eq)
    simp [e] at hv
  obtain ⟨B,low⟩ := compact.exists_bound_of_continuousOn (cf.continuousOn.inv₀ nz)
  obtain ⟨D,high⟩ := isCompact_univ.exists_bound_of_continuousOn a.cont.continuousOn
  let C := max 0 (max B D)
  refine ⟨C,le_max_left _ _,fun y v hv => ⟨?_,?_⟩⟩
  · by_cases z : v = 0
    · simp [z]
    have pos := norm_pos_iff.mpr z
    have mem (t : ℝ) : (y,t • v) ∈ cone M := subset_closure ⟨t,v,hv,rfl⟩
    obtain ⟨i,hit⟩ := reach y
    have ap := norm_pos_iff.mpr (show A y v ≠ 0 from fun e =>
      z (a.detect m i y v (by simpa using mem 1) hit e))
    have unit : ‖v‖⁻¹ • v ∈ sphere (0:Z) 1 := by
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ pos.ne']
    have b := low (y,‖v‖⁻¹ • v) ⟨⟨trivial,unit⟩,mem _⟩
    simp only [Pi.inv_apply,f,map_smul,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr pos.le),mul_inv_rev,inv_inv] at b
    rw [Real.norm_of_nonneg (by positivity)] at b
    apply (div_le_iff₀ ap).mp
    rw [div_eq_inv_mul]
    exact b.trans ((le_max_left B D).trans (le_max_right _ _))
  exact ((A y).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    ((high y trivial).trans ((le_max_right B D).trans (le_max_right _ _))) (norm_nonneg _))

theorem reach_iff [CompactSpace M] {L : ℝ} (paths : Paths M L) (joint : Joint A g x.val) :
    (∀ y : M, ∃ i : ℕ, Joint A g (S^[i] y).val) ↔
      ∀ y : M, DenseRange (fun i : ℕ => S^[i] y) := by
  constructor
  · intro reach y
    obtain ⟨R⟩ := (a.carries m).action m paths a.dense (a.comparable m reach)
    exact denseFrom R y
  exact fun dense y => (dense y).mem_nhds (a.nearby joint)

end OrbitRows
end ThreeBody.ReturnRows
