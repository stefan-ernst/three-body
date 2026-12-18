module

public import ThreeBody.ReturnMoving
import Mathlib.Tactic.Positivity

/-! TB-98. Every unit vector is detected by some future visit to the
launch patch. Compactness makes the detection threshold uniform. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open BlockArc PredictionTarget ReturnGroup Filter Topology Set Series Metric
open ShiftTest.Patch (lag)

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {x y : M} {k : ℕ}
  {P : Rows5} {B : Five → Matrix5} {G : Five → Z} {V : Set M}
  (m : Mesh p h S k)

namespace Mesh
include m

theorem chain (y : M) (j i : ℕ) (v : Z) :
    fderiv ℝ (samples p h (j+i)) y v =
      fderiv ℝ (samples p h j) (S^[i] y) (fderiv ℝ (samples p h i) y v) := by
  have d : DifferentiableAt ℝ (samples p h j) (samples p h i y) := by
    simp only [samples,m.along]
    exact (m.hol j _).differentiableAt
  rw [show samples p h (j+i) = samples p h j ∘ samples p h i from Function.iterate_add ..,
    fderiv_comp _ d (m.hol i y).differentiableAt,ContinuousLinearMap.comp_apply]
  simp only [samples,m.along]

theorem inject (y : M) (i : ℕ) (v : Z) (eq : fderiv ℝ (samples p h i) y v = 0) :
    v = 0 := by
  induction i with
  | zero => simpa [samples] using eq
  | succ i ih =>
    rw [add_comm,m.chain] at eq
    exact ih (m.nocollapse _ _ eq)

theorem detect [CompactSpace M] (minimal : ∀ y : M, DenseRange (fun j : ℕ => S^[j] y))
    {W : Set M} (hw : IsOpen W) (hx : x ∈ W) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (y : M) (v : Z), ∃ i : ℕ, S^[i] y ∈ W ∧
      ε * ‖v‖ ≤ ‖fderiv ℝ (samples p h i) y v‖ := by
  have compact := (isCompact_univ (X := M)).prod (isCompact_sphere (0:Z) 1)
  have small : ∀ᶠ ε : ℝ in 𝓝 0, ∀ z ∈ (univ : Set M) ×ˢ sphere (0:Z) 1,
      ∃ i : ℕ, S^[i] z.1 ∈ W ∧ ε < ‖fderiv ℝ (samples p h i) z.1 z.2‖ := by
    apply compact.eventually_forall_of_forall_eventually
    rintro ⟨y,v⟩ ⟨_,hv⟩
    obtain ⟨i,hi⟩ := (minimal y).mem_nhds (hw.mem_nhds hx)
    have ne : 0 < ‖fderiv ℝ (samples p h i) y v‖ := norm_pos_iff.mpr fun e => by
      have h := m.inject y i v e
      simp [h] at hv
    have cd : Continuous (fun y : M => fderiv ℝ (samples p h i) y.val) :=
      continuous_iff_continuousAt.mpr fun b =>
        (m.hol i b).fderiv.continuousAt.comp continuous_subtype_val.continuousAt
    have c : Continuous (fun z : ℝ × M × Z =>
        ‖fderiv ℝ (samples p h i) z.2.1.val z.2.2‖) :=
      ((cd.comp continuous_snd.fst).clm_apply continuous_snd.snd).norm
    have t := ((m.cont.iterate i).comp (continuous_snd (X := ℝ) (Y := M × Z)).fst).tendsto
      (0,y,v)
    filter_upwards [t.eventually (hw.mem_nhds hi),
      continuous_fst.continuousAt.eventually_lt c.continuousAt ne] with z hz lt
    exact ⟨i,hz,lt⟩
  obtain ⟨ε,pos,hit⟩ := small.exists_gt
  refine ⟨ε,pos,fun y v => ?_⟩
  by_cases e : v = 0
  · obtain ⟨i,hi⟩ := (minimal y).mem_nhds (hw.mem_nhds hx)
    exact ⟨i,hi,by simp [e]⟩
  have n := norm_pos_iff.mpr e
  have unit : ‖v‖⁻¹ • v ∈ sphere (0:Z) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ n.ne']
  obtain ⟨i,hi,le⟩ := hit (y,‖v‖⁻¹ • v) ⟨trivial,unit⟩
  simp only [map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr n.le),← div_eq_inv_mul] at le
  exact ⟨i,hi,(lt_div_iff₀ n).mp le |>.le⟩

end Mesh

namespace Frame

def bridge (P : Rows5) (B : Five → Matrix5) (G : Five → Z) (x : M) (z : M × M) :=
  (fderiv ℝ G (obs P x z.2)).comp ((B (obs P x z.2)).comp ((dual B (obs P x z.1)).comp P))

variable (a : Frame p h S x P B G V)
include a

theorem bounded : ∃ (W : Set M) (C : ℝ), IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧ 0 < C ∧
    ∀ y ∈ W, ∀ z ∈ W, ‖bridge P B G x (y,z)‖ ≤ C := by
  have inv : AnalyticAt ℝ Ring.inverse (B (obs P x x)) := by
    rw [obs_zero,a.base]; exact analyticAt_inverse (𝕜 := ℝ) (1 : Matrix5ˣ)
  have c := obs_cont P x
  have ci : ContinuousAt (dual B) (obs P x x) := (inv.comp (a.field x a.start)).continuousAt
  have src : ContinuousAt (fun z : M × M => dual B (obs P x z.1)) (x,x) :=
    ci.tendsto.comp ((c.tendsto x).comp (continuous_fst.tendsto (x,x)))
  have dst : ContinuousAt (fun z : M × M => B (obs P x z.2)) (x,x) :=
    (a.field x a.start).continuousAt.tendsto.comp ((c.tendsto x).comp (continuous_snd.tendsto (x,x)))
  have back : ContinuousAt (fun z : M × M => fderiv ℝ G (obs P x z.2)) (x,x) :=
    (a.back x a.start).fderiv.continuousAt.tendsto.comp
      ((c.tendsto x).comp (continuous_snd.tendsto (x,x)))
  have cont : ContinuousAt (bridge P B G x) (x,x) :=
    back.clm_comp (dst.clm_comp (src.clm_comp (continuousAt_const (y := P))))
  obtain ⟨U,hu,T,ht,sub⟩ := mem_nhds_prod_iff.mp
    (cont.norm.eventually (gt_mem_nhds (lt_add_one _)))
  obtain ⟨W,le,op,mem⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (a.opened.mem_nhds a.start) (inter_mem hu ht))
  exact ⟨W,‖bridge P B G x (x,x)‖ + 1,op,mem,fun _ h => (le h).1,by positivity,
    fun y hy z hz => le_of_lt (sub (show (y,z) ∈ U ×ˢ T from ⟨(le hy).2.1,(le hz).2.2⟩))⟩

include m

theorem transport (dense : DenseRange (fun j : ℕ => S^[j] x)) (j : ℕ)
    (hy : y ∈ V) (hz : S^[j] y ∈ V) {v : Z} (vel : Velocity y v) :
    fderiv ℝ (samples p h j) y v = bridge P B G x (y,S^[j] y) v := by
  obtain ⟨γ,t,ht,rfl,d⟩ := vel
  have c : ContinuousWithinAt γ (Icc 0 1) t := tendsto_subtype_rng.mpr d.continuousWithinAt
  have dc : HasDerivWithinAt (fun s => obs P x (γ s)) (P v) (Icc 0 1) t :=
    P.hasFDerivAt.comp_hasDerivWithinAt t (d.sub_const x.val)
  have dz : HasDerivWithinAt (fun s => obs P x (S^[j] (γ s)))
      (B (obs P x (S^[j] (γ t))) (dual B (obs P x (γ t)) (P v))) (Icc 0 1) t := by
    rw [← a.transfer m dense j hy hz]
    apply ((a.analytic m j hy).differentiableAt.hasFDerivAt.comp_hasDerivWithinAt t dc
      ).congr_of_eventuallyEq _ (a.value m j hy).symm
    filter_upwards [c.eventually (a.opened.mem_nhds hy)] with s hs
    exact (a.value m j hs).symm
  have full : HasDerivWithinAt (fun s => (S^[j] (γ s)).val)
      (bridge P B G x (γ t,S^[j] (γ t)) v) (Icc 0 1) t := by
    apply ((a.back _ hz).differentiableAt.hasFDerivAt.comp_hasDerivWithinAt t dz
      ).congr_of_eventuallyEq _ (a.read _ hz).symm
    filter_upwards [c.eventually ((m.cont.iterate j).continuousAt.eventually
      (a.opened.mem_nhds hz))] with s hs
    exact (a.read _ hs).symm
  have der := (m.hol j (γ t)).differentiableAt.hasFDerivAt.comp_hasDerivWithinAt t d
  simp only [Function.comp_def,m.along] at der
  have uniq := uniqueDiffOn_Icc zero_lt_one t ht
  exact (der.derivWithin uniq).symm.trans (full.derivWithin uniq)

theorem velocity [CompactSpace M] (minimal : ∀ y : M, DenseRange (fun j : ℕ => S^[j] y)) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ y in 𝓝 x, ∀ j : ℕ, ∀ v, Velocity y v →
      ‖fderiv ℝ (samples p h j) y v‖ ≤ D * ‖v‖ := by
  obtain ⟨W,C,op,mem,sub,pos,bd⟩ := a.bounded
  obtain ⟨ε,he,hit⟩ := m.detect minimal op mem
  refine ⟨C/ε,by positivity,?_⟩
  filter_upwards [op.mem_nhds mem] with y hy
  intro j v hv
  obtain ⟨i,hi,le⟩ := hit (S^[j] y) (fderiv ℝ (samples p h j) y v)
  rw [← Function.iterate_add_apply] at hi
  rw [← m.chain,a.transport m (minimal x) _ (sub hy) (sub hi) hv] at le
  rw [div_mul_eq_mul_div,le_div_iff₀' he]
  exact le.trans (((bridge P B G x _).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (bd y hy _ hi) (norm_nonneg _)))

end Frame
end ThreeBody.ReturnRows
