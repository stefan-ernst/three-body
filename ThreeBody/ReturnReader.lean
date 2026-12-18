module

public import ThreeBody.ReturnVelocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-98. Translate a short path by returning iterates. The
primitive is only used at the two ends of the iterate; the
intermediate mesh steps need only preserve velocity readings. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open BlockArc PredictionTarget ReturnGroup Filter Topology Metric Set

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {x : M} {k : ℕ}
  {A : Z → Rows5} {Q : Z → Five} {L : ℝ} {R : Rotation S x}

def LocalSum (R : Rotation S x) (Q : Z → Five) : Prop :=
  ∀ᶠ z : M × M in 𝓝 (x,x), Q (R.add z.1 z.2) = Q z.1 + Q z.2

def Links (x : M) (L : ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, ∃ (γ : ℝ → M) (u : ℝ → Z), γ 0 = x ∧ γ 1 = y ∧
    ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun s => (γ s).val) (u t) (Icc 0 1) t ∧
      ‖u t‖ ≤ L * dist y x

theorem short_links (paths : Links x L) (hl : 1 ≤ L)
    {V : Set M} (near : V ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∃ (γ : ℝ → M) (u : ℝ → Z), γ 0 = x ∧ γ 1 = y ∧
      ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ V ∧ HasDerivWithinAt (fun s => (γ s).val) (u t) (Icc 0 1) t := by
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp near
  have hp := zero_lt_one.trans_le hl
  filter_upwards [ball_mem_nhds x (div_pos he hp),paths] with y hy link
  obtain ⟨γ,u,left,right,path⟩ := link
  refine ⟨γ,u,left,right,fun t ht => ⟨sub ?_,(path t ht).1⟩⟩
  have le := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t => (γ t).val) (f' := u) (fun s hs => (path s hs).1)
    (fun s hs => (path s (Ico_subset_Icc_self hs)).2) t ht
  rw [left,sub_zero,← dist_eq_norm] at le
  apply le.trans_lt
  apply (mul_le_of_le_one_right (by positivity) ht.2).trans_lt
  rw [mul_comm]
  exact (lt_div_iff₀ hp).mp (mem_ball.mp hy)

theorem short_paths (paths : Paths M L) (hl : 1 ≤ L)
    {V : Set M} (near : V ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∃ (γ : ℝ → M) (u : ℝ → Z), γ 0 = x ∧ γ 1 = y ∧
      ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ V ∧ HasDerivWithinAt (fun s => (γ s).val) (u t) (Icc 0 1) t :=
  short_links (Eventually.of_forall fun y => paths y x) hl near

theorem Carries.localSum (a : Carries p h S A) (m : Mesh p h S k) (R : Rotation S x)
    (paths : Paths M L) (hl : 1 ≤ L) (zero : Q x = 0)
    (der : ∀ᶠ z in 𝓝 x.val, HasFDerivAt Q (A z) z) : LocalSum R Q := by
  have d := (continuous_subtype_val.tendsto x).eventually der
  have t : Tendsto (fun z : M × M => R.add z.1 z.2) (𝓝 (x,x)) (𝓝 x) := by
    simpa only [Function.uncurry_apply_pair,R.zero] using! R.joint.tendsto (x,x)
  obtain ⟨U,hu,V,hv,ok⟩ := mem_nhds_prod_iff.mp (t.eventually d)
  have source := short_paths paths hl (inter_mem hv d)
  have apply (y : M) (hy : ∃ (γ : ℝ → M) (u : ℝ → Z), γ 0 = x ∧ γ 1 = y ∧
      ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ V ∩ {w : M | HasFDerivAt Q (A w) w.val} ∧
        HasDerivWithinAt (fun s => (γ s).val) (u t) (Icc 0 1) t)
      (i : ℕ) (hi : S^[i] x ∈ U) : Q (S^[i] y) = Q (S^[i] x) + Q y := by
    obtain ⟨γ,u,left,right,path⟩ := hy
    let f (s : ℝ) := Q (S^[i] (γ s)) - Q (γ s)
    have diff (s) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivWithinAt f 0 (Icc 0 1) s := by
      obtain ⟨⟨mem,dq⟩,dv⟩ := path s hs
      obtain ⟨w,dw,eq⟩ := a.along m (γ := γ) hs dv i
      have endpt : HasFDerivAt Q (A (S^[i] (γ s))) (S^[i] (γ s)).val := by
        rw [← R.shift i]
        exact ok (show (S^[i] x,γ s) ∈ U ×ˢ V from ⟨hi,mem⟩)
      have ds := (endpt.comp_hasDerivWithinAt s dw).sub
        ((show HasFDerivAt Q (A (γ s)) (γ s).val from dq).comp_hasDerivWithinAt s dv)
      rw [eq,sub_self] at ds
      exact ds
    have bound := norm_image_sub_le_of_norm_deriv_le_segment_01' diff
      (fun _ _ => (norm_zero (E := Five)).le)
    have same := sub_eq_zero.mp (norm_le_zero_iff.mp bound)
    simp only [f,right,left,zero,sub_zero] at same
    exact sub_eq_iff_eq_add.mp same
  have both := (continuous_fst.tendsto (x,x)).eventually
    ((eventually_eventually_nhds.mpr hu).and d)
  filter_upwards [both,(continuous_snd.tendsto (x,x)).eventually source,t.eventually d]
    with z hz hy add
  obtain ⟨n,_,lim⟩ := lateVisits R z.1
  have input := hz.2.continuousAt.tendsto.comp ((continuous_subtype_val.tendsto _).comp lim)
  have move := (R.joint.tendsto (z.1,z.2)).comp (lim.prodMk_nhds tendsto_const_nhds)
  have out := add.continuousAt.tendsto.comp ((continuous_subtype_val.tendsto _).comp move)
  refine tendsto_nhds_unique_of_eventuallyEq out (input.add_const (Q z.2)) ?_
  filter_upwards [lim.eventually hz.1] with j hj
  change Q (R.add (S^[n j] x) z.2) = Q (S^[n j] x) + Q z.2
  rw [R.shift]
  exact apply z.2 hy _ hj

end ThreeBody.ReturnRows
