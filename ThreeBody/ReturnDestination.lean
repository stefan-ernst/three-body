module

public import ThreeBody.ReturnFrame

/-! TB-98. Five pushed secants determine a germ. A future visit
and the signed inverse then express each decoded derivative column
as a local analytic function of the source and destination. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open BlockArc PredictionTarget Filter Topology Set Series
open ShiftTest.Patch (lag)

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {x y : M} {k : ℕ}
  {P : Rows5} {B : Five → Matrix5} {G : Five → Z} {V : Set M}
  (a : Frame p h S x P B G V) (m : Mesh p h S k)

include m in
theorem Mesh.reverse_hol (i : ℕ) (y : M) :
    AnalyticAt ℝ (samples p (-h) i) (S^[i] y).val := by
  induction i generalizing y with
  | zero => exact analyticAt_id
  | succ i ih =>
    unfold samples
    rw [Function.iterate_succ_apply,Function.iterate_succ']
    apply AnalyticAt.comp _ (ih (S y))
    rw [samples,← m.along,(m.rewind (S y) i).self_of_nhds]
    exact analyticStep (opposite m.safe) (m.small _).le

namespace Frame
include a m

theorem identify {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : Five → E} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (eq : ∀ᶠ z in 𝓝 x, ∀ l : ℕ, S^[l] x = z → f (obs P x z) = g (obs P x z)) :
    f =ᶠ[𝓝 0] g := by
  obtain ⟨W,sub,op,hx⟩ := mem_nhds_iff.mp
    ((eventually_mem_set.mpr (a.opened.mem_nhds a.start)).and eq)
  apply Eventually.mono (ShiftTest.Patch.unique_of_axes (hf.sub hg) op hx
    (fun j hj => sub_eq_zero.mpr ((sub hj).2 j rfl)) _) (fun _ h => sub_eq_zero.mp h)
  intro j hj
  refine ⟨_,a.unit _ (sub hj).1,fun b => ?_⟩
  obtain ⟨i,s,_,t,lim⟩ := a.axes b
  refine ⟨fun n => j+i n,s,?_,?_⟩
  · simpa only [Function.iterate_add_apply,Function.comp_def] using!
      ((m.cont.iterate j).tendsto x).comp t
  simpa only [Function.iterate_add_apply] using! a.push m j (sub hj).1 t lim

theorem germs (j : ℕ) (hj : S^[j] x ∈ V) :
    let L := lag p h P x G j
    samples p h j ∘ G =ᶠ[𝓝 0] G ∘ L ∧
    ∀ᶠ w in 𝓝 0, ∀ u, fderiv ℝ L w u = B (L w) (dual B w u) := by
  let L := lag p h P x G j
  have back := a.back _ a.start
  have src := a.field _ a.start
  have hol := a.analytic m j a.start
  have zero := a.value m j a.start
  have start := a.read _ a.start
  rw [obs_zero] at back src hol zero start
  have hit := (eventually_mem_set.mpr (a.opened.mem_nhds a.start)).and
    (((m.cont.iterate j).tendsto x).eventually (a.opened.mem_nhds hj))
  constructor
  · apply a.identify m (AnalyticAt.comp _ back) (AnalyticAt.comp _ hol)
    · filter_upwards [hit] with z hz
      intro _ _
      simp only [samples,Function.comp_apply,a.read _ hz.1,m.along,a.value m j hz.1,
        a.read _ hz.2]
    · rw [start]; exact m.hol j x
    · rw [zero]; exact a.back _ hj
  have lhs : AnalyticAt ℝ (fun w => (fderiv ℝ L w).comp (B w)) 0 :=
    ((ContinuousLinearMap.compL ℝ Five Five Five).analyticAt_bilinear _).comp
      (f := fun w => (fderiv ℝ L w,B w)) (hol.fderiv.prod src)
  have rhs : AnalyticAt ℝ B (L 0) := by unfold L; rw [zero]; exact a.field _ hj
  have eq := a.identify m lhs (rhs.comp hol) (by
    filter_upwards [hit] with z hz
    rintro l rfl
    unfold L
    rw [Function.comp_apply,a.value m j hz.1]
    exact a.compose m j l hz.1 hz.2)
  filter_upwards [eq,src.continuousAt.eventually (Units.isOpen.eventually_mem
    (show IsUnit (B 0) by rw [a.base]; exact isUnit_one))] with w e unit
  intro u
  simpa only [L,Function.comp_apply,ContinuousLinearMap.comp_apply,undo_right unit] using!
    DFunLike.congr_fun e (dual B w u)

omit a m in
private theorem apply_hol {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : E → F →L[ℝ] H} {g : E → F} {z : E} (hf : AnalyticAt ℝ f z)
    (hg : AnalyticAt ℝ g z) : AnalyticAt ℝ (fun w => f w (g w)) z :=
  ((ContinuousLinearMap.id ℝ (F →L[ℝ] H)).analyticAt_bilinear _).comp
    (f := fun w => (f w,g w)) (hf.prod hg)

theorem destination (i : ℕ) (hi : S^[i] y ∈ V) (b : Fin 5) :
    ∃ A : Five × Z → Z, AnalyticAt ℝ A (0,y.val) ∧
      ∀ᶠ z in 𝓝 y, ∀ j : ℕ, S^[j] x = z →
        ∀ᶠ w in 𝓝 0, fderiv ℝ (samples p h j ∘ G) w (axis b) =
          A (w,samples p h j (G w)) := by
  let T := samples p (-h) i ∘ G
  let c (q : Five × Z) := observe P x (samples p h i q.2)
  have ht (z : M) (hz : S^[i] z ∈ V) : AnalyticAt ℝ T (obs P x (S^[i] z)) := by
    apply AnalyticAt.comp _ (a.back _ hz)
    rw [a.read _ hz]
    exact m.reverse_hol i z
  refine ⟨fun q => fderiv ℝ T (c q) (B (c q) (dual B q.1 (axis b))),?_,?_⟩
  · have hc : AnalyticAt ℝ c (0,y.val) :=
      ((P.analyticAt _).comp (((m.hol i y).comp (f := fun q : Five × Z => q.2)
        (x := (0,y.val)) analyticAt_snd).sub analyticAt_const))
    have e : c (0,y.val) = obs P x (S^[i] y) := by simp [c,samples,m.along,obs]
    have t := ht y hi
    have d := a.field _ hi
    rw [← e] at t d
    have inv : AnalyticAt ℝ Ring.inverse (B 0) := by
      rw [a.base]; exact analyticAt_inverse (𝕜 := ℝ) (1 : Matrix5ˣ)
    have src := a.field _ a.start
    rw [obs_zero] at src
    exact apply_hol (t.fderiv.comp hc) (apply_hol (d.comp hc)
      (apply_hol ((inv.comp src).comp (f := fun q : Five × Z => q.1)
        (x := (0,y.val)) analyticAt_fst) analyticAt_const))
  filter_upwards [((m.cont.iterate i).tendsto y).eventually (a.opened.mem_nhds hi)] with z hz
  rintro j rfl
  have hit : S^[i+j] x ∈ V := by rw [Function.iterate_add_apply]; exact hz
  obtain ⟨eq,der⟩ := a.germs m _ hit
  let L := lag p h P x G (i+j)
  have back := a.back _ a.start
  have start := a.read _ a.start
  have hol := a.analytic m (i+j) a.start
  have zero := a.value m (i+j) a.start
  rw [obs_zero] at back start hol zero
  have t := ((m.hol j x).continuousAt.tendsto.comp
    (show Tendsto G (𝓝 0) (𝓝 x.val) by rw [← start]; exact back.continuousAt))
  rw [m.along] at t
  have same : samples p h j ∘ G =ᶠ[𝓝 0] T ∘ L := by
    filter_upwards [eq,t.eventually (m.rewind _ i)] with w hw undo
    change (realStep p h)^[j] (G w) = (realStep p (-h))^[i] (G (L w))
    rw [show G (L w) = (realStep p h)^[i+j] (G w) from hw.symm,Function.iterate_add_apply]
    exact undo.symm
  have th : AnalyticAt ℝ T (L 0) := by
    unfold L; rw [zero,Function.iterate_add_apply]; exact ht _ hz
  filter_upwards [same.eventuallyEq_nhds,der,hol.eventually_analyticAt,
    hol.continuousAt.eventually th.eventually_analyticAt] with w hw dw dl dt
  have e : c (w,samples p h j (G w)) = L w := by
    simp only [c,L,lag,samples,Function.comp_apply,Function.iterate_add_apply]
  rw [hw.fderiv_eq,fderiv_comp w dt.differentiableAt dl.differentiableAt,
    ContinuousLinearMap.comp_apply,e,dw]

end Frame
end ThreeBody.ReturnRows
