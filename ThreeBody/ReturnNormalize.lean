module

public import ThreeBody.ReturnGerm

/-! TB-98. Normalize the supplied readings only on velocities of
carrier curves. The projected matrix is invertible near launch
without assuming the projection fills a ball. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open BlockArc PredictionTarget ReturnGroup Filter Topology Set Mixed

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {x y z : M} {k : ℕ}
  {A : Z → Rows5} {D : Five → Matrix5} {V : Set M} {G : Five → Z} {L : ℝ}

structure NormalRows (S : M → M) (x : M) (A : Z → Rows5) (D : Five → Matrix5)
    (G : Five → Z) (V : Set M) : Prop where
  cut : Cut S x (A x)
  opened : IsOpen V
  start : x ∈ V
  base : D 0 = 1
  hol : AnalyticAt ℝ (dual D) 0
  field : ∀ y ∈ V, ContinuousAt D (obs (A x) x y)
  inv : ∀ y ∈ V, ContinuousAt (dual D) (obs (A x) x y)
  unit : ∀ y ∈ V, IsUnit (D (obs (A x) x y))
  read : ∀ y ∈ V, G (obs (A x) x y) = y.val
  back : ∀ y ∈ V, AnalyticAt ℝ G (obs (A x) x y)
  value : ∀ y ∈ V, ∀ v, Velocity y v → D (obs (A x) x y) (A x v) = A y v

theorem Cut.normalize (cut : Cut S x (A x)) (R : Rotation S x) (hol : AnalyticAt ℝ A x.val) :
    ∃ D G V, NormalRows S x A D G V := by
  let P := A x
  obtain ⟨G,back,center,read⟩ := cut.inverse R (observe_hol P x) (observe_zero P x)
    (observe_deriv P x)
  let D (t : Five) : Matrix5 := 1 + (A (G t) - P).comp (fderiv ℝ G t)
  have base : D 0 = 1 := by simp [D,center,P]
  have ha : AnalyticAt ℝ A (G 0) := by rw [center]; exact hol
  have hd : AnalyticAt ℝ D 0 := analyticAt_const.add
    (((ContinuousLinearMap.compL ℝ Five Z Five).analyticAt_bilinear _).comp
      (f := fun t => (A (G t) - P,fderiv ℝ G t)) (((ha.comp back).sub analyticAt_const).prod
        back.fderiv))
  have inv : AnalyticAt ℝ Ring.inverse (D 0) := by
    rw [base]; exact analyticAt_inverse (𝕜 := ℝ) (1 : Matrix5ˣ)
  have hi : AnalyticAt ℝ (dual D) 0 := inv.comp hd
  have t := (obs_cont P x).tendsto x
  rw [obs_zero] at t
  have units := hd.continuousAt.eventually (Units.isOpen.eventually_mem
    (show IsUnit (D 0) by rw [base]; exact isUnit_one))
  obtain ⟨V,sub,op,mem⟩ := mem_nhds_iff.mp (read.and (t.eventually
    (back.eventually_analyticAt.and (hd.eventually_analyticAt.and
      (hi.eventually_analyticAt.and units)))))
  have eq (y : M) (hy : y ∈ V) : G (obs P x y) = y.val := (sub hy).1
  refine ⟨D,G,V,cut,op,mem,base,hi,fun _ h => (sub h).2.2.1.continuousAt,
    fun _ h => (sub h).2.2.2.1.continuousAt,fun _ h => (sub h).2.2.2.2,eq,
    fun _ h => (sub h).2.1,?_⟩
  rintro _ hy v ⟨γ,s,hs,rfl,d⟩
  have c : ContinuousWithinAt γ (Icc 0 1) s := tendsto_subtype_rng.mpr d.continuousWithinAt
  have dc : HasDerivWithinAt (fun t => obs P x (γ t)) (P v) (Icc 0 1) s :=
    P.hasFDerivAt.comp_hasDerivWithinAt s (d.sub_const x.val)
  have dg : AnalyticAt ℝ G (obs P x (γ s)) := (sub hy).2.1
  have de : HasDerivWithinAt (fun t => (γ t).val)
      (fderiv ℝ G (obs P x (γ s)) (P v)) (Icc 0 1) s :=
    (dg.differentiableAt.hasFDerivAt.comp_hasDerivWithinAt s dc).congr_of_eventuallyEq
      ((c.eventually (op.mem_nhds hy)).mono fun _ h => (eq _ h).symm) (eq _ hy).symm
  have uniq := uniqueDiffOn_Icc zero_lt_one s hs
  have e := (de.derivWithin uniq).symm.trans (d.derivWithin uniq)
  change D (obs P x (γ s)) (P v) = _
  simp only [D,add_apply,one_apply_eq_self,ContinuousLinearMap.comp_apply,e,eq _ hy,sub_apply]
  exact add_sub_cancel _ _

namespace NormalRows
variable (a : NormalRows S x A D G V) (m : Mesh p h S k) (R : Rotation S x)
  (carry : Carries p h S A) (paths : Paths M L) (hl : 1 ≤ L)

include a m R carry paths hl

theorem send (hy : y ∈ V) (hz : z ∈ V) {v : ℕ → M} {j : ℕ → ℕ} {u : Five}
    (t : Tendsto v atTop (𝓝 y)) (s : Tendsto (fun n => S^[j n] y) atTop (𝓝 z))
    (lim : Tendsto (fun n => scale n • (obs (A x) x (v n) - obs (A x) x y)) atTop (𝓝 u)) :
    Tendsto (fun n => S^[j n] (v n)) atTop (𝓝 z) ∧
    Tendsto (fun n => scale n • (obs (A x) x (S^[j n] (v n)) - obs (A x) x (S^[j n] y)))
      atTop (𝓝 (dual D (obs (A x) x z) (D (obs (A x) x y) u))) := by
  let P := A x
  have read := (eventually_mem_set.mpr (a.opened.mem_nhds hy)).mono a.read
  obtain ⟨γ,w,C,hc,left,right,src,der⟩ := ShiftTest.Patch.segment hl
    (Eventually.of_forall fun b => paths b y) t (a.back y hy) read lim
  have dst : Tendsto (fun q : ℕ × ℝ => S^[j q.1] (γ q.1 q.2)) strip (𝓝 z) := by
    let _ := R.group
    let _ := R.topological
    have l := ((Mixed.start s).sub (tendsto_const_nhds (x := y))).add src
    rw [sub_add_cancel] at l
    refine l.congr' (Eventually.of_forall fun q => ?_)
    rw [← R.shift (j q.1) y]
    change S^[j q.1] x + y - y + γ q.1 q.2 = _
    rw [add_sub_cancel_right]
    exact R.shift _ _
  refine ⟨by simpa only [right] using! finish dst,?_⟩
  let c (n : ℕ) (s : ℝ) := obs P x (γ n s)
  let d (n : ℕ) (s : ℝ) := obs P x (S^[j n] (γ n s))
  let T (n : ℕ) (s : ℝ) := (dual D (d n s)).comp (D (c n s))
  let N := (dual D (obs P x z)).comp (D (obs P x y))
  have cp : Continuous (fun b : Matrix5 × Matrix5 => b.1.comp b.2) :=
    continuous_fst.clm_comp continuous_snd
  have bound : Tendsto (fun q : ℕ × ℝ => (1:ℝ) • T q.1 q.2) strip (𝓝 N) := by
    simpa only [one_smul] using! (cp.tendsto _).comp
      (((a.inv z hz).tendsto.comp (((obs_cont P x).tendsto _).comp dst)).prodMk_nhds
        ((a.field y hy).tendsto.comp (((obs_cont P x).tendsto _).comp src)))
  have diff : ∀ᶠ q in strip,
      HasDerivWithinAt (c q.1) (P (w q.1 q.2)) (Icc 0 1) q.2 ∧
      HasDerivWithinAt (d q.1) (T q.1 q.2 (P (w q.1 q.2))) (Icc 0 1) q.2 ∧
      ‖scale q.1 • P (w q.1 q.2)‖ ≤ C := by
    have time : ∀ᶠ q in strip, q.2 ∈ Icc (0:ℝ) 1 :=
      eventually_prod_principal_iff.mpr (Eventually.of_forall fun _ _ h => h)
    filter_upwards [der,src.eventually (a.opened.mem_nhds hy),dst.eventually (a.opened.mem_nhds hz),
      time] with q hq e f hs
    obtain ⟨u,du,eq⟩ := carry.along m (γ := γ q.1) hs hq.1 (j q.1)
    refine ⟨P.hasFDerivAt.comp_hasDerivWithinAt _ (hq.1.sub_const x.val),?_,hq.2⟩
    have ev := a.value _ e _ ⟨γ q.1,_,hs,rfl,hq.1⟩
    have fv := a.value _ f _ ⟨S^[j q.1] ∘ γ q.1,_,hs,rfl,du⟩
    unfold T c d P
    rw [ContinuousLinearMap.comp_apply,ev,← eq,← fv,undo_left (a.unit _ f)]
    exact P.hasFDerivAt.comp_hasDerivWithinAt _ (du.sub_const x.val)
  have l := (finish (integrate (w := fun n s => P (w n s)) (μ := fun _ => 1) hc diff bound)).add
    ((N.continuous.tendsto _).comp lim)
  simpa only [Function.comp_def,one_smul,d,c,left,right,P,sub_add_cancel,zero_add] using! l

end NormalRows
end ThreeBody.ReturnRows
