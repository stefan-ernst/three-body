module

public import ThreeBody.ReturnBracket

/-! TB-98. Visits detect a whole analytic germ: differentiate
vanishing on visits along the rescaled sequences at each such base. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows.ShiftTest.Patch
open BlockArc PredictionTarget ReturnGroup Filter Topology Set Mixed

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {x : M} {k : ℕ}
  {P : Rows5} {B : Five → Matrix5} {i : Five → ℕ → ℕ} {V : Set M} {G : Five → Z}
  {L : ℝ} (b : Patch S x P B i G V) (m : Mesh p h S k) (R : Rotation S x)
  (paths : ∀ y ∈ V, Links y L) (hl : 1 ≤ L)

theorem unique_of_axes {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : Five → F} (hol : AnalyticAt ℝ f 0) (opened : IsOpen V) (start : x ∈ V)
    (zero : ∀ j : ℕ, S^[j] x ∈ V → f (obs P x (S^[j] x)) = 0)
    (dirs : ∀ j : ℕ, S^[j] x ∈ V → ∃ D : Matrix5, IsUnit D ∧ ∀ b,
      ∃ (r : ℕ → ℕ) (s : ℕ → ℝ), Tendsto (fun n => S^[r n] x) atTop (𝓝 (S^[j] x)) ∧
        Tendsto (fun n => s n • (obs P x (S^[r n] x) - obs P x (S^[j] x)))
          atTop (𝓝 (D (Pi.single b 1)))) :
    ∀ᶠ z in 𝓝 0, f z = 0 := by
  have t := (obs_cont P x).tendsto x
  rw [obs_zero] at t
  obtain ⟨U,sub,op,hx⟩ := mem_nhds_iff.mp ((eventually_mem_set.mpr (opened.mem_nhds start)).and
    (t.eventually hol.eventually_analyticAt))
  have vanish (n : ℕ) (j : ℕ) (hj : S^[j] x ∈ U) :
      iteratedFDeriv ℝ n f (obs P x (S^[j] x)) = 0 := by
    induction n generalizing j with
    | zero =>
      rw [← norm_eq_zero,norm_iteratedFDeriv_zero,zero _ (sub hj).1,norm_zero]
    | succ n ih =>
      let y := S^[j] x
      let a := obs P x y
      have hf : AnalyticAt ℝ f a := (sub hj).2
      have d := ((hf.contDiffAt (n := 1+n)).iteratedFDeriv_right
        (m := 1) (i := n) le_rfl).hasStrictFDerivAt_fderiv (by simp)
      apply ContinuousMultilinearMap.ext
      intro w
      rw [iteratedFDeriv_succ_apply_left]
      obtain ⟨D,unit,axes⟩ := dirs j (sub hj).1
      let L := fderiv ℝ (iteratedFDeriv ℝ n f) a
      have kill (b) : L (D (Pi.single b 1)) = 0 := by
        obtain ⟨r,s,t,lim⟩ := axes b
        have e := strict d (((obs_cont P x).tendsto y).comp t) tendsto_const_nhds lim
        apply tendsto_nhds_unique_of_eventuallyEq e tendsto_const_nhds
        filter_upwards [t.eventually (op.mem_nhds hj)] with l hl
        simp only [Function.comp_apply,y,a,ih j hj,ih _ hl,sub_zero,smul_zero]
      let u := Ring.inverse D (w 0)
      have exp : ∑ b, u b • (Pi.single b 1 : Five) = u := by
        funext k
        simp [Pi.single_apply,mul_ite]
      have h : L (w 0) = 0 := by
        have eq : D u = w 0 := by
          change (D * Ring.inverse D) (w 0) = _
          rw [Ring.mul_inverse_cancel _ unit]; rfl
        rw [← eq,← exp,map_sum,map_sum]
        simp only [map_smul,kill,smul_zero,Finset.sum_const_zero]
      rw [h]; rfl
  obtain ⟨q,r,series⟩ := hol
  filter_upwards [Metric.eball_mem_nhds (0:Five) series.r_pos] with z hz
  have all (n : ℕ) : iteratedFDeriv ℝ n f 0 = 0 := by
    simpa only [Function.iterate_zero_apply,obs_zero] using vanish n 0 hx
  have s := series.hasSum_iteratedFDeriv hz
  simp only [zero_add,all,zero_apply,smul_zero] at s
  exact s.unique hasSum_zero

include b R

theorem unique {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : Five → F} (hol : AnalyticAt ℝ f 0)
    (zero : ∀ j : ℕ, S^[j] x ∈ V → f (obs P x (S^[j] x)) = 0) :
    ∀ᶠ z in 𝓝 0, f z = 0 := by
  apply unique_of_axes hol b.opened b.start zero
  intro j hj
  refine ⟨_,b.unit _ hj,fun u => ?_⟩
  let v : Five := Pi.single u 1
  refine ⟨fun n => i v n+j,scale,?_,?_⟩
  · simpa only [Function.iterate_add_apply] using! b.test.arrive R v (S^[j] x)
  simpa only [Function.iterate_add_apply] using! b.inc _ hj j rfl v

include m paths hl

theorem closed : ∀ᶠ z in 𝓝 (0:Five), ∀ u v,
    fderiv ℝ (dual B) z u v = fderiv ℝ (dual B) z v u := by
  let flip := (ContinuousLinearMap.flipₗᵢ ℝ Five Five Five).toContinuousLinearEquiv.toContinuousLinearMap
  have d := b.test.inverse.fderiv
  have eq := b.unique R (d.sub ((flip.analyticAt _).comp d)) (by
    intro j hj
    apply sub_eq_zero.mpr
    exact ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v =>
      b.symmetry m R paths hl hj j rfl u v)
  filter_upwards [eq] with z hz
  intro u v
  exact DFunLike.congr_fun (DFunLike.congr_fun (sub_eq_zero.mp hz) u) v

theorem decoder : ∃ H F, Decoder S x P H F := by
  obtain ⟨H,hol,zero,d⟩ := analytic_primitive b.test.inverse (b.closed m R paths hl)
  have id : HasFDerivAt H (ContinuousLinearMap.id ℝ Five) 0 := by
    simpa only [dual,b.test.base,Ring.inverse_one] using! d.self_of_nhds
  have dh : HasFDerivAt H (ContinuousLinearMap.id ℝ Five) (observe P x x.val) := by
    rw [observe_zero]; exact id
  have hh : AnalyticAt ℝ H (observe P x x.val) := by rw [observe_zero]; exact hol
  obtain ⟨F,back,center,read⟩ := b.test.cut.inverse R (hh.comp (observe_hol P x))
    (by simp [observe_zero,zero]) (dh.comp x.val (observe_deriv P x))
  refine ⟨H,F,hol,zero,id,back,center,read,?_⟩
  have t := (obs_cont P x).tendsto x
  rw [obs_zero] at t
  have near := (eventually_mem_set.mpr (b.opened.mem_nhds b.start)).and (t.eventually d)
  have add := R.joint.tendsto (x,x)
  simp only [Function.uncurry_apply_pair,R.zero] at add
  obtain ⟨U,hu,W,hw,ok⟩ := mem_nhds_prod_iff.mp (add.eventually near)
  filter_upwards [hu,short_links (paths x b.start) hl (inter_mem hw near)] with y hy path
  rintro j rfl
  obtain ⟨γ,w,left,right,path⟩ := path
  let f (s : ℝ) := H (obs P x (S^[j] (γ s))) - H (obs P x (γ s))
  have der (s) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivWithinAt f 0 (Icc 0 1) s := by
    obtain ⟨⟨mem,src⟩,ds⟩ := path s hs
    have dst := ok (show (S^[j] x,γ s) ∈ U ×ˢ W from ⟨hy,mem⟩)
    simp only [mem_ofPred_eq,Function.uncurry_apply_pair,R.shift] at dst src
    have dc : HasDerivWithinAt (fun t => obs P x (γ t)) (P (w s)) (Icc 0 1) s :=
      P.hasFDerivAt.comp_hasDerivWithinAt s (ds.sub_const x.val)
    have diff := (dst.2.comp_hasDerivWithinAt s (b.along m R j src.1 dst.1 ds)).sub
      (src.2.comp_hasDerivWithinAt s dc)
    rw [undo_left (b.unit _ dst.1),sub_self] at diff
    exact diff
  have bound := norm_image_sub_le_of_norm_deriv_le_segment_01' der
    (fun _ _ => (norm_zero (E := Five)).le)
  have same := sub_eq_zero.mp (norm_le_zero_iff.mp bound)
  simp only [f,right,left,obs_zero,zero,sub_zero] at same
  rw [Function.iterate_add_apply,two_smul]
  exact sub_eq_iff_eq_add.mp same

theorem sum (u v : Five) : Ray S x P (fun n => i u n+i v n) (u+v) := by
  have t := (R.joint.tendsto (x,x)).comp
    ((b.test.small u).prodMk_nhds (b.test.small v))
  refine ⟨by simpa only [Function.comp_def,Function.uncurry_apply_pair,R.zero,R.shift,
    Function.iterate_add_apply] using! t,?_⟩
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
    (by norm_num)).smul (b.mixed m R paths hl b.start 0 rfl v u)
  rw [zero_smul] at lim
  have h := (lim.add (b.test.ray u).2).add (b.test.ray v).2
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [scale]
  rw [inv_pow,inv_smul_smul₀ (pow_ne_zero _ two_ne_zero),obs_zero,sub_zero]
  simp only [obs,smul_sub,sub_add_cancel]

theorem pairs : Pairs S x P := fun u v =>
  ⟨i u,i v,b.test.ray u,b.test.ray v,b.sum m R paths hl u v,b.sum m R paths hl u u⟩

end ThreeBody.ReturnRows.ShiftTest.Patch

namespace ThreeBody.ReturnRows
open BlockArc PredictionTarget ReturnGroup Filter Topology

variable {M : Set Z} [CompactSpace M] {p : Body → ℚ} {h : ℚ}
  {S : M → M} {x : M} {k : ℕ} {P : Rows5} {B : Five → Matrix5} {i : Five → ℕ → ℕ}
  {L : ℝ} (a : ShiftTest S x P B i) (m : Mesh p h S k) (R : Rotation S x)
include a m

theorem ShiftTest.of_links (links : ∀ᶠ y in 𝓝 x, Links y L) (hl : 1 ≤ L) :
    ∃ K Q r, LocalLaw R K Q r := by
  obtain ⟨G,V,b⟩ := a.patch R
  obtain ⟨U,sub,op,hx⟩ := mem_nhds_iff.mp ((eventually_mem_set.mpr
    (b.opened.mem_nhds b.start)).and links)
  have e : ShiftTest.Patch S x P B i G U :=
    ⟨a,op,hx,fun _ h => b.read _ (sub h).1,fun _ h => b.back _ (sub h).1,
      fun _ h => b.field _ (sub h).1,fun _ h => b.inv _ (sub h).1,
      fun _ h => b.unit _ (sub h).1,fun _ h => b.inc _ (sub h).1⟩
  have paths : ∀ y ∈ U, Links y L := fun _ h => (sub h).2
  obtain ⟨H,F,d⟩ := e.decoder m R paths hl
  obtain ⟨r,amp⟩ := d.amplifier R
  obtain ⟨K,law⟩ := amp.localLaw d (e.pairs m R paths hl) R
  exact ⟨K,_,_,law⟩

theorem ShiftTest.localLaw (paths : Paths M L) (hl : 1 ≤ L) :
    ∃ K Q r, LocalLaw R K Q r :=
  a.of_links m R (Eventually.of_forall fun y => Eventually.of_forall fun z => paths z y) hl

end ThreeBody.ReturnRows
