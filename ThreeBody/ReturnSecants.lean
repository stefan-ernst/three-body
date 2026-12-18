module

public import ThreeBody.ReturnHalf

/-! TB-98. Test projected *states* at a single launch. The only
identity at finite scale concerns the diagonal i ↦ 2i. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open BlockArc PredictionTarget ReturnGroup Filter Topology Set

variable {M : Set Z} {S : M → M} {x : M} {P : Z →L[ℝ] Five} {d : Five → Five}

def observe (P : Z →L[ℝ] Five) (x : M) (z : Z) := P (z - x.val)

def Ray (S : M → M) (x : M) (P : Z →L[ℝ] Five) (i : ℕ → ℕ) (u : Five) : Prop :=
  Tendsto (fun n => S^[i n] x) atTop (𝓝 x) ∧
  Tendsto (fun n => (2:ℝ)^n • observe P x (S^[i n] x).val) atTop (𝓝 u)

/-- No uniform rate, uniqueness or compatibility of the witnessing
sequences for different pairs is assumed. -/
def Pairs (S : M → M) (x : M) (P : Z →L[ℝ] Five) : Prop :=
  ∀ u v : Five, ∃ i j, Ray S x P i u ∧ Ray S x P j v ∧
    Ray S x P (fun n => i n + j n) (u+v) ∧ Ray S x P (fun n => i n + i n) (u+u)

def Diagonal (S : M → M) (x : M) (P : Z →L[ℝ] Five) (d : Five → Five) : Prop :=
  AnalyticAt ℝ d 0 ∧ ∀ᶠ y in 𝓝 x, ∀ i : ℕ, S^[i] x = y →
    d (observe P x (S^[i+i] x).val) = observe P x y.val

/-- Static equations need only hold near launch on actual visits.
Together with the five observables they separate infinitesimal states. -/
def Cut (S : M → M) (x : M) (P : Z →L[ℝ] Five) : Prop :=
  ∃ (m : ℕ) (c : Z → Fin m → ℝ), AnalyticAt ℝ c x.val ∧
    (∀ᶠ y in 𝓝 x, ∀ i : ℕ, S^[i] x = y → c y.val = 0) ∧
    (∀ v, P v = 0 → fderiv ℝ c x.val v = 0 → v = 0)

theorem observe_zero (P : Z →L[ℝ] Five) (x : M) : observe P x x.val = 0 := by
  simp [observe]

theorem observe_hol (P : Z →L[ℝ] Five) (x : M) : AnalyticAt ℝ (observe P x) x.val :=
  (P.analyticAt _).comp (f := fun z => z-x.val) (by fun_prop)

theorem observe_deriv (P : Z →L[ℝ] Five) (x : M) : HasFDerivAt (observe P x) P x.val := by
  simpa only [ContinuousLinearMap.comp_id] using!
    P.hasFDerivAt.comp x.val ((hasFDerivAt_id (𝕜 := ℝ) x.val).sub_const x.val)

theorem Ray.map {i : ℕ → ℕ} {u : Five} (a : Ray S x P i u)
    {H : Five → Five} {A : Matrix5} (h : HasFDerivAt H A 0) (zero : H 0 = 0) :
    Tendsto (fun n => (2:ℝ)^n • H (observe P x (S^[i n] x).val)) atTop (𝓝 (A u)) := by
  have co : Continuous (fun y : M => observe P x y.val) :=
    P.continuous.comp (continuous_subtype_val.sub continuous_const)
  have c := (co.tendsto x).comp a.1
  rw [observe_zero] at c
  simpa only [zero_add,zero,sub_zero] using!
    (hasFDerivWithinAt_univ.mpr h).lim c (Eventually.of_forall fun _ => mem_univ _) a.2

theorem Diagonal.logarithm (a : Diagonal S x P d) (pairs : Pairs S x P) (R : Rotation S x) :
    ∃ H : Five → Five, AnalyticAt ℝ H 0 ∧ H 0 = 0 ∧
      HasFDerivAt H (ContinuousLinearMap.id ℝ Five) 0 ∧
      ∀ᶠ y in 𝓝 x, ∀ i : ℕ, S^[i] x = y →
        H (observe P x (S^[i+i] x).val) = (2:ℝ) • H (observe P x y.val) := by
  have zero : d 0 = 0 := by
    simpa only [Nat.zero_add,Function.iterate_zero_apply,observe_zero] using a.2.self_of_nhds 0 rfl
  have half (u : Five) : fderiv ℝ d 0 u = (2:ℝ)⁻¹ • u := by
    obtain ⟨i,_,ray,_,_,dbl⟩ := pairs u 0
    have eq : fderiv ℝ d 0 (u+u) = u := by
      refine tendsto_nhds_unique_of_eventuallyEq (dbl.map a.1.differentiableAt.hasFDerivAt zero)
        ray.2 ?_
      filter_upwards [ray.1.eventually a.2] with n hn
      rw [hn (i n) rfl]
    rw [← two_smul ℝ u,map_smul] at eq
    exact (inv_smul_smul₀ (two_ne_zero (α := ℝ)) (fderiv ℝ d 0 u)).symm.trans
      (congrArg (fun v => (2:ℝ)⁻¹ • v) eq)
  obtain ⟨H,hol,h0,dh,scale⟩ := Koenigs.linearize a.1 zero half
  refine ⟨H,hol,h0,dh,?_⟩
  have co : Continuous (fun y : M => observe P x y.val) :=
    P.continuous.comp (continuous_subtype_val.sub continuous_const)
  have c := co.tendsto x
  rw [observe_zero] at c
  have dbl : Continuous (fun y => R.add y y) :=
    R.joint.comp (f := fun y => (y,y)) (continuous_id.prodMk continuous_id)
  have near := dbl.tendsto x
  rw [R.zero] at near
  filter_upwards [a.2,near.eventually (c.eventually scale)] with y hy hs
  rintro i rfl
  rw [← hy i rfl,Function.iterate_add_apply,← R.shift i]
  exact hs

structure Decoder (S : M → M) (x : M) (P : Z →L[ℝ] Five) (H : Five → Five)
    (G : Five → Z) : Prop where
  hol : AnalyticAt ℝ H 0
  zero : H 0 = 0
  tangent : HasFDerivAt H (ContinuousLinearMap.id ℝ Five) 0
  back : AnalyticAt ℝ G 0
  center : G 0 = x.val
  decode : ∀ᶠ y in 𝓝 x, G (H (observe P x y.val)) = y.val
  scale : ∀ᶠ y in 𝓝 x, ∀ i : ℕ, S^[i] x = y →
    H (observe P x (S^[i+i] x).val) = (2:ℝ) • H (observe P x y.val)

theorem visit_limit (dense : DenseRange (fun i : ℕ => S^[i] x)) (y : M) :
    ∃ j : ℕ → ℕ, Tendsto (fun n => S^[j n] x) atTop (𝓝 y) := by
  obtain ⟨z,mem,t⟩ := mem_closure_iff_seq_limit.mp (dense y)
  choose j eq using mem
  exact ⟨j,t.congr' (Eventually.of_forall fun n => (eq n).symm)⟩

theorem Cut.inverse_dense (cut : Cut S x P) (dense : DenseRange (fun i : ℕ => S^[i] x))
    {Q : Z → Five}
    (h : AnalyticAt ℝ Q x.val) (h0 : Q x.val = 0) (dh : HasFDerivAt Q P x.val) :
    ∃ G : Five → Z, AnalyticAt ℝ G 0 ∧ G 0 = x.val ∧ ∀ᶠ y in 𝓝 x, G (Q y.val) = y.val := by
  obtain ⟨m,c,hol,visit,rank⟩ := cut
  have fixed : ∀ᶠ y in 𝓝 x, c y.val = 0 := by
    filter_upwards [eventually_eventually_nhds.mpr visit,
      (continuous_subtype_val.tendsto x).eventually hol.eventually_analyticAt] with y near hc
    obtain ⟨n,arrive⟩ := visit_limit dense y
    apply tendsto_nhds_unique_of_eventuallyEq (hc.continuousAt.tendsto.comp
      ((continuous_subtype_val.tendsto y).comp arrive)) tendsto_const_nhds
    filter_upwards [arrive.eventually near] with j hj
    exact hj _ rfl
  let F (z : Z) := (Q z,c z)
  have hf : AnalyticAt ℝ F x.val := h.prod hol
  have inj : Function.Injective (fderiv ℝ F x.val) := by
    have e : fderiv ℝ F x.val = P.prod (fderiv ℝ c x.val) := by
      exact (dh.prodMk hol.differentiableAt.hasFDerivAt).fderiv
    rw [e]
    apply (injective_iff_map_eq_zero _).mpr
    exact fun v hv => rank v (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  obtain ⟨G,back,left⟩ := immersion_readout hf inj
  have base : F x.val = (0,0) := by simp [F,h0,fixed.self_of_nhds]
  rw [base] at back
  refine ⟨fun u => G (u,0),back.comp (f := fun u : Five => (u,0))
    (analyticAt_id.prod analyticAt_const),by simpa only [base] using left.self_of_nhds,?_⟩
  filter_upwards [fixed,(continuous_subtype_val.tendsto x).eventually left] with y e hy
  simpa only [F,e] using hy

theorem Cut.inverse (cut : Cut S x P) (R : Rotation S x) {Q : Z → Five}
    (h : AnalyticAt ℝ Q x.val) (h0 : Q x.val = 0) (dh : HasFDerivAt Q P x.val) :
    ∃ G : Five → Z, AnalyticAt ℝ G 0 ∧ G 0 = x.val ∧ ∀ᶠ y in 𝓝 x, G (Q y.val) = y.val :=
  cut.inverse_dense R.orbit h h0 dh

theorem Cut.decoder (cut : Cut S x P) (diag : Diagonal S x P d)
    (pairs : Pairs S x P) (R : Rotation S x) : ∃ H G, Decoder S x P H G := by
  obtain ⟨H,h,h0,dh,scale⟩ := diag.logarithm pairs R
  have ha : AnalyticAt ℝ H (observe P x x.val) := by rw [observe_zero]; exact h
  have d0 : HasFDerivAt H (ContinuousLinearMap.id ℝ Five) (observe P x x.val) := by
    rw [observe_zero]; exact dh
  obtain ⟨G,back,center,inv⟩ := cut.inverse R (ha.comp (observe_hol P x))
    (by simp [observe_zero,h0]) (d0.comp x.val (observe_deriv P x))
  exact ⟨H,G,h,h0,dh,back,center,inv,scale⟩

end ThreeBody.ReturnRows
