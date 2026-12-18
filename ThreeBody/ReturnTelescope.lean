module

public import ThreeBody.ReturnProgression

/-! TB-98. Recover the launch differential as an analytic function
of the projected endpoint. Only state values on nearby visits enter
the matching hypothesis. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows.Series.States
open BlockArc PredictionTarget Filter Topology Metric Mixed

variable {M : Set Z} {S : M → M} {x : M} {P : Rows5} {F : Five → Record}
  {i : ℕ → ℕ} {u : Five} {A E : Read}
  (a : States S x P F) (c : Continuous S)

include a c

theorem resolve (r : Ray S x P i u) (ha : Along i A) (he : Last i E) :
    ∀ᶠ j in returns S x, let w := obs P x (S^[j] x)
      jac P F A w (slope P F j u) = P (E (F w) - atTime 0 (F w)) := by
  have near := (obs_cont P x).tendsto x
  rw [obs_zero] at near
  apply eventually_comap.mpr
  filter_upwards [eventually_eventually_nhds.mpr a.matchAt,near.eventually
    a.hol.eventually_analyticAt] with y good hol
  rintro j rfl
  let y := S^[j] x
  let w := obs P x y
  let z (n : ℕ) := S^[i n] y
  have t : Tendsto z atTop (𝓝 y) := by
    simpa only [z,y,Function.comp_def,← Function.iterate_add_apply,add_comm j] using!
      ((c.iterate j).tendsto x).comp r.1
  have d := strict hol.hasStrictFDerivAt (((obs_cont P x).tendsto y).comp t)
    tendsto_const_nhds (a.increment r j)
  have f := moving (T := fun n => mean (i n) n) (fun n => mean_norm _ n) ha d
  have both := (he (F w)).sub_const (F w 0)
  apply congrArg P
  refine tendsto_nhds_unique_of_eventuallyEq f both ?_
  filter_upwards [(t.eventually good).filter_mono tail_le] with n hn
  have hit : S^[i n + j] x = z n := Function.iterate_add_apply ..
  apply telescope
  intro k
  change F (obs P x (z n)) k = F (obs P x (S^[j] x)) (k+i n)
  rw [hn _ hit,good.self_of_nhds j rfl,Function.iterate_add_apply]

theorem recover (r : Ray S x P i u) (ha : Along i A) (he : Last i E)
    (unit : IsUnit (jac P F A 0)) :
    ∃ f : Five → Five, AnalyticAt ℝ f 0 ∧
      ∀ᶠ j in returns S x, f (obs P x (S^[j] x)) = slope P F j u := by
  let L : (Five →L[ℝ] Record) →L[ℝ] Matrix5 := ContinuousLinearMap.compL ℝ Five Record Five (P.comp A)
  have h : AnalyticAt ℝ (jac P F A) 0 := by
    change AnalyticAt ℝ (L ∘ fderiv ℝ F) 0
    exact (L.analyticAt _).comp a.hol.fderiv
  have inv : AnalyticAt ℝ Ring.inverse (jac P F A 0) :=
    analyticAt_inverse (𝕜 := ℝ) unit.unit
  let b (w : Five) := P (E (F w) - atTime 0 (F w))
  have hb : AnalyticAt ℝ b 0 :=
    (P.analyticAt _).comp (((E.analyticAt _).comp a.hol).sub (((atTime 0).analyticAt _).comp a.hol))
  refine ⟨fun w => dual (jac P F A) w (b w),?_,?_⟩
  · exact ((ContinuousLinearMap.id ℝ Matrix5).analyticAt_bilinear _).comp
      (f := fun w => (dual (jac P F A) w,b w)) ((inv.comp h).prod hb)
  have t : Tendsto (fun j => S^[j] x) (returns S x) (𝓝 x) := tendsto_comap
  have lim := ((obs_cont P x).tendsto x).comp t
  rw [obs_zero] at lim
  filter_upwards [a.resolve c r ha he,lim.eventually
    (h.continuousAt.eventually (Units.isOpen.eventually_mem unit))] with j eq hj
  unfold b
  dsimp only at eq
  rw [← eq]
  exact undo_left hj _

variable (rays : ∀ u, ∃ i, Ray S x P i u)
include rays

theorem direction (v : Five) :
    ∃ f : Five → Five, AnalyticAt ℝ f 0 ∧
      ∀ᶠ j in returns S x, f (obs P x (S^[j] x)) = slope P F j v := by
  have t : Tendsto (fun r : ℝ => r • v) (𝓝 0) (𝓝 ((0:ℝ) • v)) :=
    tendsto_id.smul tendsto_const_nhds
  rw [zero_smul] at t
  obtain ⟨r,hr,small⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin
    (s := {0}ᶜ) (a := (0:ℝ)))).and ((t.eventually (a.short c rays)).filter_mono
      nhdsWithin_le_nhds)).exists
  obtain ⟨i,hi⟩ := rays (r • v)
  obtain ⟨A,E,ha,he⟩ := limits i
  obtain ⟨f,hol,eq⟩ := a.recover c hi ha he (ha.unit (small i hi))
  refine ⟨fun w => r⁻¹ • f w,analyticAt_const.fun_smul hol,?_⟩
  filter_upwards [eq] with j hj
  rw [hj,map_smul,inv_smul_smul₀ (show r ≠ 0 from hr)]

theorem analyticSlope : ∃ B : Five → Matrix5, AnalyticAt ℝ B 0 ∧ B 0 = 1 ∧
    ∀ᶠ j in returns S x, B (obs P x (S^[j] x)) = slope P F j := by
  choose f hol eq using fun b => a.direction c rays (axis b)
  let B (w : Five) := columns (fun b => f b w)
  have hb : AnalyticAt ℝ B 0 := (columns.analyticAt _).comp
    (f := fun w b => f b w) (analyticAt_pi_iff.mpr hol)
  have all : ∀ᶠ j in returns S x, B (obs P x (S^[j] x)) = slope P F j := by
    filter_upwards [eventually_all.mpr eq] with j hj
    unfold B
    simp_rw [hj,assemble]
  refine ⟨B,hb,?_,all⟩
  have eq₀ := (eventually_comap.mp all).self_of_nhds 0 rfl
  have h : slope P F 0 = 1 := by
    apply eq_of_forall_dist_le
    intro ε he
    have b := eventually_comap.mp ((a.near c rays).eventually (ball_mem_nhds (1:Matrix5) he))
    exact (mem_ball.mp (b.self_of_nhds 0 rfl)).le
  simpa only [Function.iterate_zero_apply,obs_zero,h] using eq₀

theorem shifts : ∃ B i, ShiftTest S x P B i := by
  obtain ⟨B,hol,base,eq⟩ := a.analyticSlope c rays
  choose i r using rays
  refine ⟨B,i,a.cut,hol,base,fun u => (r u).1,?_⟩
  filter_upwards [eventually_comap.mp eq] with y hy
  rintro j rfl u
  rw [hy j rfl]
  exact a.increment (r u) j

end ThreeBody.ReturnRows.Series.States
