module

public import ThreeBody.ReturnFixedDisk

/-! TB-98. Exact strength of the three tests with adapted secants.
The history, hence the local links, is now a conclusion. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open BlockArc BlockLearn BlockCheck PredictionTarget Filter Topology Series ReturnCell

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {x : M} {k : ℕ}
  {P : Rows5} {U : Fin 5 → Z} {v : ℕ → Five} {F : Five → Series.Record}
  {q : Query} {σ : ℚ}

theorem Column.probe (a : Column S x P v) : Probe S x P v := by
  obtain ⟨f,hol,hit⟩ := a
  obtain ⟨s,C,W,hs,hc,hw,test⟩ := analytic_cancels hol
  have t := (obs_cont P x).tendsto x
  rw [obs_zero] at t
  refine ⟨s⁻¹,_,C,inv_pos.mpr hs,hit.and (t.eventually hw),hc,?_⟩
  intro l i inside
  have eq : (fun d => v (i d).val) = fun d => f (obs P x (S^[(i d).val] x)) :=
    funext fun d => ((inside d).1 _ rfl).symm
  rw [eq]
  exact test l _ fun d => (inside d).2

theorem Tangent.project {u : Z} (a : Tangent S x u) (P : Rows5) : Secant S x P (P u) := by
  obtain ⟨i,s,pos,t,lim⟩ := a
  exact ⟨i,s,pos,t,by simpa only [Function.comp_def,obs,observe,map_smul] using!
    (P.continuous.tendsto _).comp lim⟩

theorem Series.States.response_eq (a : States S x P F) (m : Mesh p h S k)
    {u : Z} (hu : Tangent S x u) (j : ℕ) :
    slope P F j (P u) = response p h x P u j := by
  obtain ⟨i,s,_,t,lim⟩ := hu
  have near := ((obs_cont P x).tendsto x).comp t
  rw [obs_zero] at near
  have proj : Tendsto (fun n => s n • (obs P x (S^[i n] x) - 0)) atTop (𝓝 (P u)) := by
    simpa only [Function.comp_def,obs,observe,map_smul,sub_zero] using!
      (P.continuous.tendsto _).comp lim
  have d := Mixed.strict a.hol.hasStrictFDerivAt near tendsto_const_nhds proj
  have amb := Mixed.strict (m.hol j x).hasStrictFDerivAt
    (tendsto_subtype_rng.mp t) tendsto_const_nhds lim
  apply congrArg P
  apply tendsto_nhds_unique_of_eventuallyEq (((atTime j).continuous.tendsto _).comp d) amb
  filter_upwards [t.eventually a.matchAt] with n hn
  change s n • (F (obs P x (S^[i n] x)) j - F 0 j) =
    s n • ((realStep p h)^[j] (S^[i n] x).val - (realStep p h)^[j] x.val)
  rw [hn _ rfl,a.initial,m.along,m.along]

variable [CompactSpace M] (m : Mesh p h S k)
  (minimal : ∀ y : M, DenseRange (fun j : ℕ => S^[j] y))
include m minimal

theorem Probes.history (a : Probes p h S x P U) : ∃ F, States S x P F := by
  obtain ⟨B,G,V,f⟩ := a.patch m (minimal x)
  obtain ⟨s,_,win⟩ := f.windows m minimal
  obtain ⟨H,hH⟩ := win.states
  let D := s⁻¹ • (1 : Matrix5)
  have hol : AnalyticAt ℝ H (D 0) := by rw [map_zero]; exact hH.hol
  exact ⟨H ∘ D,hol.comp (D.analyticAt 0),hH.matchAt⟩

theorem Probes.links (a : Probes p h S x P U) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ y in 𝓝 x, Links y L := by
  obtain ⟨F,f⟩ := a.history m minimal
  obtain ⟨R⟩ := f.rotation m.cont minimal
  obtain ⟨K,l⟩ := f.landing R (fun b => a.axes b ▸ (a.tangent b).project P)
  exact l.links

theorem probes_iff (axes : ∀ b, P (U b) = axis b) (tan : ∀ b, Tangent S x (U b))
    (time : U 0 = Symmetry.drift p x) (spin : ∃ e : V3, U 1 = rotation e x) :
    Probes p h S x P U ↔ ∃ F, States S x P F := by
  refine ⟨fun a => a.history m minimal,?_⟩
  rintro ⟨F,f⟩
  obtain ⟨R⟩ := f.rotation m.cont minimal
  obtain ⟨K,l⟩ := f.landing R (fun b => axes b ▸ (tan b).project P)
  refine ⟨f.cut,axes,tan,time,spin,fun b _ _ => Column.probe ?_⟩
  obtain ⟨g,hol,eq⟩ := f.direction m.cont (l.rays R) (P (U b))
  refine ⟨g,hol,?_⟩
  filter_upwards [eventually_comap.mp eq] with y hy
  rintro j rfl
  exact (hy j rfl).trans (f.response_eq m (tan b) j)

omit m minimal

def ThreeReturns (q : Query) (σ : ℚ) : Prop :=
  ∃ (M : Set Z) (_ : CompactSpace M) (S : M → M) (x : M) (d k : ℕ),
    x.val = graph q.input.p q.input.v ∧ 1 ≤ k ∧ σ ≠ 0 ∧ Mesh q.m (σ/2^d) S k ∧
    moment q.m x.val 2 ≠ 0 ∧ (∀ y : M, DenseRange (fun j : ℕ => S^[j] y)) ∧
    ∃ P U, Probes q.m (σ/2^d) S x P U

theorem ThreeReturns.series (a : ThreeReturns q σ) : SeriesReturns q σ := by
  obtain ⟨M,compact,S,x,d,k,start,hk,hn,mesh,spin,dense,P,U,t⟩ := a
  obtain ⟨F,f⟩ := t.history mesh dense
  exact ⟨M,compact,S,x,d,k,start,hk,hn,mesh,spin,dense,P,F,f,
    fun b => t.axes b ▸ (t.tangent b).project P⟩

theorem three_predict : Prediction ThreeReturns := by
  obtain ⟨e,run⟩ := series_predict
  refine ⟨e,?_⟩
  intro m x v σ q pos apart geom
  exact run m x v σ pos apart geom.series

end ThreeBody.ReturnRows
