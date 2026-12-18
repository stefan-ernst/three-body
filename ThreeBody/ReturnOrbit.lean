module

public import ThreeBody.ReturnAffine
public import ThreeBody.ReturnCenter
import Mathlib.Tactic.Linarith

/-! TB-98. Analyticity of the translated internal disks, and the
constant mass pairing of their tangent vectors, without any periods. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget ReturnGroup BlockArc Filter Topology Metric Set

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {k : ℕ}
  {x : M} {K : Five → M} {Q : Z → Five} {R : Rotation S x} {r : ℝ}

def orbitMap (R : Rotation S x) (K : Five → M) (y : M) (u : Five) :=
  (R.add y (K u)).val

structure LocalLaw (R : Rotation S x) (K : Five → M) (Q : Z → Five) (r : ℝ) : Prop where
  chart : Landing x K Q
  pos : 0 < r
  add : ∀ u ∈ ball 0 r, ∀ v ∈ ball 0 r, R.add (K u) (K v) = K (u+v)

namespace LocalLaw
variable (a : LocalLaw R K Q r) (m : Mesh p h S k)
include a

theorem center (y : M) : orbitMap R K y 0 = y.val := by
  rw [orbitMap,a.chart.start,R.comm,R.zero]

theorem offset (y : M) (V : Set Five) (hv : V ∈ 𝓝 0) :
    ∀ᶠ z in 𝓝 y, ∃ u ∈ V, R.add y (K u) = z := by
  let _ := R.group
  let _ := R.topological
  have c : Tendsto (fun z : M => z-y) (𝓝 y) (𝓝 x) := by
    change Tendsto _ _ (𝓝 (0:M))
    simpa using (show Continuous (fun z : M => z-y) by fun_prop).tendsto y
  have small := a.chart.reader.tendsto
  rw [a.chart.zero] at small
  filter_upwards [c.eventually a.chart.right,(small.comp c).eventually hv] with z inv mem
  refine ⟨readAt Q (z-y),mem,?_⟩
  change y + K (readAt Q (z-y)) = z
  rw [inv,add_sub_cancel]

theorem translate (y : M) {u : Five} (hu : u ∈ ball 0 r) :
    orbitMap R K (R.add y (K u)) =ᶠ[𝓝 0] fun v => orbitMap R K y (u+v) := by
  filter_upwards [ball_mem_nhds (0:Five) a.pos] with v hv
  rw [orbitMap,orbitMap,R.assoc,a.add u hu v hv]

include m

theorem hol (y : M) : AnalyticAt ℝ (orbitMap R K y) 0 := by
  let _ := R.group
  let _ := R.topological
  have c : Tendsto (fun z : M => y-z) (𝓝 y) (𝓝 x) := by
    change Tendsto _ _ (𝓝 (0:M))
    simpa using (show Continuous (fun z : M => y-z) by fun_prop).tendsto y
  obtain ⟨i,u,⟨hu,hg⟩,eq⟩ := R.orbit.mem_nhds (c.eventually (a.offset x _
    (inter_mem (ball_mem_nhds _ a.pos) a.chart.hol.eventually_analyticAt)))
  rw [R.zero] at eq
  have same : R.add (S^[i] x) (K u) = y := by
    change S^[i] x + K u = y
    rw [eq,add_sub_cancel]
  have e : orbitMap R K y =ᶠ[𝓝 0] fun v => (realStep p h)^[i] (point K (u+v)) := by
    rw [← same]
    simpa only [orbitMap,R.shift,point,m.along] using a.translate (S^[i] x) hu
  have f : AnalyticAt ℝ ((realStep p h)^[i] ∘ point K) u :=
    (m.hol i (K u)).comp (f := point K) hg
  have d : AnalyticAt ℝ ((realStep p h)^[i] ∘ point K) (u+0) := by simpa using f
  exact (d.comp (f := fun v => u+v) (analyticAt_const.add analyticAt_id)).congr e.symm

theorem tangent : Continuous (fun y => fderiv ℝ (orbitMap R K y) 0) := by
  refine continuous_iff_continuousAt.mpr fun y => tendsto_def.mpr fun V hv => ?_
  have c := (a.hol m y).fderiv.continuousAt
  filter_upwards [a.offset y _ (inter_mem (ball_mem_nhds _ a.pos) (c.eventually hv))] with z hz
  obtain ⟨u,⟨hu,mem⟩,rfl⟩ := hz
  change fderiv ℝ (orbitMap R K (R.add y (K u))) 0 ∈ V
  rw [(a.translate y hu).fderiv_eq,fderiv_comp_add_left,add_zero]
  exact mem

omit a in
theorem step (R : Rotation S x) (K : Five → M) (y : M) (u : Five) :
    realStep p h (orbitMap R K y u) = orbitMap R K (S y) u := by
  have s (z : M) : R.add (S x) z = S z := R.shift 1 z
  rw [orbitMap,orbitMap,m.step,← s y,R.assoc,s]

theorem constant (bal : Balanced p x) (hn : h ≠ 0) (y : M) (u v : Five) :
    let T := fun z => fderiv ℝ (orbitMap R K z) 0
    massForm p (T y u) (T y v) = massForm p (T x u) (T x v) := by
  intro T
  let f (z : M) := massForm p (T z u) (T z v)
  have c : Continuous f := ((massForm p).continuous.comp
    ((a.tangent m).clm_apply continuous_const)).clm_apply ((a.tangent m).clm_apply continuous_const)
  have keep (z : M) : f (S z) = f z := by
    have room : Room (orbitMap R K z 0) (2^k+1) :=
      ⟨by rw [a.center]; exact m.regular z,by rw [a.center,bal.fixed]; linarith [m.small z]⟩
    have eq : graphStep p h ∘ orbitMap R K z = orbitMap R K (S z) := by
      funext w
      rw [Function.comp_apply,graphStep,Function.comp_apply,
        show liftState (orbitMap R K z w) = orbitMap R K z w from bal.fixed _,step m]
    have d := (room.diff m.safe).hasFDerivAt.comp 0 (a.hol m z).differentiableAt.hasFDerivAt
    rw [eq] at d
    unfold f T
    rw [d.fderiv]
    exact step_symplectic room m.safe hn _ _
  apply R.orbit.induction_on y (p := fun z => f z = f x) (isClosed_eq c continuous_const)
  intro i
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',keep,ih]

end LocalLaw
end ThreeBody.ReturnRows
