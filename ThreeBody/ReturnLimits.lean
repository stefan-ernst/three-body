module

public import ThreeBody.ReturnCluster
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! TB-98. Bounded restricted transport and qualitative density
give nonsingular subsequential launch matrices over every nearby
endpoint. The estimates below concern internal directions only. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget ReturnGroup ReturnCell BlockArc Filter Topology Metric Set

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {k : ℕ}
  {x : M} {K : Five → M} {Q : Z → Five} {C : ℝ}

def Thin (S : M → M) (x : M) (K : Five → M) (Q : Z → Five) : Prop :=
  ∃ D : Set Matrix5, D.Countable ∧
    ∀ᶠ y in 𝓝 x, ∀ A, LimitAt S x (jet S K Q) y A → A ∈ D

private theorem compare {f g : Five → Z} (df : AnalyticAt ℝ f 0) (dg : AnalyticAt ℝ g 0)
    (le : ∀ u, dist (f u) (f 0) ≤ C * dist (g u) (g 0)) (v : Five) :
    ‖fderiv ℝ f 0 v‖ ≤ C * ‖fderiv ℝ g 0 v‖ := by
  apply le_of_tendsto_of_tendsto
    (df.differentiableAt.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.norm
    (tendsto_const_nhds.mul (dg.differentiableAt.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.norm)
  exact Eventually.of_forall fun t => by
    dsimp only
    rw [norm_smul,norm_smul,← dist_eq_norm,← dist_eq_norm,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (le _) (norm_nonneg _)

private theorem backwards (R : Rotation S x)
    (lip : ∀ (i : ℕ) (y z : M), dist (S^[i] y) (S^[i] z) ≤ C * dist y z)
    (i : ℕ) (y z : M) : dist y z ≤ C * dist (S^[i] y) (S^[i] z) := by
  have all (w a b : M) : dist (R.add w a) (R.add w b) ≤ C * dist a b := by
    have c (v : M) : Continuous (fun w => R.add w v) :=
      R.joint.comp (f := fun w => (w,v)) (continuous_id.prodMk continuous_const)
    apply R.orbit.induction_on w (p := fun u => dist (R.add u a) (R.add u b) ≤ C * dist a b)
      (isClosed_le ((c a).dist (c b)) continuous_const)
    intro j
    rw [R.shift,R.shift]
    exact lip _ _ _
  have undo (a : M) : R.add (R.neg (S^[i] x)) (S^[i] a) = a := by
    rw [← R.shift i a,← R.assoc,R.comm (R.neg _),R.cancel,R.zero]
  simpa only [undo] using all (R.neg (S^[i] x)) (S^[i] y) (S^[i] z)

theorem lateVisits (R : Rotation S x) (y : M) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ Tendsto (fun j => S^[n j] x) atTop (𝓝 y) := by
  let _ := R.group
  let _ := R.topological
  have hit (j : ℕ) : ∃ i ≥ j, dist (S^[i] x) y < 1/((j:ℝ)+1) := by
    have c := (show Continuous (fun w : M => S^[j] x + w) by fun_prop).tendsto (y-S^[j] x)
    rw [add_sub_cancel] at c
    obtain ⟨i,hi⟩ := R.orbit.mem_nhds (c.eventually (ball_mem_nhds y (by positivity :
      (0:ℝ) < 1/((j:ℝ)+1))))
    refine ⟨j+i,Nat.le_add_right ..,?_⟩
    rw [Function.iterate_add_apply,← R.shift j]
    exact hi
  choose n late close using hit
  exact ⟨n,tendsto_atTop_mono late tendsto_id,tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun j => (close j).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)⟩

namespace Landing
variable (l : Landing x K Q) (m : Mesh p h S k)
include l

include m

theorem limits (R : Rotation S x) (hc : 0 ≤ C)
    (lip : ∀ (i : ℕ) (y z : M), dist (S^[i] y) (S^[i] z) ≤ C * dist y z) :
    ∀ᶠ y in 𝓝 x, ∃ A, LimitAt S x (jet S K Q) y A ∧ Function.Surjective A := by
  have c := l.reader.tendsto
  rw [l.zero] at c
  filter_upwards [(continuous_subtype_val.tendsto x).eventually l.read.eventually_analyticAt,
    eventually_eventually_nhds.mpr l.right,c.eventually l.hol.eventually_analyticAt] with y read inv hol
  obtain ⟨n,late,arrive⟩ := lateVisits R y
  let f (i : ℕ) (u : Five) := (S^[i] (K u)).val
  have hf (i) : AnalyticAt ℝ (f i) 0 := by
    have e : f i = (realStep p h)^[i] ∘ point K := by
      funext u; rw [Function.comp_apply,point,m.along]
    rw [e]
    exact (m.hol i (K 0)).comp (f := point K) l.hol
  let T (i : ℕ) := fderiv ℝ (f i) 0
  have bd (i) : ‖T i‖ ≤ C * ‖fderiv ℝ (point K) 0‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [mul_assoc]
    exact (compare (hf i) l.hol (fun _ => lip i _ _) v).trans
      (mul_le_mul_of_nonneg_left ((fderiv ℝ (point K) 0).le_opNorm v) hc)
  obtain ⟨D,_,s,mono,lim⟩ := (isCompact_closedBall (0 : Five →L[ℝ] Z)
    (C * ‖fderiv ℝ (point K) 0‖)).tendsto_subseq (x := fun j => T (n j))
      (fun _ => mem_closedBall_zero_iff.mpr (bd _))
  let b := n ∘ s
  have dest : Tendsto (fun j => S^[b j] x) atTop (𝓝 y) := arrive.comp mono.tendsto_atTop
  have phys : Tendsto (fun j => f (b j) 0) atTop (𝓝 y.val) := by
    simpa only [f,l.start] using! (continuous_subtype_val.tendsto y).comp dest
  let A := (fderiv ℝ Q y.val).comp D
  have mult : Continuous (fun w : (Z →L[ℝ] Five) × (Five →L[ℝ] Z) => w.1.comp w.2) :=
    continuous_fst.clm_comp continuous_snd
  have jac : Tendsto (fun j => jet S K Q (b j)) atTop (𝓝 A) := by
    refine ((mult.tendsto _).comp
      ((read.fderiv.continuousAt.tendsto.comp phys).prodMk_nhds lim)).congr' ?_
    filter_upwards [phys.eventually read.eventually_analyticAt] with j hj
    exact (fderiv_comp (𝕜 := ℝ) 0 hj.differentiableAt (hf (b j)).differentiableAt).symm
  refine ⟨A,⟨b,late.comp mono.tendsto_atTop,dest,jac⟩,?_⟩
  have eq : D = (fderiv ℝ (point K) (readAt Q y)).comp A := by
    have product : Continuous (fun w : (Five →L[ℝ] Z) × Matrix5 => w.1.comp w.2) :=
      continuous_fst.clm_comp continuous_snd
    have coord : Tendsto (fun j => actionAt S K Q (b j) 0) atTop (𝓝 (readAt Q y)) :=
      read.continuousAt.tendsto.comp phys
    refine tendsto_nhds_unique_of_eventuallyEq lim ((product.tendsto _).comp
      ((hol.fderiv.continuousAt.tendsto.comp coord).prodMk_nhds jac)) ?_
    filter_upwards [phys.eventually read.eventually_analyticAt,
      dest.eventually (eventually_eventually_nhds.mpr inv),
      coord.eventually hol.eventually_analyticAt] with j hr hi ht
    have t := ((m.cont.iterate (b j)).continuousAt.comp l.cont).tendsto
    simp only [Function.comp_apply,l.start] at t
    have same : f (b j) =ᶠ[𝓝 0] point K ∘ actionAt S K Q (b j) := by
      filter_upwards [t.eventually hi] with u hu
      exact congrArg Subtype.val hu.symm
    exact (same.fderiv_eq (𝕜 := ℝ)).trans (fderiv_comp 0 ht.differentiableAt
      (analytic m (b j) l.hol hr).differentiableAt)
  apply LinearMap.surjective_of_injective (f := A.toLinearMap)
  apply (injective_iff_map_eq_zero A).mpr
  intro v hv
  have ev := ((ContinuousLinearMap.apply ℝ Z v).continuous.tendsto D).comp lim
  have low : ‖fderiv ℝ (point K) 0 v‖ ≤ C * ‖D v‖ := by
    apply ge_of_tendsto (tendsto_const_nhds.mul ev.norm)
    exact Eventually.of_forall fun j => compare l.hol (hf (b j)) (fun _ => backwards R lip _ _ _) v
  rw [eq,ContinuousLinearMap.comp_apply,hv,map_zero,norm_zero,mul_zero] at low
  exact l.injective ((norm_le_zero_iff.mp low).trans (map_zero _).symm)

theorem bounded [CompactSpace M] (bound : BoundedKernel p h S x) (thin : Thin S x K Q) :
    Nonempty (Rotation S x) ∧ Spectrum S x K Q := by
  obtain ⟨⟨R⟩,C,hc,lip⟩ := bound.action m.safe m.step (fun y => (m.small y).le) m.cont m.along
  obtain ⟨D,count,test⟩ := thin
  exact ⟨⟨R⟩,D,count,test.and (l.limits m R hc lip)⟩

end Landing
end ThreeBody.ReturnRows
