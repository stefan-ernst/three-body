module

public import ThreeBody.ReturnHistory
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Positivity

/-! TB-98. Transport one-sided secants to arbitrary centers in both
signs. The scales, lags and rates can differ between coordinates. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows.Series
open BlockArc PredictionTarget ReturnGroup Filter Topology Metric Set Mixed

variable {M : Set Z} {S : M → M} {x : M} {P : Rows5} {F : Five → Record}

def Secant (S : M → M) (x : M) (P : Rows5) (v : Five) : Prop :=
  ∃ (j : ℕ → ℕ) (s : ℕ → ℝ), (∀ n, 0 ≤ s n) ∧
    Tendsto (fun n => S^[j n] x) atTop (𝓝 x) ∧
    Tendsto (fun n => s n • obs P x (S^[j n] x)) atTop (𝓝 v)

def Both (w : M → Five) (y : M) (v : Five) : Prop :=
  ∃ (z : ℕ → M) (s : ℕ → ℝ), (∀ n, 0 ≤ s n) ∧ Tendsto z atTop (𝓝 y) ∧
    Tendsto (fun n => s n • (w (z n) - w y)) atTop (𝓝 v)

theorem columns_axis (v : Fin 5 → Five) (b : Fin 5) : columns v (axis b) = v b := by
  simp only [columns,sum_apply,ContinuousLinearMap.comp_apply]
  change ∑ a : Fin 5, axis b a • v a = v b
  simp [axis,Pi.single_apply,ite_smul]

namespace States
variable [CompactSpace M] (a : States S x P F) (R : Rotation S x)
include a R

theorem translate {v : Five} (sec : Secant S x P v) :
    ∃ f : C(M,Five), f x = v ∧ ∀ y, Both (obs P x) y (f y) ∧ Both (obs P x) y (-f y) := by
  obtain ⟨j,s,pos,t,lim⟩ := sec
  let w := obs P x
  let g (n : ℕ) : C(M,Five) := ⟨fun y => s n • (w (R.add (S^[j n] x) y) - w y),
    (continuous_const (y := s n)).smul (((obs_cont P x).comp
      (R.joint.comp (f := fun y => (S^[j n] x,y)) (continuous_const.prodMk continuous_id))).sub
        (obs_cont P x))⟩
  let d (n : ℕ) := s n • (F (w (S^[j n] x)) - F 0)
  have near := ((obs_cont P x).tendsto _).comp t
  rw [obs_zero] at near
  have td : Tendsto d atTop (𝓝 (fderiv ℝ F 0 v)) := by
    simpa only [zero_add] using!
      (hasFDerivWithinAt_univ.mpr a.hol.differentiableAt.hasFDerivAt).lim near
        (Eventually.of_forall fun _ => mem_univ _) lim
  have eq : ∀ᶠ n in atTop, ∀ k : ℕ, g n (S^[k] x) = P (d n k) := by
    filter_upwards [t.eventually a.matchAt] with n hn
    intro k
    change s n • (w (R.add _ _) - w _) =
      P (s n • (F (obs P x (S^[j n] x)) k - F 0 k))
    rw [R.comm,R.shift,hn _ rfl,a.initial]
    simp only [w,obs,observe,← map_sub,sub_sub_sub_cancel_right,map_smul]
  have cg : CauchySeq g := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.1 eq
    obtain ⟨L,hL⟩ := Metric.cauchySeq_iff.mp td.cauchySeq (ε / (‖P‖+1)) (by positivity)
    refine ⟨max N L,fun i hi k hk => ?_⟩
    have le : dist (g i) (g k) ≤ (‖P‖+1) * dist (d i) (d k) := by
      apply (ContinuousMap.dist_le (by positivity)).mpr
      intro y
      apply R.orbit.induction_on y (p := fun z =>
        dist (g i z) (g k z) ≤ (‖P‖+1) * dist (d i) (d k))
        (isClosed_le ((g i).continuous.dist (g k).continuous) continuous_const)
      intro l
      rw [hN _ (le_of_max_le_left hi),hN _ (le_of_max_le_left hk),dist_eq_norm,← map_sub,
        dist_eq_norm]
      exact (P.le_opNorm _).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
        ((d i - d k).norm_coe_le_norm l) (norm_nonneg _) (by positivity))
    exact le.trans_lt ((lt_div_iff₀' (by positivity : 0 < ‖P‖+1)).mp
      (hL i (le_of_max_le_right hi) k (le_of_max_le_right hk)))
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete cg
  have unif := ContinuousMap.tendsto_iff_tendstoUniformly.mp hf
  refine ⟨f,tendsto_nhds_unique_of_eventuallyEq (unif.tendsto_at x) lim ?_,?_⟩
  · exact Eventually.of_forall fun n => by
      change s n • (w (R.add _ x) - w x) = _
      rw [R.comm,R.zero,show w x = 0 from obs_zero ..,sub_zero]
  intro y
  let _ := R.group
  let _ := R.topological
  have plus := t.add (tendsto_const_nhds (x := y))
  rw [show x + y = y from R.zero y] at plus
  have sub := (tendsto_const_nhds (x := y)).sub t
  rw [show y - x = y from sub_zero y] at sub
  refine ⟨⟨_,s,pos,plus,unif.tendsto_at y⟩,_,s,pos,sub,?_⟩
  refine (unif.tendsto_comp f.continuous.continuousAt sub).neg.congr'
    (Eventually.of_forall fun n => ?_)
  change -(s n • (w (S^[j n] x + (y - S^[j n] x)) - w (y - S^[j n] x))) = _
  rw [add_sub_cancel,← smul_neg,neg_sub]

theorem frame (axes : ∀ b, Secant S x P (axis b)) :
    ∀ᶠ y in 𝓝 x, ∃ D : Matrix5, IsUnit D ∧ ∀ b,
      Both (obs P x) y (D (axis b)) ∧ Both (obs P x) y (-(D (axis b))) := by
  choose f base both using fun b => a.translate R (axes b)
  have t : Tendsto (fun y => columns (fun b => f b y)) (𝓝 x) (𝓝 1) := by
    have lim : Tendsto (fun y b => f b y) (𝓝 x) (𝓝 axis) :=
      tendsto_pi_nhds.mpr fun b => by rw [← base b]; exact (f b).continuous.tendsto _
    have e : columns axis = 1 := assemble 1
    exact e ▸ (columns.continuous.tendsto _).comp lim
  filter_upwards [t.eventually (Units.isOpen.eventually_mem isUnit_one)] with y hy
  exact ⟨_,hy,fun b => by rw [columns_axis]; exact both b y⟩

end States
end ThreeBody.ReturnRows.Series
