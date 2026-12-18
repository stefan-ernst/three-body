module

public import ThreeBody.ReturnAverage
import Mathlib.Tactic.Linarith

/-! TB-98. A state series in the sup norm determines all projected
launch variations. They tend to the identity at returns, without
an assumption on derivative clusters. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows.Series
open BlockArc PredictionTarget Filter Topology Metric Mixed

def axis (a : Fin 5) : Five := Pi.single a 1

def columns : (Fin 5 → Five) →L[ℝ] Matrix5 :=
  ∑ a : Fin 5, (ContinuousLinearMap.smulRightL ℝ Five Five (ContinuousLinearMap.proj a)).comp
    (ContinuousLinearMap.proj a)

theorem assemble (D : Matrix5) : columns (fun a => D (axis a)) = D := by
  apply ContinuousLinearMap.ext
  intro u
  have e : ∑ a : Fin 5, u a • axis a = u := by
    funext b
    simp [axis,Finset.sum_apply,Pi.single_apply]
  simp only [columns,sum_apply,ContinuousLinearMap.comp_apply]
  change ∑ a : Fin 5, u a • D (axis a) = D u
  simp_rw [← map_smul,← map_sum,e]

variable {M : Set Z} {S : M → M} {x : M} {P : Rows5} {F : Five → Record}
  {i : ℕ → ℕ} {u : Five}

structure States (S : M → M) (x : M) (P : Rows5) (F : Five → Record) : Prop where
  hol : AnalyticAt ℝ F 0
  matchAt : ∀ᶠ y in 𝓝 x, ∀ j : ℕ, S^[j] x = y → ∀ l : ℕ,
    F (obs P x y) l = (S^[l] y).val

def slope (P : Rows5) (F : Five → Record) (j : ℕ) : Matrix5 :=
  (P.comp (atTime j)).comp (fderiv ℝ F 0)

abbrev returns (S : M → M) (x : M) := comap (fun j : ℕ => S^[j] x) (𝓝 x)

namespace States
variable (a : States S x P F)
include a

theorem initial (l : ℕ) : F 0 l = (S^[l] x).val := by
  simpa only [obs_zero] using a.matchAt.self_of_nhds 0 rfl l

theorem cut : Cut S x P := by
  let e := Fintype.equivFin Coord
  let A : Z →L[ℝ] (Fin (Fintype.card Coord) → ℝ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (e.symm j)
  let G := atTime 0 ∘ F
  have h : AnalyticAt ℝ G (observe P x x.val) := by
    rw [observe_zero]; exact ((atTime 0).analyticAt _).comp a.hol
  let c (z : Z) := A (z - G (observe P x z))
  refine ⟨_,c,(A.analyticAt _).comp (f := fun z => z - G (observe P x z))
    (analyticAt_id.sub (h.comp (observe_hol P x))),?_,?_⟩
  · filter_upwards [a.matchAt] with y hy
    intro j hj
    have eq : G (observe P x y.val) = y.val := hy j hj 0
    simp [c,eq]
  intro v hv hc
  have d := A.hasFDerivAt.comp x.val ((hasFDerivAt_id (𝕜 := ℝ) x.val).sub
    (h.differentiableAt.hasFDerivAt.comp x.val (observe_deriv P x)))
  change fderiv ℝ (A ∘ (id - G ∘ observe P x)) x.val v = 0 at hc
  rw [d.fderiv] at hc
  simp only [ContinuousLinearMap.comp_apply,sub_apply,
    ContinuousLinearMap.id_apply,hv,map_zero,sub_zero] at hc
  funext j
  have eq : v (e.symm (e j)) = 0 := congrFun hc (e j)
  simpa only [Equiv.symm_apply_apply,Pi.zero_apply] using eq

theorem variation (r : Ray S x P i u) :
    Tendsto (fun n => scale n • (F (obs P x (S^[i n] x)) - F 0))
      atTop (𝓝 (fderiv ℝ F 0 u)) := by
  have t := ((obs_cont P x).tendsto _).comp r.1
  rw [obs_zero] at t
  simpa only [zero_add] using!
    (hasFDerivWithinAt_univ.mpr a.hol.differentiableAt.hasFDerivAt).lim t
      (Eventually.of_forall fun _ => Set.mem_univ _) r.2

theorem increment (r : Ray S x P i u) (j : ℕ) :
    Tendsto (fun n => scale n • (obs P x (S^[i n] (S^[j] x)) - obs P x (S^[j] x)))
      atTop (𝓝 (slope P F j u)) := by
  refine (((P.comp (atTime j)).continuous.tendsto _).comp (a.variation r)).congr' ?_
  filter_upwards [r.1.eventually a.matchAt] with n hn
  change P (scale n • (F (obs P x (S^[i n] x)) j - F 0 j)) = _
  rw [hn (i n) rfl,a.initial]
  simp only [obs,observe,← map_sub,sub_sub_sub_cancel_right,map_smul,
    ← Function.iterate_add_apply,add_comm j]

theorem column (c : Continuous S) (r : Ray S x P i u) :
    Tendsto (fun j => slope P F j u) (returns S x) (𝓝 u) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have small := (a.variation r).eventually (ball_mem_nhds _
    (div_pos (show 0 < ε/3 by positivity) (show 0 < ‖P‖+1 by positivity)))
  obtain ⟨n,hn,close,err⟩ := ((r.1.eventually a.matchAt).and
    ((r.2.eventually (ball_mem_nhds _ (by positivity : 0 < ε/3))).and small)).exists
  let f (y : M) := scale n • (obs P x (S^[i n] y) - obs P x y)
  have cf : Continuous f := (continuous_const (y := scale n)).smul
    (((obs_cont P x).comp (c.iterate (i n))).sub (obs_cont P x))
  have fx : dist (f x) u < ε/3 := by simpa only [f,obs_zero,sub_zero] using! mem_ball.mp close
  have t : Tendsto (fun j => S^[j] x) (returns S x) (𝓝 x) := tendsto_comap
  filter_upwards [((cf.tendsto x).comp t).eventually (ball_mem_nhds _
    (by positivity : 0 < ε/3))] with j hj
  let d := scale n • (F (obs P x (S^[i n] x)) - F 0) - fderiv ℝ F 0 u
  have e : f (S^[j] x) - slope P F j u = P (d j) := by
    change _ = P (scale n • (F (obs P x (S^[i n] x)) j - F 0 j) - (fderiv ℝ F 0 u) j)
    rw [hn _ rfl,a.initial]
    simp only [f,obs,observe,sub_sub_sub_cancel_right,map_sub,map_smul,
      ← Function.iterate_add_apply,add_comm j]
    abel
  have le : dist (slope P F j u) (f (S^[j] x)) ≤ ε/3 := by
    rw [dist_comm,dist_eq_norm,e]
    exact (P.le_opNorm _).trans ((mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (d.norm_coe_le_norm j) (norm_nonneg _) (by positivity)).trans
        ((le_div_iff₀' (by positivity : 0 < ‖P‖+1)).mp (mem_ball_iff_norm.mp err).le))
  have near : dist (f (S^[j] x)) (f x) < ε/3 := mem_ball.mp hj
  exact (dist_triangle _ (f (S^[j] x)) _).trans_lt (by
    linarith [dist_triangle (f (S^[j] x)) (f x) u])

theorem near (c : Continuous S) (rays : ∀ u, ∃ i, Ray S x P i u) :
    Tendsto (slope P F) (returns S x) (𝓝 1) := by
  have t : Tendsto (fun j b => slope P F j (axis b)) (returns S x) (𝓝 axis) := by
    apply tendsto_pi_nhds.mpr
    intro b
    obtain ⟨i,hi⟩ := rays (axis b)
    exact a.column c hi
  have e : columns axis = 1 := assemble 1
  simpa only [Function.comp_def,assemble,e] using! (columns.continuous.tendsto _).comp t

end States
end ThreeBody.ReturnRows.Series
