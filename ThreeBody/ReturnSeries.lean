module

public import ThreeBody.ReturnInterior
import Mathlib.Tactic.Positivity

/-! TB-98. One local analytic function into forward histories, five
one-sided secants and minimality suffice. Neither the connectedness
of the carrier nor a return rate is required. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget ReturnGroup ReturnCell BlockArc BlockLearn BlockCheck Filter Topology Metric Set
open Series Mixed

variable {M : Set Z} {S : M → M} {x : M} {P : Rows5} {K : Five → M}

theorem Landing.links (l : Landing x K (observe P x)) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ y in 𝓝 x, Links y L := by
  let C := ‖fderiv ℝ (point K) 0‖ + 1
  have pos : 0 < C := by unfold C; positivity
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (l.hol.eventually_analyticAt.and
    (l.hol.fderiv.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))))
  have t := (obs_cont P x).tendsto x
  rw [obs_zero] at t
  have good := l.right.and (t.eventually (ball_mem_nhds _ hr))
  refine ⟨C*‖P‖+1,le_add_of_nonneg_left (by positivity),?_⟩
  filter_upwards [eventually_eventually_nhds.mpr good] with y hy
  filter_upwards [hy] with z hz
  let u := obs P x y
  let v := obs P x z
  let d := v-u
  let line (s : ℝ) := u+s • d
  refine ⟨K ∘ line,fun s => fderiv ℝ (point K) (line s) d,?_,?_,?_⟩
  · simpa only [Function.comp_apply,line,zero_smul,add_zero] using! hy.self_of_nhds.1
  · simpa only [Function.comp_apply,line,one_smul,d,add_sub_cancel] using! hz.1
  intro s hs
  have mem : line s ∈ ball (0:Five) r := by
    have e : line s = (1-s) • u + s • v := by
      simp only [line,d,smul_sub,sub_smul,one_smul]; abel
    rw [e]
    exact convex_ball _ _ hy.self_of_nhds.2 hz.2 (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have der : HasDerivAt line d s := by
    simpa [line] using ((hasDerivAt_id' s).smul_const d).const_add u
  refine ⟨((sub mem).1.differentiableAt.hasFDerivAt.comp_hasDerivAt s der).hasDerivWithinAt,?_⟩
  have le : ‖d‖ ≤ ‖P‖ * dist z y := by
    change ‖P (z.val-x.val) - P (y.val-x.val)‖ ≤ ‖P‖ * dist z.val y.val
    rw [← map_sub,sub_sub_sub_cancel_right,dist_eq_norm]
    exact P.le_opNorm _
  apply ((fderiv ℝ (point K) (line s)).le_opNorm d).trans
  apply (mul_le_mul (show ‖fderiv ℝ (point K) (line s)‖ ≤ C from le_of_lt (sub mem).2)
    le (norm_nonneg _) pos.le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg

theorem Landing.rays (l : Landing x K (observe P x)) (R : Rotation S x) (u : Five) :
    ∃ i, Ray S x P i u := by
  let v (n : ℕ) := (scale n)⁻¹ • u
  have t : Tendsto v atTop (𝓝 0) := by
    simpa only [v,scale,inv_pow,zero_smul] using!
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
        (by norm_num)).smul (tendsto_const_nhds (x := u))
  have near := l.cont.tendsto.comp t
  rw [l.start] at near
  apply NormalRows.sample R x near
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [t.eventually l.left] with n hn
  change u = scale n • readAt (observe P x) (K (v n))
  rw [hn,show v n = _ from rfl,smul_inv_smul₀ (by unfold scale; positivity)]

variable [CompactSpace M] {p : Body → ℚ} {h : ℚ} {k : ℕ} {F : Five → Series.Record}

theorem Series.States.localLaw (a : States S x P F) (m : Mesh p h S k)
    (R : Rotation S x) (axes : ∀ b, Secant S x P (axis b)) :
    ∃ K Q r, LocalLaw R K Q r := by
  obtain ⟨K,l⟩ := a.landing R axes
  obtain ⟨L,hl,links⟩ := l.links
  obtain ⟨B,i,test⟩ := a.shifts m.cont (l.rays R)
  exact test.of_links m R links hl

def SeriesReturns (q : Query) (σ : ℚ) : Prop :=
  ∃ (M : Set Z) (_ : CompactSpace M) (S : M → M) (x : M) (d k : ℕ),
    x.val = graph q.input.p q.input.v ∧ 1 ≤ k ∧ σ ≠ 0 ∧ Mesh q.m (σ/2^d) S k ∧
    moment q.m x.val 2 ≠ 0 ∧ (∀ y : M, DenseRange (fun j : ℕ => S^[j] y)) ∧
    ∃ P F, States S x P F ∧ ∀ b, Secant S x P (axis b)

variable {q : Query} {σ : ℚ}

theorem SeriesReturns.real (a : SeriesReturns q σ) (pos : ∀ i, 0 < q.m i) : RealSheets q σ := by
  obtain ⟨M,compact,S,x,d,k,start,hk,hn,m,spin,minimal,P,F,f,axes⟩ := a
  obtain ⟨R⟩ := f.rotation m.cont minimal
  obtain ⟨K,Q,r,law⟩ := f.localLaw m R axes
  exact law.real m start hk hn spin pos

theorem SeriesReturns.finite (a : SeriesReturns q σ) (pos : ∀ i, 0 < q.m i) :
    FiniteRules q σ := finite_iff.mpr (a.real pos)

theorem series_predict : ReturnCell.Prediction SeriesReturns := by
  obtain ⟨e,run⟩ := real_predict
  refine ⟨e,?_⟩
  intro m x v σ q pos apart geom
  exact run m x v σ pos apart (geom.real pos)

end ThreeBody.ReturnRows
