module

public import ThreeBody.RateRefinement
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-224. Vary a column of the initial defect, holding every seed
operator fixed. The approximant is the Taylor sum of the finite iterate,
not a polynomial selected independently at each perturbed launch. -/
@[expose] public noncomputable section
namespace ThreeBody.PointResponse
open RateRefinement PlanetaryBlocks Metric Set Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem partial_analytic {f : ℂ × ℂ → E} {x : ℂ × ℂ}
    (h : AnalyticAt ℂ f x) (j : ℕ) :
    AnalyticAt ℂ (fun u : ℂ × ℂ => iteratedDeriv j (fun z => f (u.1,z)) u.2) x := by
  induction j with
  | zero => simpa
  | succ j ih =>
    let g := fun u : ℂ × ℂ => iteratedDeriv j (fun z => f (u.1,z)) u.2
    let v : ℂ × ℂ := (0,1)
    have a : AnalyticAt ℂ g x := ih
    refine (((ContinuousLinearMap.apply ℂ E v).analyticAt _).comp a.fderiv).congr ?_
    filter_upwards [a.eventually_analyticAt] with u hu
    have d : HasDerivAt (fun z : ℂ => (u.1,z)) v u.2 :=
      HasDerivAt.prodMk (hasDerivAt_const u.2 u.1) (hasDerivAt_id' u.2)
    rw [iteratedDeriv_succ]
    exact (hu.differentiableAt.hasFDerivAt.comp_hasDerivAt u.2
      (f := fun z => (u.1,z)) d).deriv.symm

variable (P Q J A : E →L[ℂ] E) (b c : E) (N : ℂ × E → E)

def trunc (m : ℕ) (ξ : ℂ) :=
  ∑ j ∈ Finset.range m, coeff (stage (update (1-P*Q) P Q J A (b + ξ • c) N) m) j

private theorem trunc_hol (origin : AnalyticAt ℂ N (0,0)) (m : ℕ) :
    Differentiable ℂ (trunc P Q J A b c N m) := by
  intro ξ
  let f := fun n (u : ℂ × ℂ) => stage (update (1-P*Q) P Q J A (b + u.1 • c) N) n u.2
  have germ (n : ℕ) : AnalyticAt ℂ (f n) (ξ,0) ∧ f n (ξ,0) = 0 := by
    induction n with
    | zero => exact ⟨analyticAt_const,rfl⟩
    | succ n ih =>
      have hn : AnalyticAt ℂ N ((ξ,(0:ℂ)).2, f n (ξ,0)) := by rw [ih.2]; exact origin
      have hn' := hn.comp (f := fun u : ℂ × ℂ => (u.2,f n u)) (analyticAt_snd.prod ih.1)
      refine ⟨?_,by simp [f, stage, update]⟩
      change AnalyticAt ℂ (fun u : ℂ × ℂ => u.2 • ((1-P*Q) (f n u) +
        P (b + u.1 • c + J (A (f n u) + Q (N (u.2, f n u)))))) (ξ,0)
      exact analyticAt_snd.smul ((((1-P*Q).analyticAt _).comp ih.1).add
        ((P.analyticAt _).comp ((analyticAt_const.add (analyticAt_fst.smul analyticAt_const)).add
          ((J.analyticAt _).comp (((A.analyticAt _).comp ih.1).add ((Q.analyticAt _).comp hn'))))))
  unfold trunc coeff
  apply DifferentiableAt.fun_sum
  intro j _
  have t := (partial_analytic (germ m).1 j).comp (f := fun w : ℂ => (w,(0:ℂ)))
    (show AnalyticAt ℂ (fun w : ℂ => (w,(0:ℂ))) ξ from analyticAt_id.prod analyticAt_const)
  exact t.differentiableAt.const_smul _

private theorem limit_bound {ρ R : ℝ} (hr : 0 < ρ) {f : ℕ → ℂ → E} {e : ℂ → E}
    (hol : ∀ n, Differentiable ℂ (f n))
    (bound : ∀ ξ ∈ ball (0:ℂ) ρ, ‖e ξ‖ ≤ R ∧ ∀ n, ‖f n ξ - e ξ‖ ≤ 3*R/2^n) :
    DifferentiableOn ℂ e (ball 0 ρ) ∧ ‖deriv e 0‖ ≤ 2*R/ρ ∧
      ∀ n, ‖deriv (f n) 0 - deriv e 0‖ ≤ 6*R/2^n/ρ := by
  have uni : TendstoUniformlyOn f e atTop (ball 0 ρ) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    have t := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (3*R)
    rw [mul_zero] at t
    filter_upwards [t.eventually (gt_mem_nhds he)] with n hn ξ hx
    rw [dist_comm,dist_eq_norm_sub]
    exact ((bound ξ hx).2 n).trans_lt (by simpa [div_pow,div_eq_mul_inv] using hn)
  have de := uni.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => (hol n).differentiableOn) isOpen_ball
  have cauchy {g : ℂ → E} {C : ℝ} (hg : DifferentiableOn ℂ g (ball 0 ρ))
      (bc : ∀ ξ ∈ ball (0:ℂ) ρ, ‖g ξ‖ ≤ C) : ‖deriv g 0‖ ≤ 2*C/ρ := by
    have sub := closedBall_subset_ball (x := (0:ℂ)) (show ρ/2 < ρ by linarith)
    exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < ρ/2)
      (hg.mono (closure_ball_subset_closedBall.trans sub)).diffContOnCl
      (fun ξ hx => bc ξ (sub (sphere_subset_closedBall hx)))).trans_eq (by ring)
  refine ⟨de,cauchy de (fun ξ h => (bound ξ h).1),fun n => ?_⟩
  have h := cauchy ((hol n).differentiableOn.sub de) (fun ξ h => (bound ξ h).2 n)
  rw [deriv_sub (hol n 0) (de.differentiableAt (ball_mem_nhds _ hr))] at h
  exact h.trans_eq (by ring)

/-- The stronger scalar margin leaves `R/8` for the complex column.
Only the unperturbed nonlinear remainder is tested. -/
theorem response {R ρ d M H ε δ B : ℝ} (hr : 0 < R) (hρ : 0 < ρ)
    (room : 2*M^2*ρ ≤ R/8) (inj : Function.Injective P)
    (hd : ‖1-P*Q‖ ≤ d) (hp : ‖P‖ ≤ M) (hq : ‖Q‖ ≤ M)
    (hj : ‖J‖ ≤ H) (ha : ‖A‖ ≤ ε) (hb : ‖b‖ ≤ M*δ) (hc : ‖c‖ ≤ M)
    (origin : AnalyticAt ℂ N (0,0))
    (hn : ∀ u : ℂ × E, ‖u.1‖ ≤ 2 → ‖u.2‖ ≤ 4*R →
      DifferentiableAt ℂ N u ∧ ‖N u‖ ≤ B)
    (test : 2*(d*(4*R) + M*(M*δ + H*(ε*(4*R)+M*B))) ≤ R/8) :
    ∃ e : ℂ → E, (∀ ξ ∈ ball (0:ℂ) ρ, ‖e ξ‖ ≤ R ∧
      Q (e ξ) = b + ξ • c + J (A (e ξ) + Q (N (1,e ξ))) ∧
      ∀ n, ‖trunc P Q J A b c N n ξ - e ξ‖ ≤ 3*R/2^n) ∧
      DifferentiableOn ℂ e (ball 0 ρ) ∧ ‖deriv e 0‖ ≤ 2*R/ρ ∧
      ∀ n, ‖deriv (trunc P Q J A b c N n) 0 - deriv e 0‖ ≤ 6*R/2^n/ρ := by
  have margin : 2*(d*(4*R) + M*(M*(δ+ρ) + H*(ε*(4*R)+M*B))) ≤ R/4 := by
    linarith
  have each (ξ : ℂ) (hx : ξ ∈ ball (0:ℂ) ρ) :
      ∃ e : E, ‖e‖ ≤ R ∧ Q e = b + ξ • c + J (A e + Q (N (1,e))) ∧
        ∀ n, ‖trunc P Q J A b c N n ξ - e‖ ≤ 3*R/2^n := by
    refine refine_frame hr inj hd hp hq hj ha ?_ hn margin
    rw [mem_ball,dist_zero_right] at hx
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,mul_add,mul_comm M ρ]
    exact add_le_add hb (mul_le_mul hx.le hc (norm_nonneg _) hρ.le)
  choose! e he using each
  exact ⟨e,he,limit_bound hρ (trunc_hol P Q J A b c N origin)
    (fun ξ h => ⟨(he ξ h).1,(he ξ h).2.2⟩)⟩

end ThreeBody.PointResponse
