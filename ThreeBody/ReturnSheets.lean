module

public import ThreeBody.PredictionIsotropy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! TB-98. Propagate two launch-germ identities to every mesh center.
Only qualitative density is used; germ sizes may depend on the center. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget BlockArc BlockLearn Filter Topology Metric Set

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {k : ℕ}
  {G : M → Slide → Z} {x : M} {g g' : Slide → Z} {J : Vec 3}

def Overlap (G : M → Slide → Z) : Prop :=
  ∀ y, ∀ V ∈ 𝓝 (0:Slide), ∀ᶠ z in 𝓝 y, ∃ a ∈ V, G z =ᶠ[𝓝 0] fun u => G y (a+u)

def Flat (p : Body → ℚ) (J : Vec 3) (g : Slide → Z) : Prop :=
  ∀ᶠ a in 𝓝 (0:Slide), moment p (g a) = J ∧
    ∀ u v, massForm p (fderiv ℝ g a u) (fderiv ℝ g a v) = 0

structure Pattern (p : Body → ℚ) (h : ℚ) (S : M → M) (k : ℕ) (G : M → Slide → Z) : Prop where
  center : ∀ y : M, G y 0 = y.val
  inside : ∀ y : M, ‖y.val‖ ≤ 2^k/2
  regular : ∀ y : M, Regular y.val
  hol : ∀ y, AnalyticAt ℝ (G y) 0
  graph : ∀ y, ∀ᶠ a in 𝓝 0, liftState (G y a) = G y a
  overlap : Overlap G
  move : ∀ y, graphStep p h ∘ G y =ᶠ[𝓝 0] G (S y)

private theorem spin_hol (p : Body → ℚ) (z : Z) : AnalyticAt ℝ (moment p) z := by
  refine analyticAt_pi_iff.mpr fun i => ?_
  have coord (j : Coord) : AnalyticAt ℝ (fun x : Z => x j) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Coord => ℝ) j).analyticAt _
  unfold moment angular weighted
  refine Finset.univ.analyticAt_fun_sum fun j _ => analyticAt_const.mul ?_
  fin_cases i <;> simp [cross,pos,vel] <;>
    exact ((coord _).mul (coord _)).sub ((coord _).mul (coord _))

private theorem pull_hol (p : Body → ℚ) {a : Slide} (hg : AnalyticAt ℝ g a) (u v : Slide) :
    AnalyticAt ℝ (fun b => massForm p (fderiv ℝ g b u) (fderiv ℝ g b v)) a := by
  have d (w : Slide) : AnalyticAt ℝ (fun b => fderiv ℝ g b w) a :=
    ((ContinuousLinearMap.apply ℝ Z w).analyticAt _).comp hg.fderiv
  exact ((massForm p).analyticAt_bilinear _).comp
    (f := fun b => (fderiv ℝ g b u,fderiv ℝ g b v)) ((d u).prod (d v))

/-- A flat subgerm anywhere on an analytic ball fixes the two
identities near its center, regardless of the radius of the subgerm. -/
theorem Flat.extend {r : ℝ} {a : Slide} (ha : a ∈ ball 0 r)
    (hol : AnalyticOnNhd ℝ g (ball 0 r))
    (same : g' =ᶠ[𝓝 0] fun u => g (a+u)) (flat : Flat p J g') : Flat p J g := by
  have toZero : Tendsto (fun b => b-a) (𝓝 a) (𝓝 0) := by
    simpa using (show Continuous (fun b => b-a) by fun_prop).tendsto a
  have localLaw : ∀ᶠ b in 𝓝 a, moment p (g b) = J ∧
      ∀ u v, massForm p (fderiv ℝ g b u) (fderiv ℝ g b v) = 0 := by
    filter_upwards [toZero.eventually flat,toZero.eventually same,
      toZero.eventually (same.fderiv (𝕜 := ℝ))] with b law eq de
    rw [eq,de,fderiv_comp_add_left,add_sub_cancel] at law
    exact law
  have spin : AnalyticOnNhd ℝ (moment p ∘ g) (ball 0 r) :=
    fun b hb => (spin_hol p _).comp (hol b hb)
  have hr : 0 < r := (dist_nonneg.trans_lt (mem_ball.mp ha))
  have connected := (convex_ball (0:Slide) r).isPreconnected
  filter_upwards [ball_mem_nhds (0:Slide) hr] with b hb
  refine ⟨spin.eqOn_of_preconnected_of_eventuallyEq
    (g := fun _ => J) (fun _ _ => analyticAt_const) connected ha
    (localLaw.mono fun _ e => e.1) hb,fun u v => ?_⟩
  have pull : AnalyticOnNhd ℝ (fun w => massForm p (fderiv ℝ g w u) (fderiv ℝ g w v))
      (ball 0 r) := fun w hw => pull_hol p (hol w hw) u v
  exact pull.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => (0:ℝ))
    (fun _ _ => analyticAt_const) connected ha (localLaw.mono fun _ e => e.2 u v) hb

namespace Pattern
variable (t : Pattern p h S k G)
include t

theorem room (y : M) : Room (G y 0) (2^k+1) := by
  refine ⟨by rw [t.center]; exact t.regular y,?_⟩
  rw [(t.graph y).self_of_nhds,t.center]
  linarith [t.inside y,pow_pos (by norm_num : (0:ℝ) < 2) k]

theorem step (y : M) : realStep p h y = (S y).val := by
  have eq := (t.move y).eq_of_nhds
  rw [Function.comp_apply,graphStep,Function.comp_apply,(t.graph y).self_of_nhds,
    t.center,t.center] at eq
  exact eq

theorem advance (safe : Cell.Safe p h (2^k+1)) (hn : h ≠ 0)
    (y : M) (flat : Flat p J (G y)) : Flat p J (G (S y)) := by
  filter_upwards [flat,(t.hol y).eventually_analyticAt,(t.move y).eventuallyEq_nhds,
    (t.hol y).continuousAt.eventually (t.room y).near] with a law hol eq room
  have d := (room.diff safe).hasFDerivAt.comp a hol.differentiableAt.hasFDerivAt
  constructor
  · rw [← eq.eq_of_nhds,Function.comp_apply]
    exact (cell_moment (step_arc safe room.2.le)).trans law.1
  intro u v
  rw [(d.congr_of_eventuallyEq eq.symm).fderiv]
  exact (step_symplectic room safe hn _ _).trans (law.2 u v)

theorem propagate (safe : Cell.Safe p h (2^k+1)) (hn : h ≠ 0)
    (dense : DenseRange (fun i : ℕ => S^[i] x)) (initial : Flat p J (G x)) (y : M) :
    Flat p J (G y) := by
  have orbit (i : ℕ) : Flat p J (G (S^[i] x)) := by
    induction i with
    | zero => exact initial
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact t.advance safe hn _ ih
  obtain ⟨r,hr,hol⟩ := Metric.mem_nhds_iff.mp (t.hol y).eventually_analyticAt
  obtain ⟨i,a,ha,same⟩ := dense.mem_nhds (t.overlap y _ (ball_mem_nhds 0 hr))
  exact Flat.extend ha (fun _ hu => hol hu) same (orbit i)

end Pattern
end ThreeBody.ReturnRows
