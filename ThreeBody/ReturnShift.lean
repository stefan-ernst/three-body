module

public import ThreeBody.ReturnMixed

/-! TB-98. First-order displacements based at *fixed visits* determine
the differential of every fixed return on the nearby carrier. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open BlockArc PredictionTarget ReturnGroup Filter Topology Set Mixed

variable {M : Set Z} {p : Body → ℚ} {h : ℚ} {S : M → M} {x y : M} {k : ℕ}
  {P : Rows5} {B : Five → Matrix5} {i : Five → ℕ → ℕ} {V : Set M} {G : Five → Z}

def obs (P : Rows5) (x y : M) := observe P x y.val

theorem obs_cont (P : Rows5) (x : M) : Continuous (obs P x) :=
  P.continuous.comp (continuous_subtype_val.sub continuous_const)

@[simp] theorem obs_zero (P : Rows5) (x : M) : obs P x x = 0 := observe_zero _ _

def Increments (S : M → M) (x : M) (P : Rows5) (B : Five → Matrix5)
    (i : Five → ℕ → ℕ) (y : M) : Prop :=
  ∀ j : ℕ, S^[j] x = y → ∀ u, Tendsto
    (fun n => scale n • (obs P x (S^[i u n] y) - obs P x y)) atTop (𝓝 (B (obs P x y) u))

structure ShiftTest (S : M → M) (x : M) (P : Rows5) (B : Five → Matrix5)
    (i : Five → ℕ → ℕ) : Prop where
  cut : Cut S x P
  hol : AnalyticAt ℝ B 0
  base : B 0 = 1
  small : ∀ u, Tendsto (fun n => S^[i u n] x) atTop (𝓝 x)
  shifts : ∀ᶠ y in 𝓝 x, Increments S x P B i y

def dual (B : Five → Matrix5) (a : Five) := Ring.inverse (B a)

theorem undo_left {a : Five} (e : IsUnit (B a)) (u : Five) : dual B a (B a u) = u := by
  change (Ring.inverse (B a) * B a) u = _
  rw [Ring.inverse_mul_cancel _ e]; rfl

theorem undo_right {a : Five} (e : IsUnit (B a)) (u : Five) : B a (dual B a u) = u := by
  change (B a * Ring.inverse (B a)) u = _
  rw [Ring.mul_inverse_cancel _ e]; rfl

namespace ShiftTest

structure Patch (S : M → M) (x : M) (P : Rows5) (B : Five → Matrix5)
    (i : Five → ℕ → ℕ) (G : Five → Z) (V : Set M) : Prop where
  test : ShiftTest S x P B i
  opened : IsOpen V
  start : x ∈ V
  read : ∀ y ∈ V, G (obs P x y) = y.val
  back : ∀ y ∈ V, AnalyticAt ℝ G (obs P x y)
  field : ∀ y ∈ V, AnalyticAt ℝ B (obs P x y)
  inv : ∀ y ∈ V, AnalyticAt ℝ (dual B) (obs P x y)
  unit : ∀ y ∈ V, IsUnit (B (obs P x y))
  inc : ∀ y ∈ V, Increments S x P B i y

variable (a : ShiftTest S x P B i)
include a

theorem ray (u : Five) : Ray S x P (i u) u := by
  refine ⟨a.small u,?_⟩
  simpa only [obs_zero,sub_zero,a.base,one_apply_eq_self] using!
    a.shifts.self_of_nhds 0 rfl u

theorem inverse : AnalyticAt ℝ (dual B) 0 := by
  have h : AnalyticAt ℝ Ring.inverse (B 0) := by
    rw [a.base]
    exact analyticAt_inverse (𝕜 := ℝ) (1 : Matrix5ˣ)
  exact h.comp a.hol

theorem patch (R : Rotation S x) : ∃ G V, Patch S x P B i G V := by
  obtain ⟨G,back,_,read⟩ := a.cut.inverse R (observe_hol P x) (observe_zero P x)
    (observe_deriv P x)
  have t := (obs_cont P x).tendsto x
  rw [obs_zero] at t
  have units := a.hol.continuousAt.eventually (Units.isOpen.eventually_mem
    (show IsUnit (B 0) by rw [a.base]; exact isUnit_one))
  obtain ⟨V,sub,op,mem⟩ := mem_nhds_iff.mp (read.and ((t.eventually back.eventually_analyticAt).and
    ((t.eventually a.hol.eventually_analyticAt).and ((t.eventually a.inverse.eventually_analyticAt).and
      ((t.eventually units).and a.shifts)))))
  exact ⟨G,V,a,op,mem,fun _ h => (sub h).1,fun _ h => (sub h).2.1,
    fun _ h => (sub h).2.2.1,fun _ h => (sub h).2.2.2.1,fun _ h => (sub h).2.2.2.2.1,
    fun _ h => (sub h).2.2.2.2.2⟩

theorem arrive (R : Rotation S x) (u : Five) (y : M) :
    Tendsto (fun n => S^[i u n] y) atTop (𝓝 y) := by
  simpa only [Function.comp_def,Function.uncurry_apply_pair,R.zero,R.shift] using!
    (R.joint.tendsto (x,y)).comp ((a.small u).prodMk_nhds tendsto_const_nhds)

end ShiftTest

namespace ShiftTest.Patch

def lag (p : Body → ℚ) (h : ℚ) (P : Rows5) (x : M) (G : Five → Z) (j : ℕ) :=
  observe P x ∘ (realStep p h)^[j] ∘ G

variable (b : Patch S x P B i G V) (m : Mesh p h S k) (R : Rotation S x)
include b m

theorem value (j : ℕ) (hy : y ∈ V) :
    lag p h P x G j (obs P x y) = obs P x (S^[j] y) := by
  simp only [lag,Function.comp_apply,b.read y hy,m.along]; rfl

theorem analytic (j : ℕ) (hy : y ∈ V) : AnalyticAt ℝ (lag p h P x G j) (obs P x y) := by
  have f : AnalyticAt ℝ (realStep p h)^[j] (G (obs P x y)) := by
    rw [b.read _ hy]; exact m.hol j y
  exact (P.analyticAt _).comp ((f.comp (b.back y hy)).sub analyticAt_const)

include R

private theorem fixed (j : ℕ) (hy : y ∈ V) (hz : S^[j] y ∈ V)
    (l : ℕ) (visit : S^[l] x = y) (u : Five) :
    fderiv ℝ (lag p h P x G j) (obs P x y) (B (obs P x y) u) =
      B (obs P x (S^[j] y)) u := by
  have t := b.test.arrive R u y
  have next : S^[j+l] x = S^[j] y := by rw [Function.iterate_add_apply,visit]
  have lim := strict (b.analytic m j hy).hasStrictFDerivAt
    (((obs_cont P x).tendsto y).comp t) tendsto_const_nhds (b.inc y hy l visit u)
  refine tendsto_nhds_unique_of_eventuallyEq lim (b.inc _ hz _ next u) ?_
  filter_upwards [t.eventually (b.opened.mem_nhds hy)] with n hn
  simp only [Function.comp_apply,b.value m _ hn,b.value m _ hy,
    ← Function.iterate_add_apply,add_comm j]

theorem transfer (j : ℕ) (hy : y ∈ V) (hz : S^[j] y ∈ V) (w : Five) :
    fderiv ℝ (lag p h P x G j) (obs P x y) w =
      B (obs P x (S^[j] y)) (dual B (obs P x y) w) := by
  let u := dual B (obs P x y) w
  have left : ContinuousAt (fun z => fderiv ℝ (lag p h P x G j) (obs P x z)
      (B (obs P x z) u)) y :=
    ((b.analytic m j hy).fderiv.continuousAt.comp (obs_cont P x).continuousAt).clm_apply
      (((b.field y hy).continuousAt.comp (obs_cont P x).continuousAt).clm_apply continuousAt_const)
  have right : ContinuousAt (fun z => B (obs P x (S^[j] z)) u) y :=
    ((b.field _ hz).continuousAt.comp (f := obs P x ∘ S^[j]) ((obs_cont P x).comp (m.cont.iterate j)).continuousAt
      ).clm_apply continuousAt_const
  obtain ⟨r,_,t⟩ := lateVisits R y
  have eq := tendsto_nhds_unique_of_eventuallyEq (left.tendsto.comp t) (right.tendsto.comp t)
  have h := eq (by
    filter_upwards [t.eventually (b.opened.mem_nhds hy),
      ((m.cont.iterate j).tendsto y |>.comp t).eventually (b.opened.mem_nhds hz)] with n e f
    exact b.fixed m R j e f (r n) rfl u)
  simpa only [u,undo_right (b.unit y hy)] using h

theorem along (j : ℕ) {γ : ℝ → M} {t : ℝ} {w : Z} (hy : γ t ∈ V)
    (hz : S^[j] (γ t) ∈ V)
    (d : HasDerivWithinAt (fun s => (γ s).val) w (Icc 0 1) t) :
    HasDerivWithinAt (fun s => obs P x (S^[j] (γ s)))
      (B (obs P x (S^[j] (γ t))) (dual B (obs P x (γ t)) (P w))) (Icc 0 1) t := by
  rw [← b.transfer m R j hy hz]
  have c : ContinuousWithinAt γ (Icc 0 1) t := tendsto_subtype_rng.mpr d.continuousWithinAt
  have dq : HasDerivWithinAt (fun s => obs P x (γ s)) (P w) (Icc 0 1) t :=
    P.hasFDerivAt.comp_hasDerivWithinAt t (d.sub_const x.val)
  apply ((b.analytic m j hy).differentiableAt.hasFDerivAt.comp_hasDerivWithinAt t dq
    ).congr_of_eventuallyEq _ (b.value m j hy).symm
  filter_upwards [c.eventually (b.opened.mem_nhds hy)] with s hs
  exact (b.value m j hs).symm

end ShiftTest.Patch
end ThreeBody.ReturnRows
