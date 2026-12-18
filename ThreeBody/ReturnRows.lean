module

public import ThreeBody.PredictionInvariant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-98. A sliding layer and physical normals of arbitrary dimensions.
The two diagonal blocks need not be identities. Only their restrictions
to real arguments at real slides enter the dynamical test. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget Metric Set Filter Topology

abbrev Row (d : ℕ) := Fin d → ℂ
abbrev Box (s m : ℕ) := Row s × Row m × Row 3

variable {s m : ℕ} {f : Box s m → Box s m} {R : ℝ}

def slide (s m : ℕ) : Row s →L[ℂ] Box s m := ContinuousLinearMap.inl ℂ _ _

@[simp] theorem slide_norm (a : Row s) : ‖slide s m a‖ = ‖a‖ := by
  change ‖(a,(0:Row m × Row 3))‖ = _
  simp

def RealRows (f : Box s m → Box s m) : Prop :=
  ∃ (A : Row s →L[ℂ] Row s) (B : Row m →L[ℂ] Row m), ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧
    ∀ᶠ a : Fin s → ℝ in 𝓝 0,
      let z := slide s m (Chart.embed a)
      f z = slide s m (A (Chart.embed a)) ∧
      ∀ b : Fin m → ℝ, (fderiv ℂ f z (0,Chart.embed b,0)).2.1 = B (Chart.embed b)

structure Rows (f : Box s m → Box s m) (R : ℝ) : Prop where
  pos : 0 < R
  hol : AnalyticOnNhd ℂ f (closedBall 0 (2*R))
  cap : ∀ x ∈ closedBall (0:Box s m) (2*R), ‖f x‖ ≤ 1
  flat : ∀ a : Row s, ‖a‖ ≤ R → ‖f (slide s m a)‖ ≤ ‖a‖ ∧ (f (slide s m a)).2 = 0
  middle : ∀ a : Row s, ‖a‖ ≤ R → ∀ b : Row m,
    ‖(fderiv ℂ f (slide s m a) (0,b,0)).2.1‖ ≤ ‖b‖
  frozen : ∀ x : Box s m, ‖x‖ ≤ R → (f x).2.2 = x.2.2

private theorem extend {D : Box s m →L[ℂ] Box s m} {B : Row m →L[ℂ] Row m}
    (real : ∀ b : Fin m → ℝ, (D (0,Chart.embed b,0)).2.1 = B (Chart.embed b))
    (b : Row m) : (D (0,b,0)).2.1 = B b := by
  let u := Chart.embed (fun i => (b i).re)
  let v := Chart.embed (fun i => (b i).im)
  have eq : b = u + Complex.I • v := by
    funext i
    apply Complex.ext <;> simp [u,v]
  have sum : (0,b,(0:Row 3)) = ((0,u,0) : Box s m) + Complex.I • (0,v,0) := by
    simp [eq]
  rw [sum,map_add,map_smul]
  change (D (0,u,0)).2.1 + Complex.I • (D (0,v,0)).2.1 = B b
  rw [real,real,← map_smul,← map_add,← eq]

private theorem contract {d : ℕ} {A : Row d →L[ℂ] Row d} (h : ‖A‖ ≤ 1) (x : Row d) :
    ‖A x‖ ≤ ‖x‖ := (A.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) h)

theorem RealRows.promote (test : RealRows f) (hr : 0 < R)
    (hol : AnalyticOnNhd ℂ f (closedBall 0 (2*R)))
    (cap : ∀ x ∈ closedBall (0:Box s m) (2*R), ‖f x‖ ≤ 1)
    (bias : (fun x => (f x).2.2) =ᶠ[𝓝 0] fun x => x.2.2) : Rows f R := by
  obtain ⟨A,B,ha,hb,g⟩ := test
  have hp : 0 < 2*R := by positivity
  have room {E : Type} [NormedAddCommGroup E] {a : E} (h : ‖a‖ ≤ R) :
      a ∈ ball 0 (2*R) := mem_ball_zero_iff.mpr (by linarith)
  have maps : MapsTo (slide s m) (ball 0 (2*R)) (closedBall 0 (2*R)) := by
    intro a h
    simpa using (mem_ball_zero_iff.mp h).le
  refine ⟨hr,hol,cap,?_,?_,?_⟩
  · intro a h
    have eq := real_slice_identity hp (hol.comp (fun x _ => (slide s m).analyticAt x) maps)
      (g := slide s m ∘ A) (fun x _ => ((slide s m).analyticAt _).comp (A.analyticAt x))
      (g.mono fun _ e => e.1) (room h)
    simp only [Function.comp_apply] at eq
    rw [eq,slide_norm]
    exact ⟨contract ha _,rfl⟩
  · intro a h b
    have real (v : Fin m → ℝ) :
        (fderiv ℂ f (slide s m a) (0,Chart.embed v,0)).2.1 = B (Chart.embed v) := by
      let w : Box s m := (0,Chart.embed v,0)
      have d : AnalyticOnNhd ℂ (fun z => (fderiv ℂ f (slide s m z) w).2.1) (ball 0 (2*R)) :=
        fun z hz => analyticAt_fst.comp (analyticAt_snd.comp
          (((ContinuousLinearMap.apply ℂ (Box s m) w).analyticAt _).comp
            ((hol.fderiv _ (maps hz)).comp ((slide s m).analyticAt z))))
      exact real_slice_identity hp d (fun _ _ => analyticAt_const (v := B (Chart.embed v)))
        (g.mono fun _ e => e.2 v) (room h)
    rw [extend real]
    exact contract hb b
  · have a : AnalyticOnNhd ℂ (fun x => (f x).2.2) (ball 0 (2*R)) :=
      fun x hx => analyticAt_snd.comp (analyticAt_snd.comp (hol x (ball_subset_closedBall hx)))
    have b : AnalyticOnNhd ℂ (fun x : Box s m => x.2.2) (ball 0 (2*R)) :=
      fun _ _ => analyticAt_snd.comp analyticAt_snd
    exact fun _ hx => a.eqOn_of_preconnected_of_eventuallyEq b
      (convex_ball _ _).isPreconnected (mem_ball_self hp) bias (room hx)

end ThreeBody.ReturnRows
