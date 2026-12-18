module

public import ThreeBody.PredictionSpan
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-73. Transport of the eight phase and translation pairings and
the angular momentum differential at real sliding points. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Metric Filter Topology Set
open Chart (CZ)

def sheet (μ : ℚ) (K : Five → Relative) (t : Five) (y : Slide) :=
  translated μ (K (t+phasePart y)) (originPart y)

def stamp (m : Body → ℚ) (g : Slide → Z) (y : Slide) (v : Z) :=
  ((fun b : Slide => omega m (fderiv ℝ g y b) v), fderiv ℝ (moment m) (g y) v)

variable {μ h : ℚ} {K : Five → Relative} {w : Five} {k : ℕ}

@[simp] theorem sheet_zero (μ : ℚ) (K : Five → Relative) (t : Five) :
    sheet μ K t 0 = reference μ (K t) := by
  have p : phasePart 0 = 0 := rfl
  have c : originPart 0 = 0 := rfl
  simp [sheet,translated,p,c,reference]

theorem sheet_diff (image : PeriodicImage (angles μ 0 K)) (t : Five) :
    Differentiable ℝ (sheet μ K t) := by
  let c := fun y : Slide => t+phasePart y
  have dc : Differentiable ℝ c := by unfold c phasePart; fun_prop
  have eq : sheet μ K t = fun y => angles μ 0 K (c y) +
      (fun i : Coord => match i with
      | .inl (.inl (_,j)) => originPart y j
      | _ => 0) := by
    funext y i
    rcases i with ((⟨i,j⟩|⟨i,j⟩)|e) <;>
      simp [sheet,translated,angles,c,reference,scaled,graph,physical,separation]
  rw [eq]
  apply Differentiable.add ((show Differentiable ℝ (angles μ 0 K) from
    fun y => (image.analytic y).differentiableAt).comp dc)
  apply differentiable_pi.mpr
  rintro ((⟨i,j⟩|⟨i,j⟩)|e) <;> simp [originPart]
  fun_prop

theorem sheet_regular (turn : Turns μ K w) (t : Five) (y : Slide) :
    Regular (sheet μ K t y) := by
  intro i j ne
  have h := (turn (t+phasePart y)).apart 0 trivial i j ne
  simpa [sheet,translated,pos,graph,physical,separation] using h

theorem sheet_ne (turn : Turns μ K w) (t : Five) (y : Slide) (e : Body) :
    sheet μ K t y (.inr e) ≠ 0 :=
  inv_ne_zero (sheet_regular turn t y (left e) (right e) (by fin_cases e <;> decide)).ne'

theorem sheet_step (turn : Turns μ K w) (safe : Cell.Safe (masses μ) h (2^k+1))
    (bd : ∀ t, ‖reference μ (K t)‖+1 ≤ 2^k) (t : Five) :
    graphStep (masses μ) h ∘ sheet μ K t =ᶠ[𝓝 0] sheet μ K (t+(h:ℝ) • w) := by
  filter_upwards [closedBall_mem_nhds (0:Slide) zero_lt_one] with y hy
  have size : ‖originPart y‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
    (norm_le_pi_norm y _).trans (mem_closedBall_zero_iff.mp hy)
  have eq := translate_step turn safe bd (t+phasePart y) size
  rw [step_real,add_right_comm t (phasePart y)] at eq
  exact funext fun i => Complex.ofReal_injective (congrFun eq i)

theorem sheet_stamp (turn : Turns μ K w) (image : PeriodicImage (angles μ 0 K))
    (safe : Cell.Safe (masses μ) h (2^k+1)) (hn : h ≠ 0)
    (bd : ∀ t, ‖reference μ (K t)‖+1 ≤ 2^k) (t : Five) :
    ∀ᶠ y in 𝓝 (0:Slide), Room (sheet μ K t y) (2^k+1) ∧
      ∀ v : Z, stamp (masses μ) (sheet μ K (t+(h:ℝ) • w)) y
        (fderiv ℝ (graphStep (masses μ) h) (sheet μ K t y) v) =
          stamp (masses μ) (sheet μ K t) y v := by
  have room : Room (sheet μ K t 0) (2^k+1) := by
    refine ⟨sheet_regular turn t 0,?_⟩
    rw [sheet_zero]
    change ‖reference μ (K t)‖+1 < _
    linarith [bd t]
  filter_upwards [(sheet_diff image t 0).continuousAt.eventually room.near,
    (sheet_step turn safe bd t).eventuallyEq_nhds] with y a eq
  refine ⟨a,fun v => ?_⟩
  unfold stamp
  rw [← eq.eq_of_nhds]
  refine Prod.ext (funext fun b => ?_) (step_moment a safe v)
  have d := (a.diff safe).hasFDerivAt.comp y (sheet_diff image t y).hasFDerivAt
  rw [(d.congr_of_eventuallyEq eq.symm).fderiv]
  exact step_symplectic a safe hn _ _

end ThreeBody.PredictionTarget
