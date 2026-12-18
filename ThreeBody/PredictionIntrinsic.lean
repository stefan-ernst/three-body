module

public import ThreeBody.PredictionExact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-73. The uniform two-sided atlas follows from the physical
motion, nonresonance, immersion, periodicity and positive axial spin. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc BlockLearn Set

variable {μ h : ℚ} {K : Five → Relative} {w : Five}

theorem Turns.moment_eq (turn : Turns μ K w) (image : PeriodicImage (angles μ 0 K))
    (nr : Nonresonant w) (s t : Five) :
    moment (masses μ) (angles μ 0 K s) = moment (masses μ) (angles μ 0 K t) := by
  funext i
  have cont : Continuous (angles μ 0 K) :=
    continuous_iff_continuousAt.mpr fun y => (image.analytic y).continuousAt
  refine nr.constant (f := fun y => moment (masses μ) (angles μ 0 K y) i)
    ((continuous_apply i).comp ((moment_smooth _).continuous.comp cont))
    (fun y j => by simp only [image.period]) 0 ?_ s t
  intro n _ y
  have eq := (turn y).conserved isOpen_univ isPreconnected_univ
    (mem_univ (1/(2:ℝ)^n)) (mem_univ 0)
  rw [angles_zero,angles_zero]
  simpa only [zero_smul,add_zero] using! congrFun eq.2.1 i

theorem Turns.pairing (turn : Turns μ K w) (image : PeriodicImage (angles μ 0 K))
    {k : ℕ} (safe : Cell.Safe (masses μ) h (2^k+1)) (hn : h ≠ 0)
    (bd : ∀ t, ‖reference μ (K t)‖+1 ≤ 2^k) (t u v : Five) :
    let T := fderiv ℝ (angles μ 0 K)
    massForm (masses μ) (T (t+(h:ℝ) • w) u) (T (t+(h:ℝ) • w) v) =
      massForm (masses μ) (T t u) (T t v) := by
  let G := angles μ 0 K
  let S := graphStep (masses μ) h
  have e : S ∘ G = fun y => G (y+(h:ℝ) • w) := by
    funext y
    have eq := sample_orbit safe (turn y) (fun r => (le_add_of_nonneg_right zero_le_one).trans
      (bd (y+r • w))) 1
    simp only [Nat.cast_one,one_mul,zero_smul,add_zero] at eq
    simp only [Function.comp_apply,G,angles_zero]
    exact eq
  have a : Room (G t) (2^k+1) := by
    rw [show G t = reference μ (K t) from angles_zero ..]
    refine ⟨by rw [← sheet_zero μ K t]; exact sheet_regular turn t 0,?_⟩
    change ‖reference μ (K t)‖+1 < _
    linarith [bd t]
  have d := (a.diff safe).hasFDerivAt.comp t (image.analytic t).differentiableAt.hasFDerivAt
  have same : fderiv ℝ (angles μ 0 K) (t+(h:ℝ) • w) =
      (fderiv ℝ S (G t)).comp (fderiv ℝ G t) := by
    rw [← fderiv_comp_add_right,← e]
    exact d.fderiv
  dsimp only
  rw [same]
  exact step_symplectic a safe hn _ _

theorem Turns.isotropic (turn : Turns μ K w) (image : PeriodicImage (angles μ 0 K))
    (nr : Nonresonant w) : Isotropic (masses μ) (angles μ 0 K) := by
  obtain ⟨k,bd⟩ := angles_bound image
  obtain ⟨d,safe⟩ := Cell.depth (masses μ)
    (show 1 ≤ (2:ℝ)^k+1 from le_add_of_nonneg_left (by positivity))
  apply isotropic_of_constant image
  intro t u v
  have c : Continuous (fderiv ℝ (angles μ 0 K)) :=
    continuous_iff_continuousAt.mpr fun y => (image.analytic y).fderiv.continuousAt
  have p : PeriodOne (angles μ 0 K) := image.period
  refine nr.constant (f := fun y => massForm (masses μ) (fderiv ℝ (angles μ 0 K) y u)
    (fderiv ℝ (angles μ 0 K) y v)) ?_ (fun y j => by simp only [p.deriv y j]) d ?_ t 0
  · exact ((massForm _).continuous.comp (c.clm_apply continuous_const)).clm_apply
      (c.clm_apply continuous_const)
  · intro n hn y
    simpa using turn.pairing image (safe n hn 1 (by simp)) (by positivity) bd y u v

theorem Turns.static (turn : Turns μ K w) (hm : 0 < μ)
    (image : PeriodicImage (angles μ 0 K)) (period : PeriodOne K)
    (nr : Nonresonant w) (spin : 0 < moment (masses μ) (reference μ (K 0)) 2) :
    StaticGeometry μ K := by
  refine RowCriterion.static ?_ period
  refine ⟨axesRead,fun t => ⟨axes (masses μ) (sheet μ K t),?_,
    axes_read _ _ (sheet_regular turn t)⟩⟩
  refine section_of_isotropic (fun i => by fin_cases i <;> simp [masses,hm])
    (sheet_hol image t) (sheet_rank hm image t) (fun _ => rfl) (sheet_ne turn t 0)
    (sheet_iso hm image (turn.isotropic image nr) t) ?_ ?_
  · rw [sheet_moment hm,turn.moment_eq image nr _ 0,angles_zero]; exact spin
  · intro y
    rw [sheet_moment hm,sheet_moment hm]
    exact turn.moment_eq image nr _ _

end ThreeBody.PredictionTarget
