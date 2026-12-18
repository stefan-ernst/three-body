module

public import SpatialKAM.RadialMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Remove the dipole before dividing by the axis ratio. The result is
jointly analytic, including at zero axis ratio. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS.Mixed
open KAM.Planetary KAM.Kepler Real Set Filter
open scoped Topology ContDiff

def sep (t : ℝ) (X Y : Fast) := planeLength (t^2 • X - Y)

def regular (t : ℝ) (X Y : Fast) :=
  let D := sep t X Y
  let d := planeLength Y
  let P := planeDot X Y
  P * (2 * P - t^2 * planeSq X) * (D^2 + D*d + d^2) / ((D+d) * D^3 * d^3)

theorem cancel (t : ℝ) (X Y : Fast) (hD : 0 < sep t X Y) (hd : 0 < planeLength Y) :
    planeDot X Y / sep t X Y ^ 3 =
      planeDot X Y / planeLength Y ^ 3 + t^2 * regular t X Y := by
  have he : planeLength Y ^ 2 - sep t X Y ^ 2 =
      t^2 * (2 * planeDot X Y - t^2 * planeSq X) := by
    simp [sep, planeLength_sq, planeDot_fin2, planeSq_fin2]
    ring
  unfold regular
  field_simp
  grind

theorem sep_zero (X Y : Fast) : sep 0 X Y = planeLength Y := by
  simp [sep, planeLength, planeSq_fin2]

theorem regular_zero (X Y : Fast) (hd : 0 < planeLength Y) :
    regular 0 X Y = 3 * planeDot X Y ^ 2 / planeLength Y ^ 5 := by
  simp only [regular, sep_zero]
  field_simp
  ring

abbrev Param := ℝ × Fast

def kernel (z : Param) (φ : Fast) :=
  regular z.1 (point (z.2 0) (φ 0)) (point (z.2 1) (φ 1))

def B (z : Param) :=
  (1 / K (z.2 0) + z.1 / K (z.2 1)) * SecularForm.avg (kernel z)

theorem analytic_point (u : ℝ) : AnalyticAt ℝ (Function.uncurry point) (0,u) := by
  have hg : ContDiff ℝ ω (fun y : ℝ × ℝ => (![y.2,y.1], (![1,0] : Fast))) :=
    (contDiff_pi.mpr fun i => by fin_cases i <;> simp <;> fun_prop).prodMk contDiff_const
  exact ((analyticOnNhd_poincare (m := 1) (κ := 1) _ (domain (by norm_num : |(0 : ℝ)| < 1) u)
    ).contDiffAt.comp (0,u) hg.contDiffAt).fst.analyticAt

theorem smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : E → ℝ} {X Y : E → Fast} {p : E}
    (ht : ContDiffAt ℝ ω t p) (hx : ContDiffAt ℝ ω X p) (hy : ContDiffAt ℝ ω Y p)
    (hD : 0 < sep (t p) (X p) (Y p)) (hd : 0 < planeLength (Y p)) :
    ContDiffAt ℝ ω (fun z => regular (t z) (X z) (Y z)) p := by
  have sqd {Z : E → Fast} (hz : ContDiffAt ℝ ω Z p) :
      ContDiffAt ℝ ω (fun z => planeSq (Z z)) p := by
    simp only [planeSq_fin2]
    exact ((contDiffAt_pi.mp hz 0).pow 2).add ((contDiffAt_pi.mp hz 1).pow 2)
  have hs := sqd hx
  have hp : ContDiffAt ℝ ω (fun z => planeDot (X z) (Y z)) p := by
    simp only [planeDot_fin2]
    exact ((contDiffAt_pi.mp hx 0).mul (contDiffAt_pi.mp hy 0)).add
      ((contDiffAt_pi.mp hx 1).mul (contDiffAt_pi.mp hy 1))
  have h₁ : ContDiffAt ℝ ω (fun z => sep (t z) (X z) (Y z)) p :=
    (sqd (((ht.pow 2).smul hx).sub hy)).sqrt (sqrt_pos.mp hD).ne'
  have h₂ : ContDiffAt ℝ ω (fun z => planeLength (Y z)) p :=
    (sqd hy).sqrt (sqrt_pos.mp hd).ne'
  unfold regular
  exact ContDiffAt.div (by fun_prop) (by fun_prop) (by dsimp; positivity)

theorem analytic : AnalyticAt ℝ B 0 := by
  have hm : AnalyticAt ℝ (fun z => SecularForm.avg (kernel z)) 0 := by
    apply analytic_mean (f := Function.uncurry kernel)
    intro φ _
    have hp (i : Fin 2) : ContDiffAt ℝ ω
        (fun z : Param × Fast => point (z.1.2 i) (z.2 i)) (0,φ) :=
      (analytic_point (φ i)).contDiffAt.comp (f := fun z : Param × Fast => (z.1.2 i,z.2 i))
        (0,φ) (by fun_prop)
    have hd := point_pos (by norm_num : |(0 : ℝ)| < 1) (φ 1)
    exact (smooth (t := fun z : Param × Fast => z.1.1) (by fun_prop) (hp 0) (hp 1)
      (by simp only [Prod.fst_zero, sep_zero]; exact hd) hd).analyticAt
  have hk (i : Fin 2) : AnalyticAt ℝ (fun z : Param => K (z.2 i)) 0 := by
    exact analyticAt_const.sub ((((analyticAt_pi_iff.mp analyticAt_snd) i).pow 2).div
      analyticAt_const (by norm_num))
  exact ((analyticAt_const.div (hk 0) (by simp [K])).add
    (analyticAt_fst.div (hk 1) (by simp [K]))).mul hm

theorem add {f g : Fast → ℝ} (hf : Continuous f) (hg : Continuous g) :
    SecularForm.avg (fun φ => f φ + g φ) = SecularForm.avg f + SecularForm.avg g :=
  SecularForm.avg_add (hf.continuousOn.integrableOn_compact SecularForm.isCompact_cell) hg

theorem dipole {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    let f := fun φ : Fast => planeDot (point x (φ 0)) (point y (φ 1)) /
      planeLength (point y (φ 1)) ^ 3
    Continuous f ∧ SecularForm.avg f = 0 := by
  intro f
  let P := fun i u => point x u i
  let Q := fun i u => point y u i / planeLength (point y u)^3
  let g := fun i (φ : Fast) => P i (φ 0) * Q i (φ 1)
  have he : f = fun φ => g 0 φ + g 1 φ := by
    funext φ
    simp only [f, g, P, Q, planeDot_fin2, add_div, mul_div_assoc]
  have hc (i : Fin 2) : Continuous (g i) := by
    have hp := continuous_pi_iff.mp (continuous_point hx) i
    have hq := continuous_pi_iff.mp (continuous_point hy)
    have hd : Continuous (fun u => planeLength (point y u)) := by
      simp only [planeLength, planeSq_fin2]
      exact ((hq 0 |>.pow 2).add ((hq 1).pow 2)).sqrt
    exact (hp.comp (continuous_apply 0)).mul
      (((hq i).div (hd.pow 3) fun u => pow_ne_zero _ (point_pos hy u).ne').comp
        (continuous_apply 1))
  have hz (i : Fin 2) : SecularForm.avg (g i) = 0 := by
    unfold g
    rw [SecularForm.avg_two (by decide : (0 : Fin 2) ≠ 1) (P i) (Q i)]
    change avg (P i) * avg (Q i) = 0
    rw [show avg (Q i) = 0 from acceleration hy i, mul_zero]
  rw [he, add (hc 0) (hc 1), hz, hz, zero_add]
  exact ⟨(hc 0).add (hc 1),rfl⟩

end SpatialKAM.RPS.Mixed
