module

public import SpatialKAM.SpatialLimit
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The circular restriction extracts one coefficient of the spatial
quartic. Remove the small fast action from the second divided difference
before passing to the separated-axis limit. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS.Vertical
open KAM.Planetary Real Set
open MeasureTheory (volume)
open scoped Topology

def axis : Phase 3 := (0, ![0,0,1])

theorem rotated_axis (I : Fast) : rotated I axis = axis := by
  have h : Frame.firstTwo ![(0 : ℝ),0,1] = 0 := by funext i; fin_cases i <;> rfl
  simp only [rotated, axis, Frame.rotate, h, show Frame.firstTwo 0 = 0 from rfl,
    Matrix.mulVec_zero]
  ext i <;> fin_cases i <;> rfl

def radius (t : ℝ) (φ : Fast) := SecularForm.sep2 (t^2) 1 (φ 0 - φ 1)
def factor (t s : ℝ) := (1 + t) / 2 - s^2 / 8
def amp (t s : ℝ) (φ : Fast) := factor t s * (cos (φ 0) * cos (φ 1))
def tilted (t s : ℝ) (φ : Fast) := radius t φ + 2 * s^2 * (t * amp t s φ)

def kernel (t s : ℝ) (φ : Fast) :=
  let d := √(radius t φ)
  let D := √(tilted t s φ)
  (-2) * amp t s φ ^ 2 * (D + 2 * d) / (D * d^3 * (D + d)^2)

def mean (t s : ℝ) := SecularForm.avg (kernel t s)

theorem positive {t s : ℝ} (ht : |t| < 1/4) (hs : |s| < 1) (φ : Fast) :
    0 < radius t φ ∧ 0 < tilted t s φ := by
  have ht' := abs_lt.mp ht
  have hs' := abs_lt.mp hs
  have ht2 : t^2 < 1/16 := by nlinarith
  have hs2 : s^2 < 1 := by nlinarith
  have hb : 7/8 < radius t φ := by
    unfold radius SecularForm.sep2
    nlinarith [sq_nonneg (t^2), mul_le_mul_of_nonneg_left
      (cos_le_one (φ 0 - φ 1)) (sq_nonneg t)]
  have ha : |amp t s φ| ≤ 1 := by
    rw [amp, abs_mul, abs_mul]
    have hf : |factor t s| ≤ 1 := by
      unfold factor; rw [abs_le]; constructor <;> nlinarith [sq_nonneg s]
    exact (mul_le_of_le_one_left (by positivity) hf).trans
      ((mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (abs_cos_le_one _))
  have hw : |t * amp t s φ| ≤ 1/4 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg t) ha).trans ht.le
  refine ⟨by linarith, ?_⟩
  unfold tilted
  nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp hw).1 (sq_nonneg s)]

def domain := {x : ℝ × ℝ | |x.1| < 1/4 ∧ |x.2| < 1}

theorem smooth {t s : ℝ} (ht : |t| < 1/4) (hs : |s| < 1) (φ : Fast) :
    ContDiffAt ℝ 2 (fun x : (ℝ × ℝ) × Fast => kernel x.1.1 x.1.2 x.2) ((t,s),φ) := by
  obtain ⟨hb,hd⟩ := positive ht hs φ
  have ha : ContDiffAt ℝ 2 (fun x : (ℝ × ℝ) × Fast => amp x.1.1 x.1.2 x.2) ((t,s),φ) := by
    unfold amp factor; fun_prop
  have hr : ContDiffAt ℝ 2 (fun x : (ℝ × ℝ) × Fast => radius x.1.1 x.2) ((t,s),φ) := by
    unfold radius SecularForm.sep2; fun_prop
  have hD : ContDiffAt ℝ 2 (fun x : (ℝ × ℝ) × Fast => tilted x.1.1 x.1.2 x.2) ((t,s),φ) := by
    unfold tilted; fun_prop
  have h₁ := hr.sqrt hb.ne'
  have h₂ := hD.sqrt hd.ne'
  exact ((contDiffAt_const.mul (ha.pow 2)).mul (h₂.add (contDiffAt_const.mul h₁))).div
    ((h₂.mul (h₁.pow 3)).mul ((h₂.add h₁).pow 2))
    (by have := sqrt_pos.mpr hb; have := sqrt_pos.mpr hd; dsimp; positivity)

theorem smooth_mean {t s : ℝ} (ht : |t| < 1/4) (hs : |s| < 1) :
    ContDiffAt ℝ 2 (Function.uncurry mean) (t,s) := by
  have ho : IsOpen domain :=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  let f := fun x : ℝ × ℝ => kernel x.1 x.2
  have hf : ContDiffOn ℝ 2 (Function.uncurry f) (domain ×ˢ SecularForm.cell 2) :=
    fun x hx => (smooth hx.1.1 hx.1.2 x.2).contDiffWithinAt
  have hi := ContDiffOn.parametric_integral (𝕜 := ℝ) (μ := volume) (f := f)
    (n := 2) ho SecularForm.isCompact_cell (Set.Subset.refl _) hf
    SecularForm.isCompact_cell.measure_lt_top.ne
  exact contDiffAt_const.mul (hi.contDiffAt (ho.mem_nhds ⟨ht,hs⟩))

theorem mean_zero : mean 0 0 = -3/32 := by
  have he : kernel 0 0 = fun φ => (-3/8 : ℝ) * (cos (φ 0)^2 * cos (φ 1)^2) := by
    funext φ
    norm_num [kernel, tilted, radius, SecularForm.sep2, amp, factor]
    ring
  have hi : ∫ s in (0 : ℝ)..2 * π, cos s ^ 2 = π := by
    simp
  rw [mean, he, SecularForm.avg_const_mul, SecularForm.avg, SecularForm.cell,
    p11c_boxIntegral_prod (fun s => cos s ^ 2) (fun s => cos s ^ 2), hi, smul_eq_mul]
  norm_num
  field_simp
  ring

private theorem divide {b B t s u : ℝ} (hb : 0 < b) (hB : 0 < B)
    (he : B = b + 2 * s^2 * (t * u)) :
    2 * (t*u) / (√B * √b * (√B + √b)) = (t*u) / (√b)^3 +
      s^2 * (t^2 * (-2 * u^2 * (√B + 2 * √b) / (√B * (√b)^3 * (√B + √b)^2))) := by
  have h₁ := sqrt_pos.mpr hb
  have h₂ := sqrt_pos.mpr hB
  have h : (√B)^2 = (√b)^2 + 2 * s^2 * (t*u) := by rw [sq_sqrt hB.le, sq_sqrt hb.le, he]
  field_simp
  grind

theorem quotient {t s : ℝ} (ht : 0 < t) (ht' : t < 1/4) (hs : |s| < 1) (φ : Fast) :
    Ray.quotient (Gram.path t) axis s φ =
      (t * factor t s) * circleKernel (t^2) 1 (1,0) (φ 0) (φ 1) + s^2 * (t^2 * kernel t s φ) := by
  have hp (i : Fin 2) : Ray.pos (Gram.path t) axis i s φ =
      (Gram.path t i)^2 • SecularForm.cvec (φ i) := by
    have hi : 0 < Gram.path t i := by fin_cases i <;> simp [Gram.path, ht]
    have hz : (s • axis.2) i.castSucc = 0 := by fin_cases i <;> simp [axis]
    simp only [Ray.pos, ellipse, hz, show s • axis.1 = 0 from smul_zero _, Pi.zero_apply,
      SecularForm.poincare_circle_fst one_pos one_pos hi, one_pow, one_mul, div_one]
    rfl
  have hw : Ray.weight (Gram.path t) axis s φ = t * amp t s φ := by
    rw [Ray.weight, hp, hp]
    simp [axis, Gram.path, Ray.pole, relativeCoeff, orbitalSpin, action, sq, project,
      SecularForm.cvec, amp, factor]
    field_simp
    ring
  have hb : Ray.base (Gram.path t) axis s φ = radius t φ := by
    rw [Ray.base, hp, hp]
    have h := SecularForm.planeLength_circ (t^2) 1 (φ 0) (φ 1)
    rw [show Gram.path t 0 = t from rfl, show Gram.path t 1 = 1 from rfl, one_pow,
      ← KAM.Kepler.planeLength_sq, h, sq_sqrt]
    · rfl
    exact (positive (by rwa [abs_of_pos ht] : |t| < 1/4) hs φ).1.le
  obtain ⟨h₁,h₂⟩ := positive (by rwa [abs_of_pos ht] : |t| < 1/4) hs φ
  have hD : Ray.tilted (Gram.path t) axis s φ = tilted t s φ := by
    rw [Ray.tilted, hw, hb]; rfl
  simp only [Ray.quotient, hD, hw, hb, divide h₁ h₂ (t := t) (s := s) (u := amp t s φ) rfl]
  congr 1
  simp [amp, circleKernel, project, SecularForm.cvec, radius, div_eq_mul_inv, mul_assoc]

end SpatialKAM.RPS.Vertical
