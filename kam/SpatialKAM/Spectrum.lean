module

public import SpatialKAM.Longitude
public import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.Birkhoff.Jets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The candidate spatial spectrum, in oscillator-action units. CP (7.17)
only divides by zero-sum indices. In dimension three a uniform estimate
through degree four follows from the two horizontal eigenvalue signs
and their strict ordering. Identifying the vertical coefficient with
the actual inclination Hessian is a separate step. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS
open KAM.Planetary Set

def unitPlanets : PlanarData := ⟨1, 1, fun _ => 1⟩

theorem unit_valid : unitPlanets.Valid := ⟨one_pos, one_pos, fun _ => one_pos⟩

def frequencies (I : Fast) : Slow :=
  let h := p11cBFreq unitPlanets I
  ![h 0, h 1, -h 0 - h 1]

theorem herman (I : Fast) : ∑ j, frequencies I j = 0 := by
  simp [frequencies, Fin.sum_univ_three]

def divisorGap (I : Fast) :=
  min (frequencies I 1 - frequencies I 0) (-3 * frequencies I 1)

private theorem oriented_bound {x y : ℝ} (hxy : x < y) (hy : y < 0)
    (a c : ℤ) (hc : 1 ≤ c) (ha : a ≤ c) :
    -3 * y ≤ a * x + ((-a - c : ℤ) : ℝ) * y + c * (-x - y) := by
  have h₁ : (0 : ℝ) ≤ c - (a : ℝ) := sub_nonneg.mpr (by exact_mod_cast ha)
  have h₂ : (0 : ℝ) ≤ (c : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hc)
  push_cast
  nlinarith [mul_nonneg h₁ (sub_nonneg.mpr hxy.le), mul_nonpos_of_nonneg_of_nonpos h₂ hy.le]

private theorem divisor_bound {x y : ℝ} (hxy : x < y) (hy : y < 0)
    {a b c : ℤ} (hs : a + b + c = 0) (hl : |a| + |b| + |c| ≤ 4)
    (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    min (y - x) (-3 * y) ≤ |a * x + b * y + c * (-x - y)| := by
  have hb : b = -a - c := by omega
  subst b
  have hab := le_abs_self a
  have han := neg_le_abs a
  have hbb := le_abs_self (-a - c)
  have hbn := neg_le_abs (-a - c)
  have hcb := le_abs_self c
  have hcn := neg_le_abs c
  rcases lt_trichotomy c 0 with h | rfl | h
  · refine (min_le_right _ _).trans (le_trans ?_ (neg_le_abs _))
    have H := oriented_bound hxy hy (-a) (-c) (by omega) (by omega)
    push_cast at H ⊢
    linarith
  · have ha : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast (show 1 ≤ |a| by omega)
    refine (min_le_left _ _).trans ?_
    rw [show (a : ℝ) * x + ((-a - 0 : ℤ) : ℝ) * y + ((0 : ℤ) : ℝ) * (-x - y) =
      (a : ℝ) * (x - y) by push_cast; ring, abs_mul, abs_sub_comm, abs_of_pos (sub_pos.mpr hxy)]
    exact le_mul_of_one_le_left (sub_nonneg.mpr hxy.le) ha
  · exact (min_le_right _ _).trans
      ((oriented_bound hxy hy a c (by omega) (by omega)).trans (le_abs_self _))

namespace Window
variable {l u : Fast} {R : ℝ} (W : Window l u R)
include W

theorem frame_domain {I : Fast} (hI : I ∈ Icc l u) :
    I ∈ p11cFrameActionDomain unitPlanets := by
  have h0 := (W.positive 0).trans_le (hI.1 0)
  have h1 : I 0 < I 1 := by linarith [hI.2 0, hI.1 1, W.gap]
  simp only [p11cFrameActionDomain, p11cAxes, mem_ofPred_eq, PlanarData.axes, unitPlanets,
    PlanarData.kappa, one_pow, one_mul, div_one]
  exact ⟨pow_pos h0 _, pow_lt_pow_left₀ h1 h0.le (by decide)⟩

theorem ordered {I : Fast} (hI : I ∈ Icc l u) :
    frequencies I 0 < frequencies I 1 ∧ frequencies I 1 < 0 := by
  have ha : unitPlanets.axes I ∈ p11cAxes := W.frame_domain hI
  simp only [frequencies, p11cBFreq, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> linarith [p11c_sigma_lt _ unit_valid ha, p11c_sigma_neg _ unit_valid ha 1]

theorem horizontal_analytic {I : Fast} (hI : I ∈ Icc l u) (j : Fin 2) :
    AnalyticAt ℝ (fun J => p11cBFreq unitPlanets J j) I :=
  analyticAt_const.mul ((p11cB_sigma_analyticAt _ unit_valid (a := unitPlanets.axes I)
    (W.frame_domain hI) j).comp (p11c_axes_map_analyticAt _ unit_valid I))

theorem divisors :
    ∃ δ : ℝ, 0 < δ ∧ ∀ I ∈ Icc l u, ∀ k : Fin 3 → ℤ, k ≠ 0 →
      ∑ j, k j = 0 → ∑ j, |k j| ≤ 4 → δ ≤ |∑ j, (k j : ℝ) * frequencies I j| := by
  have hc : ContinuousOn divisorGap (Icc l u) := by
    have he (j : Fin 2) : ContinuousOn (fun I => p11cBFreq unitPlanets I j) (Icc l u) :=
      fun _ hI => (W.horizontal_analytic hI j).continuousAt.continuousWithinAt
    exact ((he 1).sub (he 0)).inf (continuousOn_const.mul (he 1))
  have hp : ∀ I ∈ Icc l u, 0 < divisorGap I := by
    intro I hI
    obtain ⟨h, h'⟩ := W.ordered hI
    exact lt_min (sub_pos.mpr h) (by linarith)
  obtain ⟨δ, hδ, hgap⟩ := isCompact_Icc.exists_forall_le' hc hp
  refine ⟨δ, hδ, fun I hI k hk hs hl => ?_⟩
  have hn : k 0 ≠ 0 ∨ k 1 ≠ 0 ∨ k 2 ≠ 0 := by
    by_contra! h
    exact hk (funext fun i => by fin_cases i <;> simp [h.1, h.2.1, h.2.2])
  rw [Fin.sum_univ_three] at hs hl ⊢
  exact (hgap I hI).trans (divisor_bound (W.ordered hI).1 (W.ordered hI).2 hs hl hn)

end Window
end SpatialKAM.RPS
