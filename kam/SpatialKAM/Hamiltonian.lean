module

public import SpatialKAM.Domain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Fixed splitting of the scaled Newtonian Hamiltonian. The two self
kinetic terms stay in the perturbation, so the map does not depend on μ. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS
open ThreeBody KAM.Planetary
open scoped ContDiff

def interaction (z : Canonical) : ℝ :=
  dot (z 1 0 + z 1 1) (z 1 0 + z 1 1) / 2 - 1 / length3 (z 0 1 - z 0 0)

def newton (μ : ℝ) (z : Canonical) : ℝ :=
  (∑ i, (dot (z 1 i) (z 1 i) / 2 - 1 / length3 (z 0 i))) + μ * interaction z

def perturbation (z : Active) := interaction (raw (z, 0))

def reduced := degenerateHamiltonian (a := 2) (b := 3)
  (PlanarAssembly.keplerH 1 (fun _ => 1)) (fun _ => perturbation)

private theorem turn_sub (w : Node) (c s : ℝ) (x y : V3) :
    turn w c s (x - y) = turn w c s x - turn w c s y := by
  rw [eq_sub_iff_add_eq, ← turn_add, sub_add_cancel]

private theorem common_zero (g : ℝ) (x : V3) : common g 0 1 x = x := by
  funext i
  fin_cases i <;> simp [common, turn, sq]

theorem regular.independent {x : Flat} (h : regular x) :
    interaction (mount x) = interaction (mount (x.1, x.2.1, 0)) := by
  unfold regular at h
  simp only [interaction, mount, pairUp, pack, Matrix.cons_val_zero, Matrix.cons_val_one,
    Function.comp_apply, common_zero]
  simp only [common, one_mul, ← turn_add, ← turn_sub, h.passive.length, h.passive.inner]

theorem admissible.pullback {x : Input} (h : admissible x) (μ : ℝ) :
    newton μ (raw x) = reduced μ x.1 := by
  have hi : interaction (raw x) = perturbation x.1 := regular.independent h.2.2
  obtain ⟨hr, hs, hp, hq⟩ := regular.metrics h.2.2
  have hE {w : Phase 2} (hw : w ∈ poincareDom) :
      planeSq (poincare 1 1 w).2 / 2 - 1 / planeLength (poincare 1 1 w).1 =
        -1 / (2 * w.2 0 ^ 2) := by
    simpa only [KAM.Kepler.energyMK, one_pow, mul_one] using (poincare_elements one_pos one_pos hw).2.1
  unfold newton reduced degenerateHamiltonian
  rw [hi, Fin.sum_univ_two]
  congr 1
  simp only [raw, Function.comp_apply, hr, hs, hp, hq]
  simp only [planes, hE h.1, hE h.2.1, PlanarAssembly.keplerH, hProd, assemble,
    fast, Fin.append_left, Fin.sum_univ_two, one_pow, mul_one]
  change -1 / (2 * x.1.2 0 ^ 2) + -1 / (2 * x.1.2 1 ^ 2) =
    -(1 / (2 * x.1.2 0 ^ 2) + 1 / (2 * x.1.2 1 ^ 2))
  ring

theorem Apart.analytic {z : Canonical} (h : Apart z) : AnalyticAt ℝ interaction z := by
  have hp : 0 < length3 (z 0 1 - z 0 0) := by
    rw [edge_length]; exact h 1 2 (by decide)
  have hd : ContDiffAt ℝ ω (fun y : Canonical => length3 (y 0 1 - y 0 0)) z := by
    unfold length3
    refine ContDiffAt.sqrt ?_ (Real.sqrt_pos.mp hp).ne'
    simp only [dot, Fin.sum_univ_three]
    fun_prop
  apply ContDiffAt.analyticAt
  refine ContDiffAt.sub ?_ (contDiffAt_const.div hd hp.ne')
  simp only [dot, Fin.sum_univ_three]
  fun_prop

namespace Window
variable {l u : Fast} {R : ℝ} (h : Window l u R)
include h

theorem analytic : AnalyticOnNhd ℝ perturbation (closure (tube (box l u) R)) := by
  intro z hz
  obtain ⟨ha, hb⟩ := h.safe hz (v := 0) (by simpa [sq] using sq_nonneg R)
  exact hb.analytic.comp (f := fun t => raw (t, 0)) (ha.chart.1.comp₂ analyticAt_id analyticAt_const)

theorem periodic {z : Active} (hz : z ∈ tube (box l u) R) (k : Fin 2 → ℤ) :
    perturbation (z + shift k) = perturbation z := by
  have ha := (h.safe (subset_closure hz) (v := 0) (by simpa [sq] using sq_nonneg R)).1
  exact congrArg interaction (ha.periodic k)

end Window
end SpatialKAM.RPS
