module

public import SpatialKAM
public import SpatialKAM.Push
import LeanPool.FixedSunPlanetaryKAM.Planetary.PGAssembly.ExtensionTube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The remaining pre-KAM problem in ten variables. Only a canonical
normalization of the *specified* Newtonian perturbation and its averaged
jet are inputs. No physical chart or vector-field hypothesis is needed. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS
open KAM.Planetary Set MeasureTheory
open scoped Topology

structure Normalization where
  l : Fast
  u : Fast
  R : ℝ
  window : Window l u R
  r : ℝ
  pos : 0 < r
  le : r ≤ R
  ψ : Active → Active
  analytic : AnalyticOnNhd ℝ ψ (closure (tube (box l u) r))
  into : MapsTo ψ (closure (tube (box l u) r)) (closure (tube (box l u) R))
  injective : InjOn ψ (tube (box l u) r)
  equivariant : ∀ z ∈ tube (box l u) r, ∀ k, ψ (z + shift k) = ψ z + shift k
  canonical : KAM.Kepler.IsSymplecticOn 1 ψ (tube (box l u) r)
  actions : ∀ z ∈ tube (box l u) r, fast (b := 3) (ψ z).2 = fast (b := 3) z.2
  moment : ∀ z ∈ tube (box l u) r, deficit (ψ z) 0 = deficit z 0
  c : Fast → ℝ
  ω : Fast → Slow
  β : Fast → Matrix (Fin 3) (Fin 3) ℝ
  symm : ∀ I ∈ box l u, (β I).IsSymm
  regular : ContinuousOn (fun I => (β I).det) (Icc l u)
  torsion : ∀ I ∈ Icc l u, (β I).det ≠ 0
  sixth : ∀ I ∈ box l u, ∃ C : ℝ, 0 < C ∧ ∀ p q : Slow,
    (∀ j, p j ^ 2 + q j ^ 2 < r ^ 2) →
    |secularAverage (fun _ => perturbation ∘ ψ) 0 I p q - jet (c I) (ω I) (β I) p q| ≤
      C * ‖(p, q)‖ ^ 6

theorem admissible.spin {x : Input} (h : admissible x) :
    scaledAxial (raw x) = fast (b := 3) x.1.2 0 + fast (b := 3) x.1.2 1 - deficit x.1 x.2 := by
  rw [h.axial]
  simp only [deficit, Fin.sum_univ_three, oscillatorAction]
  change _ = x.1.2 0 + x.1.2 1 - (action (x.1.2 2, x.1.1 2) + action (x.1.2 3, x.1.1 3) +
    action (x.1.2 4, x.1.1 4) + action x.2)
  simp only [action, sq]
  ring

namespace Normalization
variable (N : Normalization)

def secular : Secular where
  l := N.l
  u := N.u
  R := N.r
  hl := N.window.positive
  hlu := N.window.width
  hR := N.pos
  P := perturbation ∘ N.ψ
  c := N.c
  ω := N.ω
  β := N.β
  analytic := fun z hz => (N.window.analytic _ (N.into hz)).comp (N.analytic z hz)
  periodic := by
    intro z hz k
    have ha := (N.window.safe (N.into (subset_closure hz)) (v := 0)
      (by simpa [sq] using sq_nonneg N.R)).1
    simp only [Function.comp_apply, N.equivariant z hz k, perturbation, ha.periodic k]
  symm := N.symm
  regular := N.regular
  torsion := N.torsion
  sixth := N.sixth

def lift (x : Full) : Input := (N.ψ x.1, x.2)

theorem lift_diff {x : Full} (hz : x.1 ∈ tube (box N.l N.u) N.r) :
    HasFDerivAt N.lift (((fderiv ℝ N.ψ x.1).comp (ContinuousLinearMap.fst ℝ Active Passive)).prod
      (ContinuousLinearMap.snd ℝ Active Passive)) x :=
  (((N.analytic _ (subset_closure hz)).differentiableAt.hasFDerivAt.comp x
    hasFDerivAt_fst).prodMk hasFDerivAt_snd)

theorem lift_safe {x : Full} (hz : x.1 ∈ tube (box N.l N.u) N.r)
    (hv : sq x.2 < N.R ^ 2) : admissible (N.lift x) ∧ Apart (raw (N.lift x)) :=
  N.window.safe (N.into (subset_closure hz)) hv.le

theorem conjugate {z : Active} (hz : z ∈ tube (box N.l N.u) N.r) (μ : ℝ) :
    fderiv ℝ N.ψ z (KAM.hamiltonianVectorField (N.secular.H μ) z) =
      KAM.hamiltonianVectorField (reduced μ) (N.ψ z) := by
  obtain ⟨ha, hp⟩ := N.window.safe (N.into (subset_closure hz)) (v := 0)
    (by simpa [sq] using sq_nonneg N.R)
  have ho : IsOpen (tube (box N.l N.u) N.r) :=
    isOpen_cylinder _ (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo) _
  have he : N.secular.H μ =ᶠ[𝓝 z] reduced μ ∘ N.ψ := by
    refine (ho.eventually_mem hz).mono fun y hy => ?_
    simp only [Secular.H, secular, reduced, degenerateHamiltonian, Function.comp_apply,
      N.actions y hy]
  have hd : DifferentiableAt ℝ (reduced μ) (N.ψ z) := ha.differentiable hp μ
  rw [hamiltonianVectorField_eq_linearField, he.fderiv_eq,
    fderiv_comp z hd (N.analytic z (subset_closure hz)).differentiableAt,
    apply_linearField_comp_of_symplectic one_ne_zero (N.canonical z hz), one_smul]
  rfl

theorem shift_mem {z : Active} (hz : z ∈ tube (box N.l N.u) N.r) (k : Fin 2 → ℤ) :
    z + shift k ∈ tube (box N.l N.u) N.r := by
  have hs : slow (a := 2) (z + shift k).1 = slow (a := 2) z.1 := by
    funext i; simp [shift, fastShift, slow]
  simp only [tube, cylinder, mem_ofPred_eq, hs, Prod.snd_add,
    show (shift k).2 = 0 from rfl, add_zero]
  exact hz

def chart : Chart N.secular where
  U := {v | sq v < N.R ^ 2}
  opened := isOpen_lt (by unfold sq; fun_prop) continuous_const
  inhabited := ⟨0, by simpa [sq] using pow_pos N.window.radius 2⟩
  small := by
    intro v hv
    change v.1 ^ 2 + v.2 ^ 2 < N.R ^ 2 at hv
    change (3 * N.r ^ 2 + v.1 ^ 2 + v.2 ^ 2) / 2 < N.l 0 + N.l 1
    linarith [N.window.small, N.window.width 0, N.window.gap, N.window.positive 0,
      pow_le_pow_left₀ N.pos.le N.le 2]
  φ := raw ∘ N.lift
  analytic := by
    intro x hx
    have ha := (N.lift_safe (x := x) hx.1 hx.2).1
    exact ha.chart.1.comp (((N.analytic _ (subset_closure hx.1)).comp
      (analyticAt_fst (𝕜 := ℝ) (p := x))).prod analyticAt_snd)
  rank := by
    intro x hx
    have ha := (N.lift_safe (x := x) hx.1 hx.2).1
    rw [fderiv_comp x ha.chart.1.differentiableAt (N.lift_diff hx.1).differentiableAt,
      (N.lift_diff hx.1).fderiv]
    refine ha.chart.2.comp fun u v he => ?_
    have hi := (bijective_of_symplectic one_ne_zero (N.canonical x.1 hx.1)).1
    have he' := congrArg Prod.snd he
    exact Prod.ext (hi (congrArg Prod.fst he)) he'
  period := by
    intro z hz v hv k
    have ha := (N.lift_safe (x := (z, v)) hz hv).1
    simp only [Function.comp_apply, lift, N.equivariant _ hz]
    exact ha.periodic k
  fibers := by
    intro x hx y hy he
    have ha := (N.lift_safe (x := x) hx.1 hx.2).1
    have hb := (N.lift_safe (x := y) hy.1 hy.2).1
    obtain ⟨hv, k, hk⟩ := ha.fibers hb he
    exact ⟨hv, k, N.injective hy.1 (N.shift_mem hx.1 k) (hk.trans (N.equivariant _ hx.1 k).symm)⟩
  apart := fun x hx => (N.lift_safe (x := x) hx.1 hx.2).2
  spin := by
    intro x hx
    have ha := (N.lift_safe (x := x) hx.1 hx.2).1
    rw [Function.comp_apply, ha.spin]
    have hm := N.moment x.1 hx.1
    simp only [deficit, Prod.fst_zero, Prod.snd_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, zero_div] at hm
    simp only [lift, N.actions _ hx.1, deficit, hm]
  push := by
    intro μ _ x hx
    obtain ⟨ha, hp⟩ := N.lift_safe (x := x) hx.1 hx.2
    rw [fderiv_comp x ha.chart.1.differentiableAt (N.lift_diff hx.1).differentiableAt,
      (N.lift_diff hx.1).fderiv]
    change fderiv ℝ raw (N.lift x)
      (fderiv ℝ N.ψ x.1 (KAM.hamiltonianVectorField (N.secular.H μ) x.1), 0) = _
    rw [N.conjugate hx.1]
    exact ha.push hp μ

include N in
theorem five_tori {cap : ℝ} (hc : 0 < cap) :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) < cap ∧ ∃ S : Set Relative, MeasurableSet S ∧
      0 < volume S ∧ ∀ x ∈ S, ∃ w K, Physical q w K ∧ x ∈ range K ∧ range K ⊆ S :=
  spatial_five_tori N.secular N.chart hc

end Normalization
end SpatialKAM.RPS
