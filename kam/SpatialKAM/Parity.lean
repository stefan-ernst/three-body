module

public import SpatialKAM.Longitude
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-! The preserved deficit generates a simultaneous rotation of the three
slow pairs. Its half-turn forces parity even after normalization. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS
open KAM.Planetary Real
open scoped Topology

private def osc (z : Active) := deficit z 0

private def J (z : Active) : Active :=
  assemble (0 : Fast) (0 : Fast) (-slow (a := 2) z.1) (slow (a := 2) z.2)

private theorem osc_diff (z : Active) : DifferentiableAt ℝ osc z := by
  unfold osc deficit oscillatorAction slow
  fun_prop

private theorem osc_field (z : Active) : J z = linearField (fderiv ℝ osc z) := by
  refine (eq_linearField_iff _ _).mp fun v => ?_
  have hl : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
  have hd' : HasDerivAt (fun t : ℝ => osc (z + t • v)) (fderiv ℝ osc z v) 0 := by
    have he := (osc_diff (z + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hl
    simpa [Function.comp_def] using he
  refine HasDerivAt.unique ?_ hd'
  have hc (j : Fin 3) : HasDerivAt (fun t : ℝ =>
      oscillatorAction (slow (a := 2) (z + t • v).2) (slow (a := 2) (z + t • v).1) j)
      (slow (a := 2) v.2 j * slow (a := 2) z.2 j + slow (a := 2) v.1 j * slow (a := 2) z.1 j) 0 := by
    have line (a b : ℝ) : HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a
    let i := Fin.natAdd 2 j
    refine ((((line (z.2 i) (v.2 i)).fun_pow 2).add
      ((line (z.1 i) (v.1 i)).fun_pow 2)).div_const 2).congr_deriv ?_
    simp [slow, i]
    ring
  unfold osc deficit
  refine ((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hc j)).add_const _).congr_deriv ?_
  unfold KAM.symplecticForm
  rw [Fin.sum_univ_add]
  simp [J, assemble, slow, Fin.append_left, Fin.append_right]

private def orbit (I : Fast) (p q : Slow) (s : ℝ) :=
  assemble I (0 : Fast)
    (fun j => cos s * p j - sin s * q j) (fun j => sin s * p j + cos s * q j)

private theorem orbit_deriv (I : Fast) (p q : Slow) (s : ℝ) :
    HasDerivAt (orbit I p q) (J (orbit I p q s)) s := by
  unfold orbit J assemble
  refine HasDerivAt.prodMk (hasDerivAt_pi.mpr fun j => ?_) (hasDerivAt_pi.mpr fun j => ?_)
  · induction j using Fin.addCases with
    | left i => simp [hasDerivAt_const]
    | right i =>
      simp only [slow, Fin.append_right]
      exact (((hasDerivAt_sin s).mul_const (p i)).add
        ((hasDerivAt_cos s).mul_const (q i))).congr_deriv (by ring)
  · induction j using Fin.addCases with
    | left i => simp [hasDerivAt_const]
    | right i =>
      simp only [slow, Fin.append_right, Pi.neg_apply]
      exact (((hasDerivAt_cos s).mul_const (p i)).sub
        ((hasDerivAt_sin s).mul_const (q i))).congr_deriv (by ring)

private theorem half_turn {p q : ℝ → ℝ}
    (hp : ∀ s, HasDerivAt p (-q s) s) (hq : ∀ s, HasDerivAt q (p s) s) :
    p π = -p 0 ∧ q π = -q 0 := by
  have const {f : ℝ → ℝ} (hd : ∀ s, HasDerivAt f 0 s) : f π = f 0 :=
    is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) π 0
  have h1 : cos π * p π + sin π * q π = cos 0 * p 0 + sin 0 * q 0 :=
    const (f := fun s => cos s * p s + sin s * q s) fun s =>
      (((hasDerivAt_cos s).mul (hp s)).add ((hasDerivAt_sin s).mul (hq s))).congr_deriv (by ring)
  have h2 : cos π * q π - sin π * p π = cos 0 * q 0 - sin 0 * p 0 :=
    const (f := fun s => cos s * q s - sin s * p s) fun s =>
      (((hasDerivAt_cos s).mul (hq s)).sub ((hasDerivAt_sin s).mul (hp s))).congr_deriv (by ring)
  simp at h1 h2
  exact ⟨by linarith, by linarith⟩

namespace Change
variable (N : Change)

private theorem transport {z : Active} (hz : z ∈ tube (box N.l N.u) N.r) :
    fderiv ℝ N.ψ z (J z) = J (N.ψ z) := by
  have he : osc ∘ N.ψ =ᶠ[𝓝 z] osc := (N.opened.eventually_mem hz).mono fun y hy => N.moment y hy
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z (osc_diff _) (N.analytic z (subset_closure hz)).differentiableAt] at hd
  rw [osc_field, osc_field, ← hd,
    apply_linearField_comp_of_symplectic one_ne_zero (N.canonical z hz), one_smul]

theorem antipode {I : Fast} {p q : Slow} (hI : I ∈ box N.l N.u)
    (hpq : ∀ j, p j ^ 2 + q j ^ 2 < N.r ^ 2) :
    N.slowImage I (-p) (-q) = -N.slowImage I p q := by
  let f := N.ψ ∘ orbit I p q
  have hd (s : ℝ) : HasDerivAt f (J (f s)) s := by
    have hm : orbit I p q s ∈ tube (box N.l N.u) N.r := by
      refine assemble_mem_tube hI (fun j => ?_) _
      apply lt_of_eq_of_lt _ (hpq j)
      linear_combination (p j ^ 2 + q j ^ 2) * Real.sin_sq_add_cos_sq s
    rw [show f s = N.ψ (orbit I p q s) from rfl, ← N.transport hm]
    exact (N.analytic _ (subset_closure hm)).differentiableAt.hasFDerivAt.comp_hasDerivAt s
      (orbit_deriv I p q s)
  have he (j : Fin 3) : slow (a := 2) (f π).2 j = -slow (a := 2) (f 0).2 j ∧
      slow (a := 2) (f π).1 j = -slow (a := 2) (f 0).1 j := by
    apply half_turn (p := fun s => slow (a := 2) (f s).2 j)
      (q := fun s => slow (a := 2) (f s).1 j)
    · intro s
      have hs := (ContinuousLinearMap.snd ℝ Angle Angle).hasFDerivAt.comp_hasDerivAt s (hd s)
      simpa [slow, J, assemble, Function.comp_def] using hasDerivAt_pi.mp hs (Fin.natAdd 2 j)
    · intro s
      have hs := (ContinuousLinearMap.fst ℝ Angle Angle).hasFDerivAt.comp_hasDerivAt s (hd s)
      simpa [slow, J, assemble, Function.comp_def] using hasDerivAt_pi.mp hs (Fin.natAdd 2 j)
  have e0 : f 0 = N.ψ (assemble I 0 p q) := by simp [f, orbit]
  have eπ : f π = N.ψ (assemble I 0 (-p) (-q)) := by simp [f, orbit]; rfl
  simp only [e0, eπ] at he
  exact Prod.ext (funext fun j => (he j).1) (funext fun j => (he j).2)

end Change

private theorem antipodal_distance {I t : Fast} {p q : Slow}
    (h : admissible (assemble I t p q, 0)) :
    potential I (-p) (-q) (t + fun _ => π) = potential I p q t := by
  have h₀ : ((ellipse I (-p) (-q) 0 (t 0 + π)).1) = -(ellipse I p q 0 (t 0)).1 :=
    congrArg Prod.fst (poincare_antipode (m := 1) (κ := 1) h.1)
  have h₁ : ((ellipse I (-p) (-q) 1 (t 1 + π)).1) = -(ellipse I p q 1 (t 1)).1 :=
    congrArg Prod.fst (poincare_antipode (m := 1) (κ := 1) h.2.1)
  simp only [potential, radicand, Pi.add_apply, h₀, h₁]
  simp [orbitalSpin, distanceSq, KAM.Kepler.planeSq_fin2, action, sq, correction,
    relativeCoeff, project, show ∀ a b : ℝ, (-a + b)^2 = (a - b)^2 by intros; ring]

theorem Change.even {I : Fast} {p q : Slow} (N : Change) (hI : I ∈ box N.l N.u)
    (hpq : ∀ j, p j ^ 2 + q j ^ 2 < N.r ^ 2) :
    N.normalizedPotential I (-p) (-q) = N.normalizedPotential I p q := by
  let y := N.slowImage I p q
  have ha (t : Fast) := (N.window.safe (N.image_mem hI hpq t) (v := 0)
    (by simpa [sq] using sq_nonneg N.R)).1
  have hper (k : Fin 2 → ℤ) (t : Fast) :
      potential I y.1 y.2 (t + fun i => 2 * π * k i) = potential I y.1 y.2 t := by
    have hd (s : Fast) : radicand I y.1 y.2 s =
        let z := raw (assemble I s y.1 y.2, 0)
        ThreeBody.dot (z 0 1 - z 0 0) (z 0 1 - z 0 0) := (ha s).distance.symm
    have he : raw (assemble I t y.1 y.2 + shift k, 0) = raw (assemble I t y.1 y.2, 0) :=
      (ha t).periodic k
    unfold potential
    rw [hd, hd, ← longitude_add]
    change raw (assemble I t y.1 y.2 + longitude (fun i => 2 * π * k i), 0) = _ at he
    rw [he]
  have he : potential I (-y.1) (-y.2) = fun t => potential I y.1 y.2 (t + fun _ => -π) := by
    funext t
    have ht := antipodal_distance (ha (t + fun _ => -π))
    rw [add_assoc, show (fun _ : Fin 2 => -π) + (fun _ => π) = (0 : Fast) by
      funext i; simp, add_zero] at ht
    exact ht
  unfold normalizedPotential
  rw [N.antipode hI hpq]
  change SecularForm.avg (potential I (-y.1) (-y.2)) = SecularForm.avg (potential I y.1 y.2)
  rw [he]
  exact congrArg (_ • ·) (cell_integral_add hper (fun _ => -π))

end SpatialKAM.RPS
