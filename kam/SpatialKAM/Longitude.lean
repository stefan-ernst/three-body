module

public import SpatialKAM
public import SpatialKAM.Average
public import LeanPool.FixedSunPlanetaryKAM.Planetary.Hamiltonian.Algebra
import LeanPool.FixedSunPlanetaryKAM.Planetary.PGAssembly.ExtensionTube
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-! A symplectic change preserving the fast actions commutes with all
longitude translations. Consequently its slow part at longitude zero
suffices to compute the average; the longitude correction drops out. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS
open KAM.Planetary Set
open scoped Topology

def longitude (t : Fast) : Active := (Fin.append t (0 : Slow), 0)

theorem longitude_add (I t s : Fast) (p q : Slow) :
    assemble I t p q + longitude s = assemble I (t + s) p q := by
  refine Prod.ext (funext fun j => ?_) (by simp [longitude, assemble])
  induction j using Fin.addCases <;> simp [assemble, longitude]

theorem longitude_mem {l u : Fast} {r : ℝ} {z : Active} (hz : z ∈ tube (box l u) r)
    (t : Fast) : z + longitude t ∈ tube (box l u) r := by
  have hs : slow (a := 2) (z + longitude t).1 = slow (a := 2) z.1 := by
    funext i; simp [longitude, slow]
  simp only [tube, cylinder, mem_ofPred_eq, hs, Prod.snd_add,
    show (longitude t).2 = 0 from rfl, add_zero]
  exact hz

theorem assemble_mem_tube {l u I : Fast} {r : ℝ} {p q : Slow} (hI : I ∈ box l u)
    (hpq : ∀ j, p j ^ 2 + q j ^ 2 < r ^ 2) (t : Fast) :
    assemble I t p q ∈ tube (box l u) r := by
  have he : fast (b := 3) (Fin.append I p) = I := funext (Fin.append_left I p)
  simp [tube, cylinder, assemble, slow, he, Fin.append_right, hpq, hI]

/-- The scalar action whose Hamiltonian field is `longitude t`. -/
private def generator (t : Fast) : Active →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := fun z => ∑ i, fast (b := 3) z.2 i * t i
      map_add' := by intros; simp [fast, add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [fast, mul_add, mul_assoc] }

private theorem generator_field (t : Fast) : longitude t = linearField (generator t) := by
  refine (eq_linearField_iff _ _).mp fun w => ?_
  change KAM.symplecticForm w (longitude t) = ∑ i, fast (b := 3) w.2 i * t i
  unfold KAM.symplecticForm
  rw [Fin.sum_univ_add]
  simp [longitude, fast]

structure Change where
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
  canonical : KAM.Kepler.IsSymplecticOn 1 ψ (tube (box l u) r)
  actions : ∀ z ∈ tube (box l u) r, fast (b := 3) (ψ z).2 = fast (b := 3) z.2
  moment : ∀ z ∈ tube (box l u) r, deficit (ψ z) 0 = deficit z 0

namespace Change
variable (N : Change)

theorem opened : IsOpen (tube (box N.l N.u) N.r) :=
  isOpen_cylinder _ (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo) _

theorem fixes_direction {z : Active} (hz : z ∈ tube (box N.l N.u) N.r) (t : Fast) :
    fderiv ℝ N.ψ z (longitude t) = longitude t := by
  have he : (generator t) ∘ N.ψ =ᶠ[𝓝 z] generator t := by
    refine (N.opened.eventually_mem hz).mono fun y hy => ?_
    change (∑ i, fast (b := 3) (N.ψ y).2 i * t i) = ∑ i, fast (b := 3) y.2 i * t i
    rw [N.actions y hy]
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z (generator t).differentiableAt
    (N.analytic _ (subset_closure hz)).differentiableAt,
    (generator t).hasFDerivAt.fderiv, (generator t).hasFDerivAt.fderiv] at hd
  have h := apply_linearField_comp_of_symplectic one_ne_zero (N.canonical z hz) (generator t)
  rwa [hd, one_smul, ← generator_field] at h

theorem translate {z : Active} (hz : z ∈ tube (box N.l N.u) N.r) (t : Fast) :
    N.ψ (z + longitude t) = N.ψ z + longitude t := by
  let f := fun s : ℝ => N.ψ (z + s • longitude t) - s • longitude t
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    have he : s • longitude t = longitude (s • t) := by
      refine Prod.ext (funext fun j => ?_) (by simp [longitude])
      induction j using Fin.addCases <;> simp [longitude]
    have hm : z + s • longitude t ∈ tube (box N.l N.u) N.r := he.symm ▸ longitude_mem hz _
    have ht : HasDerivAt (fun r : ℝ => r • longitude t) (longitude t) s := by
      simpa using (hasDerivAt_id' s).smul_const (longitude t)
    have hc := (N.analytic _ (subset_closure hm)).differentiableAt.hasFDerivAt
    exact ((hc.comp_hasDerivAt s (ht.const_add z)).sub ht).congr_deriv
      (by rw [N.fixes_direction hm, sub_self])
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) 1 0
  simpa [f, sub_eq_iff_eq_add] using he

theorem equivariant (z : Active) (hz : z ∈ tube (box N.l N.u) N.r) (k : Fin 2 → ℤ) :
    N.ψ (z + shift k) = N.ψ z + shift k :=
  N.translate hz (fun i => 2 * Real.pi * k i)

def slowImage (I : Fast) (p q : Slow) : Slow × Slow :=
  let y := N.ψ (assemble I (0 : Fast) p q)
  (slow (a := 2) y.2, slow (a := 2) y.1)

def offset (I : Fast) (p q : Slow) := fast (b := 3) (N.ψ (assemble I (0 : Fast) p q)).1

variable {I : Fast} {p q : Slow}

theorem fiber (hI : I ∈ box N.l N.u) (hpq : ∀ j, p j ^ 2 + q j ^ 2 < N.r ^ 2) (t : Fast) :
    N.ψ (assemble I t p q) =
      assemble I (t + N.offset I p q) (N.slowImage I p q).1 (N.slowImage I p q).2 := by
  have hz := assemble_mem_tube hI hpq 0
  have he := N.translate hz t
  rw [longitude_add, zero_add] at he
  have hact : fast (b := 3) (N.ψ (assemble I 0 p q)).2 = I :=
    (N.actions _ hz).trans (funext (Fin.append_left I p))
  have h0 : assemble I (N.offset I p q) (N.slowImage I p q).1 (N.slowImage I p q).2 =
      N.ψ (assemble I 0 p q) := by
    let y := N.ψ (assemble I 0 p q)
    have hy : assemble (fast (b := 3) y.2) (fast (b := 3) y.1) (slow (a := 2) y.2)
        (slow (a := 2) y.1) = y :=
      Prod.ext (Fin.append_castAdd_natAdd (f := y.1)) (Fin.append_castAdd_natAdd (f := y.2))
    change fast (b := 3) y.2 = I at hact
    rw [hact] at hy
    exact hy
  rw [he, add_comm t, ← longitude_add, h0]

def normalizedPotential (I : Fast) (p q : Slow) :=
  potentialMean I (N.slowImage I p q).1 (N.slowImage I p q).2

theorem image_mem (hI : I ∈ box N.l N.u) (hpq : ∀ j, p j ^ 2 + q j ^ 2 < N.r ^ 2) (t : Fast) :
    assemble I t (N.slowImage I p q).1 (N.slowImage I p q).2 ∈ closure (tube (box N.l N.u) N.R) := by
  let c := N.offset I p q
  have h := N.into (subset_closure (assemble_mem_tube hI hpq (t - c)))
  rw [N.fiber hI hpq, show N.offset I p q = c from rfl, sub_add_cancel] at h
  exact h

theorem average (hI : I ∈ box N.l N.u) (hpq : ∀ j, p j ^ 2 + q j ^ 2 < N.r ^ 2) :
    secularAverage (fun _ => perturbation ∘ N.ψ) 0 I p q =
      N.normalizedPotential I p q + recoilMean I := by
  let y := N.slowImage I p q
  let c := N.offset I p q
  have hz := N.image_mem hI hpq
  refine Eq.trans ?_ (N.window.average hz).2
  let g := fun t => perturbation (assemble I t y.1 y.2)
  have hg (k : Fin 2 → ℤ) (t : Fast) : g (t + fun i => 2 * Real.pi * k i) = g t := by
    have ha := (N.window.safe (hz t) (v := 0) (by simpa [sq] using sq_nonneg N.R)).1
    unfold g
    rw [← longitude_add]
    exact congrArg interaction (ha.periodic k)
  unfold secularAverage
  simp only [Function.comp_apply, N.fiber hI hpq]
  exact congrArg (_ * ·) (cell_integral_add hg c)

end Change
end SpatialKAM.RPS
