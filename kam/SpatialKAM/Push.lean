module

public import SpatialKAM.Canonical
public import SpatialKAM.Hamiltonian
public import LeanPool.FixedSunPlanetaryKAM.Planetary.Hamiltonian.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The physical-time vector field before secular normalization. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS
open ThreeBody KAM.Planetary
open scoped Topology

private def innerB : V3 →L[ℝ] V3 →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ dot (by intros; simp [dot, Fin.sum_univ_three]; ring)
    (by intros; simp [dot, Fin.sum_univ_three]; ring)
    (by intros; simp [dot, Fin.sum_univ_three]; ring)
    (by intros; simp [dot, Fin.sum_univ_three]; ring)).toContinuousBilinearMap

private theorem square_deriv (x : V3) :
    HasFDerivAt (fun y => dot y y) ((2 : ℝ) • innerB x) x := by
  have h := innerB.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)
  refine h.congr_fderiv ?_
  ext v
  change dot x v + dot v x = 2 * dot x v
  simp [dot, Fin.sum_univ_three]
  ring

private theorem kinetic (L : Canonical →L[ℝ] V3) (z : Canonical) :
    HasFDerivAt (fun y => dot (L y) (L y) / 2) ((innerB (L z)).comp L) z := by
  simp only [div_eq_mul_inv]
  refine (((square_deriv (L z)).comp z L.hasFDerivAt).mul_const (2 : ℝ)⁻¹).congr_fderiv ?_
  ext v
  simp

private theorem inverse_radius (L : Canonical →L[ℝ] V3) {z : Canonical}
    (h : 0 < length3 (L z)) :
    HasFDerivAt (fun y => 1 / length3 (L y))
      ((-((length3 (L z) ^ 3)⁻¹)) • (innerB (L z)).comp L) z := by
  simp only [one_div]
  have hs := (square_deriv (L z)).sqrt (Real.sqrt_pos.mp h).ne'
  have hi := (hasDerivAt_inv h.ne').comp_hasFDerivAt (L z) hs
  refine (hi.comp z L.hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
    length3] at *
  field_simp

private def coord (i j : Fin 2) : Canonical →L[ℝ] V3 :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => V3) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Pair) i)

private theorem force (z v : Canonical) (μ : ℝ) :
    spatial v (canonicalField μ z) =
      (dot (z 1 0) (v 1 0) - (-((length3 (z 0 0) ^ 3)⁻¹)) * dot (z 0 0) (v 0 0)) +
      (dot (z 1 1) (v 1 1) - (-((length3 (z 0 1) ^ 3)⁻¹)) * dot (z 0 1) (v 0 1)) +
      μ * (dot (z 1 0 + z 1 1) (v 1 0 + v 1 1) -
        (-((length3 (z 0 1 - z 0 0) ^ 3)⁻¹)) * dot (z 0 1 - z 0 0) (v 0 1 - v 0 0)) := by
  have h0 (x : V3) : separation x 0 = length3 x := by
    simp [separation, length3, dot, pow_two]
  have h1 (x y : V3) : separation y x = length3 (y - x) := by
    rw [edge_length]
    simp [separation, sub_sq_comm]
  simp [spatial, canonicalField, accel, shear, sunFrame, masses, dot, Fin.sum_univ_three,
    h0, h1 (z 0 0) (z 0 1), ← edge_length (z 0 0) (z 0 1)]
  ring

theorem Apart.derivative {z : Canonical} (h : Apart z) (μ : ℝ) :
    HasFDerivAt (newton μ) (spatialB.flip (canonicalField μ z)) z := by
  have h0 : 0 < length3 (coord 0 0 z) := by
    have : 0 < separation 0 (z 0 0) := h 0 1 (by decide)
    rw [← edge_length, sub_zero] at this; exact this
  have h1 : 0 < length3 (coord 0 1 z) := by
    have : 0 < separation 0 (z 0 1) := h 0 2 (by decide)
    rw [← edge_length, sub_zero] at this; exact this
  have h2 : 0 < length3 ((coord 0 1 - coord 0 0) z) := by
    change 0 < length3 (z 0 1 - z 0 0)
    rw [edge_length]; exact h 1 2 (by decide)
  have hd := (((kinetic (coord 1 0) z).sub (inverse_radius _ h0)).add
    ((kinetic (coord 1 1) z).sub (inverse_radius _ h1))).add
      (((kinetic (coord 1 0 + coord 1 1) z).sub (inverse_radius _ h2)).const_mul μ)
  unfold newton
  simp only [interaction, Fin.sum_univ_two]
  refine hd.congr_fderiv ?_
  ext v
  exact (force z v μ).symm

theorem admissible.near {x : Input} (h : admissible x) : ∀ᶠ y in 𝓝 x, admissible y := by
  have ha := (planes_regular h.1 h.2.1).1
  have h1 : ContinuousAt (fun y => (split y).1.1) x := split.continuous.continuousAt.fst.fst
  have h2 : ContinuousAt (fun y => (split y).1.2) x := split.continuous.continuousAt.fst.snd
  have h3 := (ha.comp (split.analyticAt x)).continuousAt
  exact (h1.eventually (isOpen_poincareDom.eventually_mem h.1)).and
    ((h2.eventually (isOpen_poincareDom.eventually_mem h.2.1)).and
      (h3.eventually (open_regular.eventually_mem h.2.2)))

theorem admissible.reduced_derivative {x : Input} (h : admissible x) (hp : Apart (raw x)) (μ : ℝ) :
    HasFDerivAt (reduced μ ∘ Prod.fst)
      ((spatialB.flip (canonicalField μ (raw x))).comp (fderiv ℝ raw x)) x := by
  have hd := ((hp.derivative μ).comp x h.chart.1.differentiableAt.hasFDerivAt)
  have he : (newton μ ∘ raw) =ᶠ[𝓝 x] reduced μ ∘ Prod.fst :=
    h.near.mono fun _ hy => hy.pullback μ
  exact hd.congr_of_eventuallyEq he.symm

theorem admissible.differentiable {x : Input} (h : admissible x) (hp : Apart (raw x)) (μ : ℝ) :
    DifferentiableAt ℝ (reduced μ) x.1 := by
  have hu := (hasFDerivAt_id (𝕜 := ℝ) x.1).prodMk (hasFDerivAt_const x.2 x.1)
  exact ((h.reduced_derivative hp μ).comp x.1 hu).differentiableAt

theorem admissible.push {x : Input} (h : admissible x) (hp : Apart (raw x)) (μ : ℝ) :
    fderiv ℝ raw x (KAM.hamiltonianVectorField (reduced μ) x.1, 0) = canonicalField μ (raw x) := by
  have hr := h.reduced_derivative hp μ
  have hs := h.differentiable hp μ
  have hD : Module.finrank ℝ Input = Module.finrank ℝ Canonical := by
    simp [Input, Active, Phase, Node, Canonical, Pair, Vec, Module.finrank_prod,
      Module.finrank_pi_fintype]
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hD
    (f := (fderiv ℝ raw x).toLinearMap)).mp h.chart.2
  obtain ⟨u, hu⟩ := sur (canonicalField μ (raw x))
  change fderiv ℝ raw x u = canonicalField μ (raw x) at hu
  have eq (v : Input) : KAM.symplecticForm v.1 u.1 + wedge v.2 u.2 =
      KAM.symplecticForm v.1 (KAM.hamiltonianVectorField (reduced μ) x.1) := by
    rw [← h.symplectic, hu, symplecticForm_hamiltonianVectorField]
    exact DFunLike.congr_fun (hr.unique (hs.hasFDerivAt.comp x (hasFDerivAt_fst))) v
  have hact : u.1 = KAM.hamiltonianVectorField (reduced μ) x.1 := by
    refine (eq_linearField_iff (fderiv ℝ (reduced μ) x.1) u.1).mp fun w => ?_
    simpa [wedge, symplecticForm_hamiltonianVectorField] using eq (w, 0)
  have hv : u.2 = 0 := by
    apply Prod.ext
    · simpa [wedge, KAM.symplecticForm] using eq (0, 0, 1)
    · simpa [wedge, KAM.symplecticForm] using eq (0, 1, 0)
  rw [← hu, ← hact, ← hv]

end SpatialKAM.RPS
