module

public import SpatialKAM.PolarRay
import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.NormalForm.Remainder
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring

/-! Diagonal derivatives of the literal spatial potential after the
canonical eigenframe. All slow directions are allowed. The quartic
is still before the degree-four homological equation. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS
open KAM.Planetary Set SpatialKAM.RPS.Frame
open scoped Topology

def Change.mean (N : Change) (I : Fast) (z : Phase 3) :=
  N.normalizedPotential I z.1 z.2

theorem Change.diagonal (N : Change) {I : Fast} (hI : I ∈ box N.l N.u)
    {k : ℕ} (hk : k ≤ 6) (z : Phase 3) :
    iteratedFDeriv ℝ k (N.mean I) 0 (fun _ => z) =
      iteratedDeriv k (fun s : ℝ => N.mean I (s • z)) 0 := by
  obtain ⟨U, ho, hu, hd⟩ := N.smooth_average hI
  let f := fun x : Phase 3 =>
    secularAverage (fun _ => perturbation ∘ N.ψ) 0 I x.1 x.2 - recoilMean I
  have he : N.mean I =ᶠ[𝓝 0] f := by
    filter_upwards [discs_nhds N.pos] with x hx
    unfold f mean
    rw [N.average hI hx, add_sub_cancel_right]
  have hl : (fun s : ℝ => N.mean I (s • z)) =ᶠ[𝓝 0] fun s => f (0 + s • z) := by
    simp only [zero_add]
    exact he.comp_tendsto (show Filter.Tendsto (fun s : ℝ => s • z) (𝓝 0) (𝓝 0) by
      have h : ContinuousAt (fun s : ℝ => s • z) 0 := by fun_prop
      simpa using h.tendsto)
  have hf : ContDiffOn ℝ k f U := (hd.sub contDiffOn_const).of_le (by exact_mod_cast hk)
  have h0 : (0 : Phase 3) + (0 : ℝ) • z ∈ U := by
    rw [zero_smul, zero_add]
    exact hu (subset_closure (mem_of_mem_nhds (discs_nhds N.pos)))
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds, hl.iteratedDeriv_eq k,
    iteratedDeriv_eq_iteratedFDeriv, p11cN_iteratedFDeriv_line ho k hf 0 z h0]
  simp

def rotated (I : Fast) (z : Phase 3) : Phase 3 := (rotate I z.1, rotate I z.2)

def quadratic (I : Fast) (z : Phase 3) :=
  ∑ j, frequencies I j * oscillatorAction z.1 z.2 j

def quartic (I : Fast) (z : Phase 3) :=
  p11cQuartic (p11cCoeffs unitPlanets (unitPlanets.axes I)) (Ray.horizontal (rotated I z)) +
    iteratedDeriv 2 (Ray.coeff I (rotated I z)) 0 / 2

private theorem rotate_scale (I : Fast) (s : ℝ) (v : Slow) :
    rotate I (s • v) = s • rotate I v := by
  have he : firstTwo (s • v) = s • firstTwo v := rfl
  rw [rotate, he, Matrix.mulVec_smul, rotate]
  funext i
  fin_cases i <;> rfl

private theorem horiz_rotated (I : Fast) (z : Phase 3) :
    Ray.horizontal (rotated I z) =
      p11cRotateSlow (p11cFrame unitPlanets (unitPlanets.axes I)) (Ray.horizontal z) := by
  ext i <;> fin_cases i <;> rfl

private theorem product_jet {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : ContDiffAt ℝ 4 g 0) :
    iteratedDeriv 2 (fun t => f t + t^2 * g t) 0 = iteratedDeriv 2 f 0 + 2 * g 0 ∧
    iteratedDeriv 4 (fun t => f t + t^2 * g t) 0 =
      iteratedDeriv 4 f 0 + 12 * iteratedDeriv 2 g 0 := by
  have hp : ContDiffAt ℝ 4 (fun t : ℝ => t^2) 0 := by fun_prop
  constructor
  · have h2 : ContDiffAt ℝ 2 g 0 := hg.of_le (by norm_num)
    have h3 : ContDiffAt ℝ 2 (fun t : ℝ => t^2) 0 := by fun_prop
    rw [iteratedDeriv_fun_add hf.contDiffAt (h3.mul h2),
      iteratedDeriv_fun_mul h3 h2]
    norm_num [Finset.sum_range_succ, Nat.descFactorial, Nat.choose]
  · rw [iteratedDeriv_fun_add hf.contDiffAt (hp.mul hg),
      iteratedDeriv_fun_mul hp hg]
    norm_num [Finset.sum_range_succ, Nat.descFactorial, Nat.choose]

namespace Window
variable {l u I : Fast} {R : ℝ} (W : Window l u R)
include W

/-- CP (7.21) in the unit-mass chart, and the exact remaining
quartic before normalization. -/
theorem spatial_jet (hI : I ∈ box l u) (z : Phase 3) :
    iteratedFDeriv ℝ 2 (W.frame.mean I) 0 (fun _ => z) = 2 * quadratic I z ∧
    iteratedFDeriv ℝ 4 (W.frame.mean I) 0 (fun _ => z) = 24 * quartic I z := by
  let a := unitPlanets.axes I
  let S := p11cSecular (p11cHatFix unitPlanets) I
  let w := Ray.horizontal (rotated I z)
  let g := Ray.coeff I (rotated I z)
  have hc : I ∈ Icc l u := ⟨fun i => (hI i trivial).1.le, fun i => (hI i trivial).2.le⟩
  have hi (i : Fin 2) := (W.positive i).trans_le (hc.1 i)
  have ha : a ∈ p11cAxes := W.frame_domain hc
  have he : unitPlanets.actions a = I := p11cB_actions_axes _ unit_valid hi
  have hS : AnalyticAt ℝ S 0 :=
    (p11cB_secular_analyticAt _ unit_valid (W.frame_domain hc) hi).comp_of_eq
      (f := fun x : Phase 2 => (I,x)) (analyticAt_const.prod analyticAt_id) rfl
  have hf : AnalyticAt ℝ (fun t : ℝ => S (t • w)) 0 :=
    hS.comp_of_eq (f := fun t : ℝ => t • w) (analyticAt_id.smul analyticAt_const) (by simp)
  have hr : (fun s : ℝ => W.frame.mean I (s • z)) =ᶠ[𝓝 0]
      fun s => S (s • w) + s^2 * g s := by
    simp only [Change.mean, Change.normalizedPotential, W.frame_slow, Prod.smul_fst,
      Prod.smul_snd, rotate_scale]
    exact Ray.split W hI (rotated I z)
  obtain ⟨h2, h4⟩ := product_jet hf (Ray.coeff_smooth W hI (rotated I z))
  rw [W.frame.diagonal hI (by decide : 2 ≤ 6), W.frame.diagonal hI (by decide : 4 ≤ 6),
    hr.iteratedDeriv_eq 2, hr.iteratedDeriv_eq 4, h2, h4,
    ← p11cB_diag hS 2 w, ← p11cB_diag hS 4 w]
  constructor
  · have hh := quadratic_physical_bridge _ unit_valid a ha w
    rw [he, p11cHomogeneousPart, show w = _ from horiz_rotated I z,
      p11cB_quad_rot _ unit_valid ha] at hh
    rw [← horiz_rotated I z] at hh
    change iteratedFDeriv ℝ 2 S 0 (fun _ => w) / _ = _ at hh
    norm_num [Nat.factorial] at hh
    rw [Ray.coeff_zero W hI (rotated I z)]
    have hv : Ray.pole (rotated I z) = Ray.pole z := rfl
    rw [hv]
    simp only [Ray.horizontal, firstTwo, Fin.castSucc_zero,
      show (1 : Fin 2).castSucc = 1 from rfl] at hh
    simp only [quadratic, Fin.sum_univ_three, oscillatorAction, Ray.pole, action, sq,
      frequencies, p11cBFreq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    unfold a at hh
    linarith
  · have hh := qe_fix_jet _ unit_valid ha w
    rw [he] at hh
    change iteratedFDeriv ℝ 4 S 0 (fun _ => w) = _ at hh
    rw [hh]
    unfold quartic w a
    ring

end Window
end SpatialKAM.RPS
