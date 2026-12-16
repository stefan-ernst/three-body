module

public import ThreeBody.SpatialPrediction
public import ThreeBody.PowerTable
public import ThreeBody.PowerStability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A posteriori error on the whole forward ray. The trial orbit need
not satisfy any coefficient recurrence. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Cert
open Escape Escape.Power Set

variable {a : Input} {R t : ℝ}

theorem lift_bound {p q : Triple} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i k, |p i k-q i k| ≤ b) : ‖lift p-lift q‖ ≤ b := by
  refine (pi_norm_le_iff_of_nonneg hb).mpr fun i =>
    (pi_norm_le_iff_of_nonneg hb).mpr fun k => ?_
  simpa [lift,← Complex.ofReal_sub,Real.norm_eq_abs] using h i k

private theorem gravity (h : Admits a R) (ht : 0 ≤ t) (p : Triple)
    (hp : ‖lift p-lift a.p‖ ≤ R/80) (i k : Body) :
    |accel a.m (a.position t) i k - accel a.m p i k / U t^2| ≤
      4*‖lift ((U t)⁻¹ • a.position t)-lift p‖ / U t^2 := by
  have e := congrFun (congrFun (h.acceleration ht).symm i) k
  rw [Input.pull,one_smul,h.physical ht,realForce] at e
  simp only [part,lift,Pi.smul_apply,Complex.real_smul,← Complex.ofReal_mul,
    Complex.ofReal_re,← div_eq_inv_mul] at e
  have b := (h.valid one).near a ht
  rw [h.physical ht] at b
  have m := h.lip b hp
  rw [realForce,realForce] at m
  rw [e,← show U t = 1+5*t from rfl,← sub_div,abs_div,abs_of_pos (sq_pos_of_pos (Power.up ht))]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simpa [U,lift,← Complex.ofReal_sub,Real.norm_eq_abs] using (entry _ i k).trans m

theorem stable (h : Admits a R) (x v f p : Path 3) {d : ℝ} (hd : 0 ≤ d)
    (hx : x 0 = a.p) (hv : v 0 = a.v)
    (dx : ∀ t ≥ 0, ∀ i k, HasDerivAt (fun s => x s i k) (v t i k) t)
    (dv : ∀ t ≥ 0, ∀ i k, HasDerivAt (fun s => v s i k) (f t i k / U t^2) t)
    (scale : ∀ t ≥ 0, (U t)⁻¹ • x t = p t)
    (near : ∀ t ≥ 0, ‖lift (p t)-lift a.p‖ ≤ R/80)
    (res : ∀ t ≥ 0, ∀ i k, |accel a.m (p t) i k-f t i k| ≤ d)
    (ht : 0 ≤ t) (i k : Body) :
    |a.position t i k-x t i k| ≤ t*d := by
  let z := fun s => a.velocity s - v s
  have cd (s : ℝ) (hs : 0 ≤ s) (j l : Body) :
      HasDerivAt (fun u => z u j l) (accel a.m (a.position s) j l-f s j l/U s^2) s :=
    (h.solves.gravity s hs j l).fun_sub (dv s hs j l)
  have c : ContinuousOn (fun s => ‖z s‖) (Icc 0 t) := by
    intro s hs
    have b : ContinuousAt z s :=
      continuousAt_pi.mpr fun j => continuousAt_pi.mpr fun l => (cd s hs.1 j l).continuousAt
    exact b.norm.continuousWithinAt
  obtain ⟨u,hu,maximal⟩ := isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,ht⟩ c
  let M := ‖z u‖
  have hm : 0 ≤ M := norm_nonneg _
  have disp (s : ℝ) (hs : s ∈ Icc 0 t) (j l : Body) :
      |a.position s j l-x s j l| ≤ s*M := by
    have b := grow (fun r hr => (h.solves.velocity r hr j l).fun_sub (dx r hr j l))
      (fun r _ => line_deriv 0 M r) (by simp [hx]) (by simp)
      (fun r hr => by
        change |z r j l| ≤ M
        rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans
          (maximal (show r ∈ Icc 0 t from ⟨hr.1,hr.2.trans hs.2⟩)))) hs.1
    simpa [mul_comm] using b
  have force (s : ℝ) (hs : s ∈ Icc 0 u) (j l : Body) :
      |accel a.m (a.position s) j l-f s j l/U s^2| ≤ (M+d)/U s^2 := by
    have us := Power.up hs.1
    have b : ‖lift ((U s)⁻¹ • a.position s)-lift (p s)‖ ≤ M/5 := by
      rw [← scale s hs.1]
      apply lift_bound (by positivity)
      intro m n
      rw [Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
        ← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr us),inv_mul_le_iff₀ us]
      apply (disp s ⟨hs.1,hs.2.trans hu.2⟩ m n).trans
      unfold U; linarith
    apply (abs_sub_le _ (accel a.m (p s) j l/U s^2) _).trans
    rw [← sub_div,abs_div,abs_of_pos (sq_pos_of_pos us),add_div]
    exact add_le_add ((gravity h hs.1 _ (near s hs.1) j l).trans
      (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)))
      (div_le_div_of_nonneg_right (res s hs.1 j l) (sq_nonneg _))
  have dg (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt (fun r => (M+d)*(r/U r)) ((M+d)/U s^2) s := by
    apply (((hasDerivAt_id' s).fun_div du (Power.up hs).ne').const_mul (M+d)).congr_deriv
    unfold U; ring
  have hM : M ≤ (M+d)*(u/U u) := by
    have u0 := hu.1
    have := Power.up hu.1
    have pos : 0 ≤ (M+d)*(u/U u) := by positivity
    refine (pi_norm_le_iff_of_nonneg pos).mpr fun j =>
      (pi_norm_le_iff_of_nonneg pos).mpr fun l => ?_
    rw [Real.norm_eq_abs]
    exact grow (fun s hs => cd s hs j l) dg (by simp [z,hv]) (by simp)
      (fun s hs => force s hs j l) hu.1
  have b : u/U u ≤ 1/5 := (div_le_iff₀ (Power.up hu.1)).mpr (by unfold U; linarith)
  exact (disp t ⟨ht,le_rfl⟩ i k).trans (mul_le_mul_of_nonneg_left
    (by linarith [mul_le_mul_of_nonneg_left b (add_nonneg hm hd)]) ht)

end ThreeBody.Spatial.Cert
