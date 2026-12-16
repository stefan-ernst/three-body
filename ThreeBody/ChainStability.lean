module
public import ThreeBody.SpatialStability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single invariant for a chain of rounded Taylor steps. It does
not charge a separate exponential factor at every subdivision. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Cert.Chain
open Escape Escape.Power Set

abbrev UnitI := Icc (0:ℝ) 1

private theorem compare_abs {x y u v : ℝ → ℝ}
    (dx : ∀ s ∈ UnitI, HasDerivAt x (u s) s)
    (dy : ∀ s ∈ UnitI, HasDerivAt y (v s) s)
    (h : |x 0| ≤ y 0) (b : ∀ s ∈ UnitI, |u s| ≤ v s)
    {s : ℝ} (hs : s ∈ UnitI) : |x s| ≤ y s := by
  have mono {f g : ℝ → ℝ} (der : ∀ r ∈ UnitI, HasDerivAt f (g r) r)
      (pos : ∀ r ∈ UnitI, 0 ≤ g r) : f 0 ≤ f s :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun r hr => (der r hr).continuousAt.continuousWithinAt)
      (fun r hr => (der r (interior_subset hr)).hasDerivWithinAt)
      (fun r hr => pos r (interior_subset hr)) ⟨le_rfl,zero_le_one⟩ hs hs.1
  have l := mono (fun r hr => (dy r hr).fun_add (dx r hr))
    (fun r hr => by linarith [abs_le.mp (b r hr)])
  have r := mono (fun r hr => (dy r hr).fun_sub (dx r hr))
    (fun r hr => by linarith [abs_le.mp (b r hr)])
  exact abs_le.mpr ⟨by linarith [abs_le.mp h],by linarith [abs_le.mp h]⟩

def Enclosed (a : Input) (d t : ℝ) (p v : Triple) :=
  (∀ i k, |a.position t i k-U t*p i k| ≤ d*t) ∧
  ∀ i k, |a.velocity t i k-v i k| ≤ 3*d*(t/U t)

theorem propagate {a : Input} {R d δ : ℝ} (ha : Admits a R) (hd : 0 ≤ d) (hδ : 0 < δ)
    {T : ℝ → ℝ} (dt : ∀ s, HasDerivAt T δ s) (time : ∀ s ∈ UnitI, 0 ≤ T s)
    (p v g f : Path 3) (init : Enclosed a d (T 0) (p 0) (v 0))
    (dx : ∀ s ∈ UnitI, ∀ i k, HasDerivAt (fun r => U (T r)*p r i k) (δ*g s i k) s)
    (dv : ∀ s ∈ UnitI, ∀ i k, HasDerivAt (fun r => v r i k) (δ*(f s i k/U (T s)^2)) s)
    (near : ∀ s ∈ UnitI, ‖lift (p s)-lift a.p‖ ≤ R/80)
    (drift : ∀ s ∈ UnitI, ∀ i k, |v s i k-g s i k| ≤ d/4)
    (kick : ∀ s ∈ UnitI, ∀ i k, |accel a.m (p s) i k-f s i k| ≤ d/4) :
    Enclosed a d (T 1) (p 1) (v 1) := by
  let z := fun s => a.velocity (T s)-v s
  have cd (s : ℝ) (hs : s ∈ UnitI) (j l : Body) :
      HasDerivAt (fun r => z r j l)
        (δ*(accel a.m (a.position (T s)) j l-f s j l/U (T s)^2)) s := by
    apply (((ha.solves.gravity _ (time s hs) j l).comp s (dt s)).fun_sub
      (dv s hs j l)).congr_deriv
    ring
  have c : ContinuousOn (fun s => ‖z s‖) UnitI := by
    intro s hs
    have b : ContinuousAt z s :=
      continuousAt_pi.mpr fun j => continuousAt_pi.mpr fun l => (cd s hs j l).continuousAt
    exact b.norm.continuousWithinAt
  have h0 : 0 ∈ UnitI := ⟨le_rfl,zero_le_one⟩
  have h1 : 1 ∈ UnitI := ⟨zero_le_one,le_rfl⟩
  obtain ⟨u,hu,mx⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h0⟩ c
  let M := ‖z u‖
  have hm : 0 ≤ M := norm_nonneg _
  have position (b : ℝ) (bd : d ≤ b) (bm : M+d/4 ≤ b)
      (s : ℝ) (hs : s ∈ UnitI) (i k : Body) :
      |a.position (T s) i k-U (T s)*p s i k| ≤ b*T s := by
    apply compare_abs (fun r hr => ((ha.solves.velocity _ (time r hr) i k).comp r (dt r)).fun_sub
      (dx r hr i k)) (fun r _ => (dt r).const_mul b)
      ((init.1 i k).trans (mul_le_mul_of_nonneg_right bd (time 0 h0))) _ hs
    intro r hr
    have l : |a.velocity (T r) i k-v r i k| ≤ M := by
      change |z r i k| ≤ M
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans (mx hr))
    rw [mul_comm δ,← sub_mul,abs_mul,abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_right
      ((abs_sub_le _ _ _).trans ((add_le_add l (drift r hr i k)).trans bm)) hδ.le
  have velocity (b : ℝ) (bd : 3*d ≤ b) (bm : M+2*d ≤ b)
      (s : ℝ) (hs : s ∈ UnitI) (i k : Body) : |z s i k| ≤ b*(T s/U (T s)) := by
    have dg (r : ℝ) (hr : r ∈ UnitI) :
        HasDerivAt (fun x => b*(T x/U (T x))) (δ*(b/U (T r)^2)) r := by
      apply (((dt r).fun_div (du.comp r (dt r)) (Power.up (time r hr)).ne').const_mul b).congr_deriv
      simp only [Function.comp_apply,U]
      ring
    apply compare_abs (fun r hr => cd r hr i k) dg ((init.2 i k).trans
      (mul_le_mul_of_nonneg_right bd (div_nonneg (time 0 h0) (Power.up (time 0 h0)).le))) _ hs
    intro r hr
    have tr := time r hr
    have ur := Power.up tr
    have norm : ‖lift ((U (T r))⁻¹ • a.position (T r))-lift (p r)‖ ≤ (M+d)/5 := by
      apply lift_bound (by positivity)
      intro j l
      rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul,div_sub' ur.ne',
        abs_div,abs_of_pos ur,div_le_iff₀ ur]
      apply (position (M+d) (by linarith) (by linarith) r hr j l).trans
      unfold U; linarith
    rw [abs_mul,abs_of_pos hδ]
    apply mul_le_mul_of_nonneg_left _ hδ.le
    apply (abs_sub_le _ (accel a.m (p r) i k/U (T r)^2) _).trans
    rw [← sub_div,abs_div,abs_of_pos (sq_pos_of_pos ur)]
    apply (add_le_add (Cert.gravity ha tr _ (near r hr) i k)
      (div_le_div_of_nonneg_right (kick r hr i k) (sq_nonneg _))).trans
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have small : M ≤ 3*d/4 := by
    by_contra! bad
    let b := max (3*d) (M+2*d)
    have bp : 0 ≤ b := le_trans (by positivity) (le_max_left _ _)
    have ub : M ≤ b/5 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ b/5)).mpr fun i =>
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
      rw [Real.norm_eq_abs]
      apply (velocity b (le_max_left _ _) (le_max_right _ _) u hu i k).trans
      rw [← mul_one_div b 5]
      apply mul_le_mul_of_nonneg_left _ bp
      rw [div_le_div_iff₀ (Power.up (time u hu)) (by norm_num)]
      unfold U; linarith
    unfold b at ub
    rcases max_choice (3*d) (M+2*d) with h|h <;> rw [h] at ub <;> linarith
  exact ⟨position d le_rfl (by linarith) 1 h1,velocity (3*d) le_rfl (by linarith) 1 h1⟩

end ThreeBody.Spatial.Cert.Chain
