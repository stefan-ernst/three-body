module
public import ThreeBody.FlybyWeights
public import ThreeBody.FlybyNewton
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Budget the polynomial force error independently of the number of
Picard rounds. Both estimates hold on the entire forward ray. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Flyby
open Escape Escape.Coupling Escape.Power

def Enough (R B : ℝ) (m n : ℕ) := 3*factor R B^(2^m:ℕ) ≤ 1/(8*2^n)

namespace Corridor
variable {a : Input} {R B t : ℝ} {m n : ℕ} (h : Corridor a R B)
include h

theorem sufficient (n : ℕ) : ∃ m, Enough R B m n := by
  have r := h.radius
  have b := r.trans_le h.wide
  have f : factor R B < 1 := sub_lt_self _ (by positivity)
  have f0 : 0 ≤ factor R B := sub_nonneg.mpr (pow_le_one₀ (by positivity)
    ((div_le_iff₀ (by positivity)).mpr (by linarith [h.wide])))
  obtain ⟨m,e⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 1/(8*2^n:ℝ)/3) f
  have d := (pow_le_pow_of_le_one f0 f.le (Nat.lt_two_pow_self (n:=m)).le).trans_lt e
  exact ⟨m,by unfold Enough; linarith⟩

private theorem one_step (e : Enough R B m n) {u : Curve} (hu : Fits R u) (ht : 0 ≤ t) :
    ‖prim (pull a u) t - prim (approxPull a B m u) t‖ ≤ R/(8*2^n)/5 := by
  have r := h.radius
  rw [prim_diff (h.regular hu) (approx_cont a B m hu.cont) ht]
  apply impulse_le (k:=5) (by norm_num) (by positivity) _ ht
  intro s hs
  rw [pull,approxPull,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (sq_pos_of_pos (Power.up hs))),← div_eq_inv_mul,
    mul_div_cancel₀ _ (by norm_num : (5:ℝ) ≠ 0)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply Cert.lift_bound (by positivity)
  apply Cert.Plan.weighted_error (h.atLine hs) (near a hu hs) (by positivity)
  intro i j ij
  obtain ⟨lo,hi⟩ := h.lengths hs (near a hu hs) i j ij
  exact (root_error r lo hi m).trans e

theorem bounded (e : Enough R B m n) (k : ℕ) : Fits R (rounds a B m k) := by
  have r := h.radius
  induction k with
  | zero => exact h.fits 0
  | succ k ih =>
    refine ⟨rounds_cont _ _ _ _,fun t ht => ?_⟩
    have d := h.one_step e ih ht
    have l := h.impulse ih ht
    have b : R/(8*2^n) ≤ R/8 :=
      div_le_div_of_nonneg_left r.le (by norm_num) (by linarith [one_le_pow₀ (n:=n) (by norm_num : (1:ℝ) ≤ 2)])
    rw [rounds]
    linarith [(abs_le.mp (abs_norm_sub_norm_le _ _ |>.trans d)).1]

theorem error (e : Enough R B m n) (ht : 0 ≤ t) :
    ‖correction a t - rounds a B m n t‖ ≤ R/8/2^n := by
  have r := h.radius
  have d (k : ℕ) (s : ℝ) (hs : 0 ≤ s) :
      ‖correction a s - rounds a B m k s‖ ≤ R/16/2^k + 2*(R/(8*2^n)/5) := by
    induction k generalizing s with
    | zero =>
      simp only [rounds,sub_zero,pow_zero,div_one]
      exact (h.valid.bound s hs).trans (le_add_of_nonneg_right (by positivity))
    | succ k ih =>
      rw [h.fixed hs,rounds]
      have b := h.bounded e k
      apply (norm_sub_le_norm_sub_add_norm_sub _ (prim (pull a (rounds a B m k)) s) _).trans
      apply (add_le_add (h.contract h.valid b (by positivity) ih hs) (h.one_step e b hs)).trans_eq
      rw [pow_succ]; ring
  apply (d n t ht).trans
  field_simp
  linarith

end Corridor
end ThreeBody.Spatial.Flyby
