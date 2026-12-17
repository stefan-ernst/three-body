module
public import ThreeBody.ClippedFlow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Bielecki weight stays bounded on the whole ray. The number
of rounds need not pay for the length of a pre-escape time mesh. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Clip
open Escape Escape.Power Flyby Set

structure Flight (a : Input) (x v : Path 3) (T : ℝ) : Prop where
  sol : Solves a.m (Icc 0 T) x v
  pos : x 0 = a.p
  speed : v 0 = a.v

def width (H : ℝ) (N : ℕ) := H+4*(H^3*2^N)

variable {a : Input} {x v : Path 3} {T t H : ℝ} {N d n : ℕ}

namespace Flight
variable (s : Flight a x v T)
include s

theorem drift (w : Polynomial ℝ) (j N : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (e : ∀ t ∈ Icc 0 T, ∀ i k, |v t i k-vel a w j t i k| ≤ b*W N t)
    (ht : t ∈ Icc 0 T) (i k : Body) :
    |x t i k-track a (loop a w j) t i k| ≤ t*(b*W N t) := by
  have mono := increasing (fun _ hs => dw N hs)
    (fun t ht => by have := Power.up ht; unfold W; positivity)
  have r := growOn ht.1
    (fun u hu => (s.sol.velocity u ⟨hu.1,hu.2.trans ht.2⟩ i k).fun_sub (dx a w j hu.1 i k))
    (fun u _ => line_deriv 0 (b*W N t) u) (by simp [s.pos]) (by simp)
    (fun u hu => (e u ⟨hu.1,hu.2.trans ht.2⟩ i k).trans
      (mul_le_mul_of_nonneg_left (mono hu.1 ht.1 hu.2) hb))
  simpa [mul_comm] using r

theorem velocity_error (band : ∀ u ∈ Icc 0 T, Band a H ((U u)⁻¹ • x u))
    (big : 2*(K H+1) ≤ (N:ℝ)) (fine : Fine H (width H N) d n)
    (j : ℕ) (hj : j ≤ n) (ht : t ∈ Icc 0 T) (i k : Body) :
    |v t i k-vel a (weights H (width H N) d) j t i k| ≤ H^3/2^j*W N t := by
  let w := weights H (width H N) d
  have h := (band t ht).large
  have hp : 0 < H := by linarith
  have kp : 0 ≤ K H := by unfold K; positivity
  have np : 1 ≤ (N:ℝ) := by linarith
  induction j generalizing t i k with
  | zero =>
    have r := growOn ht.1
      (fun u hu => (s.sol.gravity u ⟨hu.1,hu.2.trans ht.2⟩ i k).sub_const (a.v i k))
      (fun u hu => (dw N hu.1).const_mul (H^3)) (by simp [s.speed])
      (by unfold W; positivity) (by
        intro u hu
        have us := Power.up hu.1
        rw [normalize a _ hu.1,abs_div,abs_of_pos (sq_pos_of_pos us),← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        exact ((band u ⟨hu.1,hu.2.trans ht.2⟩).size i k).trans
          (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le np (weight N hu.1).1)))
    simpa [vel,part,loop] using r
  | succ j ih =>
    have jn := (Nat.le_succ j).trans hj
    have prev := fun u hu l m => ih jn (t:=u) hu l m
    apply growOn ht.1
      (fun u hu => (s.sol.gravity u ⟨hu.1,hu.2.trans ht.2⟩ i k).fun_sub (dv a w j hu.1 i k))
      (fun u hu => (dw N hu.1).const_mul (H^3/2^(j+1))) (by simp [s.speed])
      (by unfold W; positivity)
    intro u hu
    have us := Power.up hu.1
    have huT : u ∈ Icc 0 T := ⟨hu.1,hu.2.trans ht.2⟩
    let E := H^3/2^j*W N u
    have wp := (weight N hu.1).1
    have ep : 0 ≤ E := by unfold E W; positivity
    have b : H+4*E ≤ width H N := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))
        (weight N hu.1).2 (by linarith) (by positivity)
    have e (l m : Body) :
        |((U u)⁻¹ • x u) l m-point a (loop a w j) u l m| ≤ E := by
      rw [← scale _ _ hu.1,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,
        smul_eq_mul,smul_eq_mul,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr us),inv_mul_le_iff₀ us]
      apply (s.drift w j N (by positivity) prev huT l m).trans
      exact mul_le_mul_of_nonneg_right (by unfold U; linarith [hu.1]) ep
    rw [normalize a _ hu.1,← sub_div,abs_div,abs_of_pos (sq_pos_of_pos us),← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply ((band u huT).error fine b ep e i k).trans
    have q : H^2/2^n ≤ E := by
      apply le_trans _ (le_mul_of_one_le_right (by positivity : 0 ≤ H^3/2^j) wp)
      exact div_le_div₀ (by positivity) (pow_le_pow_right₀ h (by decide : 2 ≤ 3))
        (by positivity) (pow_le_pow_right₀ (by norm_num) jn)
    calc
      _ ≤ (K H+1)*E := by linarith
      _ ≤ (N:ℝ)/2*E := mul_le_mul_of_nonneg_right (by linarith) ep
      _ = _ := by unfold E; rw [pow_succ]; ring

theorem position_error (band : ∀ u ∈ Icc 0 T, Band a H ((U u)⁻¹ • x u))
    (big : 2*(K H+1) ≤ (N:ℝ)) (fine : Fine H (width H N) d n)
    (ht : t ∈ Icc 0 T) (i k : Body) :
    |x t i k-track a (loop a (weights H (width H N) d) n) t i k| ≤ t*(H^3*2^N/2^n) := by
  have hp := (band t ht).large
  have : 0 < H := by linarith
  apply (s.drift _ n N (by positivity)
    (fun _ hu => s.velocity_error band big fine n le_rfl hu) ht i k).trans
  apply mul_le_mul_of_nonneg_left _ ht.1
  exact (mul_le_mul_of_nonneg_left (weight N ht.1).2 (by positivity : 0 ≤ H^3/2^n)).trans_eq (by ring)

end Flight
end ThreeBody.Spatial.Clip
