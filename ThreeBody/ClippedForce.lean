module
public import ThreeBody.ClippedWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Clip
open Finset

def model (a : Input) (w : Polynomial ℝ) (p : Triple) :=
  Cert.Plan.weighted a p (fun i j => w.eval (separation (p i) (p j)^2))

def K (H : ℝ) := H*(12*H^5+2*(H^3+1))

structure Band (a : Input) (H : ℝ) (p : Triple) : Prop where
  large : 1 ≤ H
  positive : ∀ i, 0 < a.m i
  mass : ∑ i, a.m i ≤ H
  edges : ∀ i j, i ≠ j → 1/H ≤ separation (p i) (p j) ∧ separation (p i) (p j) ≤ H

variable {a : Input} {H B E : ℝ} {p q : Triple} {d n : ℕ}

private theorem component (p : Triple) (i j k : Body) :
    |p j k-p i k| ≤ separation (p i) (p j) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact single_le_sum (f:=fun l => (p j l-p i l)^2) (fun _ _ => sq_nonneg _) (mem_univ k)

def forceAt (a : Input) (p r : Triple) (i k : Body) :=
  ∑ j, if i = j then 0 else a.m j * (p j k-p i k) / r i j ^ 3

theorem force_size (positive : ∀ i, 0 < a.m i) (mass : ∑ i, a.m i ≤ H)
    {r : Triple} {u : ℝ} (hp : 0 < H) (hu : 0 < u)
    (floor : ∀ i j, i ≠ j → u/H ≤ r i j)
    (major : ∀ i j, i ≠ j → separation (p i) (p j) ≤ r i j) (i k : Body) :
    |forceAt a p r i k| ≤ H^3/u^2 := by
  unfold forceAt
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ j, a.m j*(H/u)^2)
  · refine sum_le_sum fun j _ => ?_
    have m := positive j
    split
    · rw [abs_zero]; positivity
    rename_i ij
    have l := floor i j ij
    have s := (div_pos hu hp).trans_le l
    rw [abs_div,abs_mul,abs_of_pos m,abs_of_pos (pow_pos s _),mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ m.le
    apply (div_le_div_of_nonneg_right ((component p i j k).trans (major i j ij))
      (by positivity : 0 ≤ r i j ^ 3)).trans
    rw [show r i j / r i j ^ 3 = (1 / r i j)^2 by field_simp]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ s hu]
    linarith [(div_le_iff₀ hp).mp l]
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right mass (sq_nonneg _)).trans_eq (by ring)

namespace Band
variable (h : Band a H p)
include h

theorem size (i k : Body) : |accel a.m p i k| ≤ H^3 := by
  exact (force_size h.positive h.mass (p:=p) (r:=fun i j => separation (p i) (p j))
    (by linarith [h.large]) zero_lt_one (fun i j ij => (h.edges i j ij).1)
    (fun _ _ _ => le_rfl) i k).trans_eq (by simp)

private theorem pair (fine : Fine H B d n) (be : H+4*E ≤ B)
    (ep : 0 ≤ E) (e : ∀ i k, |p i k-q i k| ≤ E) (i j k : Body) (ij : i ≠ j) :
    |(p j k-p i k)/separation (p i) (p j)^3 -
      (q j k-q i k)*(weights H B d).eval (separation (q i) (q j)^2)| ≤
      (12*H^5+2*(H^3+1))*E + H*(1/2^n) := by
  have hp : 0 < H := by linarith [h.large]
  let x := separation (p i) (p j)
  let y := separation (q i) (q j)
  let w := (weights H B d).eval (y^2)
  obtain ⟨lo,hi⟩ := h.edges i j ij
  have r : |x-y| ≤ 4*E := change_bound p q i j ep e
  have yb : y ≤ B := by change x ≤ H at hi; linarith [(abs_le.mp r).1]
  have u : |w-kernel H y| ≤ 1/2^n :=
    approx hp (by linarith) fine (Real.sqrt_nonneg _) yb
  have v : |w| ≤ H^3+1 := by
    have := one_le_pow₀ (n:=n) (by norm_num : (1:ℝ) ≤ 2)
    linarith [(abs_sub_abs_le_abs_sub w (kernel H y)),kernel_bound hp y,
      one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) this]
  have c : |kernel H x-w| ≤ 3*H^4*(4*E)+1/2^n := by
    apply (abs_sub_le _ (kernel H y) _).trans
    rw [abs_sub_comm (kernel H y)]
    exact add_le_add ((kernel_lip hp x y).trans
      (mul_le_mul_of_nonneg_left ((cap_diff H x y).trans r) (by positivity))) u
  have z : |(p j k-p i k)-(q j k-q i k)| ≤ 2*E := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (e i k),abs_le.mp (e j k)]
  have eq : (p j k-p i k)/x^3 - (q j k-q i k)*w =
      (p j k-p i k)*(kernel H x-w)+((p j k-p i k)-(q j k-q i k))*w := by
    rw [kernel,cap,max_eq_right (show 1/H ≤ x from lo)]
    ring
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul ((component p i j k).trans hi) c (abs_nonneg _) hp.le)
    (mul_le_mul z v (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem error (fine : Fine H B d n) (be : H+4*E ≤ B)
    (ep : 0 ≤ E) (e : ∀ i k, |p i k-q i k| ≤ E) (i k : Body) :
    |accel a.m p i k-model a (weights H B d) q i k| ≤ K H*E+H^2/2^n := by
  have hp : 0 < H := by linarith [h.large]
  let C := (12*H^5+2*(H^3+1))*E + H*(1/2^n)
  have cp : 0 ≤ C := by unfold C; positivity
  rw [accel,model,Cert.Plan.weighted,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ j, a.m j*C)
  · refine sum_le_sum fun j _ => ?_
    have m := h.positive j
    split
    · simp only [sub_zero,abs_zero]; positivity
    rename_i ij
    rw [mul_div_assoc,mul_assoc,← mul_sub,abs_mul,abs_of_pos m]
    exact mul_le_mul_of_nonneg_left (h.pair fine be ep e i j k ij) m.le
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right h.mass cp).trans_eq (by unfold K C; ring)

end Band
end ThreeBody.Spatial.Clip
