module

public import ThreeBody.SpatialTrial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Price the inverse-cube errors relatively, before applying the
launch force majorant. This avoids a diameter-dependent constant. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Cert.Plan
open Escape Escape.Power

variable {q : Plan} {t : ℝ}

private theorem run_sum (b : Ix → Table) :
    run (sum3 b) t = ∑ k, run (b k) t := by
  simp [run,sum3,Fin.sum_univ_three]

def W (q : Plan) (t : ℝ) (i j : Body) := run (q.weight i j) t/q.Q

def weighted (a : Input) (p : Triple) (w : Grid ℝ) (i k : Body) :=
  ∑ j, if i = j then 0 else
    a.m j * (p j k-p i k) * w i j

def model (q : Plan) (t : ℝ) := weighted q.data.input (q.pos t) (q.W t)

namespace Valid
variable (h : q.Valid)
include h

private theorem price (ht : 0 ≤ t) (p : Table) (k : ℕ) (m : q.N*mass p ≤ q.Q^k) :
    |run p t / q.Q^k| ≤ 1/(q.N:ℝ) := by
  have b := h.denom
  have n := h.Npos
  rw [abs_div,abs_of_pos (pow_pos b _),div_le_div_iff₀ (by positivity) n,one_mul,mul_comm]
  apply (mul_le_mul_of_nonneg_left (bound _ _ _ (box ht).1 (box ht).2) n.le).trans
  exact_mod_cast m

private theorem edge_eq (i j k : Body) :
    run (q.diff i j k) t = (q.pos t j k-q.pos t i k)*q.Q := by
  have := h.denom
  simp [run,diff,pos,sub_mul,div_mul_cancel₀ _ this.ne']
  ring

private theorem square_eq (i j : Body) :
    run (q.square i j) t = separation (q.pos t i) (q.pos t j)^2*q.Q^2 := by
  rw [square,run_sum,separation,Real.sq_sqrt (by positivity),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_pow,← h.edge_eq]
  simp [run,sq]

theorem weight_error (ht : 0 ≤ t) (i j : Body) (ij : i ≠ j) :
    |1-separation (q.pos t i) (q.pos t j)^3*q.W t i j| ≤ 1/(q.N:ℝ) := by
  have b := h.denom
  obtain ⟨lo,hi⟩ := h.pairs i j ij
  have hw : 0 ≤ q.W t i j := div_nonneg
    ((by exact_mod_cast lo : (0:ℝ) ≤ low (q.weight i j)).trans
      (floor _ _ _ (box ht).1 (box ht).2)) b.le
  let z := separation (q.pos t i) (q.pos t j)^3*q.W t i j
  have hz : 0 ≤ z := mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hw
  have e : run (q.pair i j) t / q.Q^8 = z^2-1 := by
    have s := h.square_eq (t:=t) i j
    unfold run at s
    simp only [pair,run,ev_add,ev_mul,ev_C,Int.cast_neg,Int.cast_pow,s,z,W]
    field_simp
    ring
  have a := h.price ht _ 8 hi
  rw [e,show z^2-1 = (z-1)*(z+1) by ring,abs_mul,abs_of_pos (by positivity : 0 < z+1)] at a
  rw [abs_sub_comm]
  exact (le_mul_of_one_le_right (abs_nonneg _) (by linarith : 1 ≤ z+1)).trans a

private theorem model_eq (i k : Body) :
    run (q.force i k) t = q.model t i k * q.Q^3 := by
  rw [force,run_sum,model,weighted,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases ij : i = j
  · simp [ij,run]
  simp only [ite_eq_right ij]
  have e := h.edge_eq (t:=t) i j k
  unfold run at e
  have b := h.denom
  change _ = (↑(q.data.m j):ℝ)/q.data.den * _ * _ * _
  rw [← h.ratio]
  simp only [W,run,ev_scale,ev_mul,e]
  field_simp

theorem accel_error (ht : 0 ≤ t) (i k : Body) :
    |q.model t i k-q.f t i k| ≤ 1/(q.N:ℝ) := by
  have e := h.model_eq (t:=t) i k
  unfold run at e
  have b := h.denom
  rw [abs_sub_comm]
  apply le_trans _ (h.price ht _ 3 (h.forces i k))
  apply le_of_eq
  congr 1
  simp only [defect,run,ev_add,ev_scale,Int.cast_pow,Int.cast_neg,Int.cast_one,e,f]
  field_simp
  ring

end Valid

variable {a : Input} {R : ℝ} {p : Triple}

private theorem term (ha : Admits a R) (near : ‖lift p-lift a.p‖ ≤ R/80)
    (i j k : Body) (ij : i ≠ j) :
    |a.m j*(p j k-p i k)/separation (p i) (p j)^3| ≤ a.m j*(4/R^2) := by
  have r := ha.radius
  have m := ha.positive j
  obtain ⟨u,v⟩ := ha.size (near.trans (by linarith)) ij
  let l := separation (p i) (p j)
  have l0 : 0 ≤ l := Real.sqrt_nonneg _
  rw [realRoot,Complex.norm_of_nonneg l0] at u
  have w := v k
  simp only [edge,lift,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at w
  rw [realRoot,Complex.norm_of_nonneg l0] at w
  have lp : 0 < l := by change R^2/2 ≤ l^2 at u; nlinarith
  rw [abs_div,abs_mul,abs_of_pos m,abs_of_pos (pow_pos lp _),mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ m.le
  apply (div_le_div_of_nonneg_right w (pow_nonneg l0 3)).trans
  change 2*l/l^3 ≤ _
  rw [show 2*l/l^3 = 2/l^2 by field_simp,div_le_div_iff₀ (by positivity) (by positivity)]
  change R^2/2 ≤ l^2 at u
  linarith

theorem weighted_error (ha : Admits a R) (near : ‖lift p-lift a.p‖ ≤ R/80)
    {w : Grid ℝ} {N : ℝ} (n : 0 < N)
    (hw : ∀ i j, i ≠ j → |1-separation (p i) (p j)^3*w i j| ≤ 1/N) (i k : Body) :
    |accel a.m p i k-weighted a p w i k| ≤ R/N := by
  have r := ha.radius
  rw [accel,weighted,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ j, a.m j*(4/R^2)*(1/N))
  · apply Finset.sum_le_sum
    intro j _
    have m := ha.positive j
    by_cases ij : i = j
    · simp only [ite_eq_left ij,sub_self,abs_zero]; positivity
    simp only [ite_eq_right ij]
    let l := separation (p i) (p j)
    have lp : l ≠ 0 := by
      have e := (ha.size (near.trans (by linarith)) ij).1
      rw [realRoot,Complex.norm_real,Real.norm_eq_abs,sq_abs] at e
      change R^2/2 ≤ l^2 at e
      intro z; rw [z] at e; nlinarith
    have eq (c : ℝ) : c/l^3-c*w i j = c/l^3*(1-l^3*w i j) := by field_simp
    rw [eq,abs_mul]
    exact mul_le_mul (term ha near i j k ij) (hw i j ij) (abs_nonneg _) (by positivity)
  · rw [← Finset.sum_mul,← Finset.sum_mul,← div_eq_mul_one_div]
    apply div_le_div_of_nonneg_right _ n.le
    apply (mul_le_mul_of_nonneg_right ha.small.le (by positivity : 0 ≤ 4/R^2)).trans
    field_simp
    linarith

namespace Valid
variable (h : q.Valid)
include h

theorem residual (ht : 0 ≤ t) (i k : Body) :
    |accel q.data.input.m (q.pos t) i k-q.f t i k| ≤ (1+q.data.R)/q.N := by
  apply (abs_sub_le _ (q.model t i k) _).trans
  rw [add_comm (1:ℝ),add_div]
  exact add_le_add (weighted_error (Data.admits h.admission) (h.near ht) h.Npos
    (h.weight_error ht) i k) (h.accel_error ht i k)

theorem trajectory (ht : 0 ≤ t) (i k : Body) :
    |q.data.input.position t i k-q.x t i k| ≤ t*((1+q.data.R)/q.N) := by
  have ha := Data.admits h.admission
  have := ha.radius
  have := h.Npos
  apply stable ha q.x q.v q.f q.pos (by positivity) h.launch.1 h.launch.2
    (fun _ hs j l => (derivatives q hs j l).1) (fun _ hs j l => (derivatives q hs j l).2)
    _ (fun _ hs => h.near hs) (fun _ hs => h.residual hs) ht i k
  intro s hs
  have := Power.up hs
  funext j l
  simp only [x,pos,Pi.smul_apply,smul_eq_mul]
  field_simp

end Valid
end ThreeBody.Spatial.Cert.Plan
