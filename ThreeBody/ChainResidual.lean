module

public import ThreeBody.ChainCheck
public import ThreeBody.ChainStability
public import ThreeBody.SpatialResidual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Interpret the full polynomial residuals on one closed step. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Cert.Chain
open Escape Escape.Power Escape.Cells

variable {c : Config} {b : Step} {n : Node} {s : ℝ}

structure Good (c : Config) : Prop where
  admission : c.data.ok
  gp : 0 < (c.g:ℝ)
  np : 0 < (c.N:ℝ)

theorem Config.good (ok : c.ok) : Good c := by
  simp only [Config.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1,by exact_mod_cast ok.2.1,by exact_mod_cast ok.2.2⟩

theorem Good.denom (h : Good c) : 0 < (c.Q:ℝ) := by
  have ok := h.admission
  simp only [Data.ok,decide_eq_true_eq] at ok
  unfold Config.Q
  rw [Int.cast_mul]
  exact mul_pos h.gp (by exact_mod_cast ok.1)

theorem Good.ratio (h : Good c) (a : ℤ) :
    (↑(c.g*a:ℤ):ℝ)/c.Q = (a:ℝ)/c.data.den := by
  have := h.gp
  unfold Config.Q
  push_cast
  field_simp

def Config.d (c : Config) := 4*((1+c.data.R)/c.N)

theorem Good.pos (h : Good c) : 0 ≤ c.d := by
  have := (Data.admits h.admission).radius
  have := h.np
  unfold Config.d
  positivity

namespace Step
variable (b c) in
def Y (s : ℝ) : Triple := fun i k => val (b.y i k) s/c.Q
variable (b c) in
def V (s : ℝ) : Triple := fun i k => val (b.v i k) s/c.Q
variable (b c) in
def W (s : ℝ) : Grid ℝ := fun i k => val (b.w i k) s/c.Q
variable (b n) in
def T (s : ℝ) := (n.tick:ℝ)/40 + b.span/40*s
variable (b c n) in
def G (s : ℝ) : Triple := fun i k =>
  5*b.Y c s i k + val (b.B n) s*val (diff (b.y i k)) s/(b.span*c.Q:ℝ)
variable (b c n) in
def F (s : ℝ) : Triple := fun i k =>
  val (b.B n) s^2*val (diff (b.v i k)) s/(40*b.span*c.Q:ℝ)

private theorem clock : val (b.B n) s = 40*U (b.T n s) := by
  simp [B,val,U,T]
  ring

private theorem eval_sum (f : Ix → Poly) :
    val (sum3 f) s = ∑ k, val (f k) s := by
  simp [sum3,Fin.sum_univ_three]

structure Valid (b : Step) (c : Config) (n : Node) extends Good c where
  span : 0 < (b.span:ℝ)
  init : ∀ i k, first (b.y i k) = n.y i k ∧ first (b.v i k) = n.v i k
  tube : ∀ i k, 80*size (plus (b.y i k) [-(c.g*c.data.p i k)]) ≤ c.g*c.data.radius
  drift : ∀ i k, c.N*size (b.drift n i k) ≤ b.span*c.Q
  kick : ∀ i k, c.N*size (b.kick c n i k) ≤ 40*b.span*c.Q^3
  pairs : ∀ i j, i ≠ j → 0 ≤ lower (b.w i j) ∧ c.N*size (b.pair c i j) ≤ c.Q^8

theorem checked (hc : Good c) (ok : b.check c n) : Valid b c n := by
  simp only [check,decide_eq_true_eq] at ok
  obtain ⟨a,u,w⟩ := ok
  exact ⟨hc,by exact_mod_cast a,fun i k => ⟨(u i k).1,(u i k).2.1⟩,
    fun i k => (u i k).2.2.1,fun i k => (u i k).2.2.2.1,fun i k => (u i k).2.2.2.2,w⟩

namespace Valid
variable (h : Valid b c n)
include h

private theorem price (hs : s ∈ UnitI) (p : Poly) (m : ℤ)
    (hm : 0 < (m:ℝ)) (ok : c.N*size p ≤ m) :
    |val p s/m| ≤ 1/(c.N:ℝ) := by
  rw [abs_div,abs_of_pos hm,div_le_div_iff₀ hm h.np,one_mul,mul_comm]
  apply (mul_le_mul_of_nonneg_left (val_bound _ _ hs) h.np.le).trans
  exact_mod_cast ok

theorem near (hs : s ∈ UnitI) : ‖lift (b.Y c s)-lift c.data.input.p‖ ≤ c.data.R/80 := by
  have := (Data.admits h.admission).radius
  have q := h.denom
  apply lift_bound (by positivity)
  intro i k
  let p := plus (b.y i k) [-(c.g*c.data.p i k)]
  have m : 80*(size p:ℝ) ≤ (↑(c.g*c.data.radius:ℤ):ℝ) := by exact_mod_cast h.tube i k
  have u := val_bound p _ hs
  unfold p at u
  rw [val_plus,val_single,Int.cast_neg,← sub_eq_add_neg] at u
  change |val (b.y i k) s/c.Q - (c.data.p i k:ℝ)/c.data.den| ≤
    (c.data.radius:ℝ)/c.data.den/80
  rw [← h.ratio,← h.ratio c.data.radius,← sub_div,abs_div,abs_of_pos q]
  field_simp
  linarith

private theorem edge_eq (i j k : Body) :
    val (b.edge i j k) s = (b.Y c s j k-b.Y c s i k)*c.Q := by
  simp [edge,Y,sub_mul,div_mul_cancel₀ _ h.denom.ne']
  ring

private theorem square_eq (i j : Body) :
    val (b.square i j) s = separation (b.Y c s i) (b.Y c s j)^2*c.Q^2 := by
  rw [square,eval_sum,separation,Real.sq_sqrt (by positivity),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_pow,← h.edge_eq]
  simp [sq]

theorem weight (hs : s ∈ UnitI) (i j : Body) (ij : i ≠ j) :
    |1-separation (b.Y c s i) (b.Y c s j)^3*b.W c s i j| ≤ 1/(c.N:ℝ) := by
  have q := h.denom
  obtain ⟨lo,hi⟩ := h.pairs i j ij
  have hw : 0 ≤ b.W c s i j := div_nonneg
    ((by exact_mod_cast lo : (0:ℝ) ≤ lower (b.w i j)).trans (val_lower _ _ hs)) q.le
  let z := separation (b.Y c s i) (b.Y c s j)^3*b.W c s i j
  have hz : 0 ≤ z := mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hw
  have e : val (b.pair c i j) s / (↑(c.Q^8:ℤ):ℝ) = z^2-1 := by
    simp only [pair,val_plus,val_times,val_single,Int.cast_neg,Int.cast_pow,h.square_eq,z,W]
    field_simp
    ring
  have a := h.price hs _ _ (by rw [Int.cast_pow]; positivity) hi
  rw [e,show z^2-1 = (z-1)*(z+1) by ring,abs_mul,abs_of_pos (by positivity : 0 < z+1)] at a
  rw [abs_sub_comm]
  exact (le_mul_of_one_le_right (abs_nonneg _) (by linarith : 1 ≤ z+1)).trans a

private theorem model (i k : Body) :
    val (b.force c i k) s = Plan.weighted c.data.input (b.Y c s) (b.W c s) i k*c.Q^3 := by
  rw [force,eval_sum,Plan.weighted,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases ij : i = j
  · simp [ij]
  simp only [ite_eq_right ij]
  have q := h.denom
  change _ = (↑(c.data.m j):ℝ)/c.data.den * _ * _ * _
  rw [← h.ratio]
  simp only [val_mulC,val_times,h.edge_eq,W]
  field_simp

theorem velocity (hs : s ∈ UnitI) (i k : Body) :
    |b.V c s i k-b.G c n s i k| ≤ c.d/4 := by
  have q := h.denom
  have l := h.span
  have r := (Data.admits h.admission).radius
  have a := h.price hs _ _ (by push_cast; positivity) (h.drift i k)
  apply le_trans _ (a.trans (show 1/(c.N:ℝ) ≤ c.d/4 by
    unfold Config.d
    rw [mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]
    exact div_le_div_of_nonneg_right (by linarith) h.np.le))
  rw [abs_sub_comm]
  apply le_of_eq
  congr 1
  simp only [G,Y,V,Step.drift,val_plus,val_times,val_mulC]
  push_cast
  field_simp
  ring

theorem acceleration (hs : s ∈ UnitI) (i k : Body) :
    |accel c.data.input.m (b.Y c s) i k-b.F c n s i k| ≤ c.d/4 := by
  have q := h.denom
  have l := h.span
  have a := h.price hs _ _ (by push_cast; positivity) (h.kick i k)
  have w := Plan.weighted_error (Data.admits h.admission) (h.near hs) h.np (h.weight hs) i k
  unfold Config.d
  rw [mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0),add_comm (1:ℝ),add_div]
  apply (abs_sub_le _ _ _).trans (add_le_add w _)
  rw [abs_sub_comm]
  apply le_trans _ a
  apply le_of_eq
  congr 1
  simp only [Step.kick,val_plus,val_times,val_mulC,h.model,F]
  push_cast
  field_simp
  ring

theorem deriv (ht : 0 ≤ b.T n s) (i k : Body) :
    HasDerivAt (fun r => U (b.T n r)*b.Y c r i k) (b.span/40*b.G c n s i k) s ∧
    HasDerivAt (fun r => b.V c r i k) (b.span/40*(b.F c n s i k/U (b.T n s)^2)) s := by
  have l := h.span
  have u := Power.up ht
  have dt : HasDerivAt (b.T n) (b.span/40) s := line_deriv _ _ _
  constructor
  · apply ((du.comp s dt).fun_mul ((val_deriv _ _).div_const (c.Q:ℝ))).congr_deriv
    simp only [G,Y,clock,Function.comp_apply]
    field_simp
  · apply ((val_deriv _ _).div_const (c.Q:ℝ)).congr_deriv
    rw [F,clock]
    field_simp

end Valid
end Step
end ThreeBody.Spatial.Cert.Chain
