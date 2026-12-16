module

public import ThreeBody.SpatialCheck
public import ThreeBody.SpatialStability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Interpret the independently supplied launch and the nine trial
coordinates. The constant and log terms enforce the launch exactly. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Cert
open Escape Escape.Power

def Data.input (a : Data) : Input :=
  ⟨fun i => a.m i / (a.den:ℝ),fun i k => a.p i k / (a.den:ℝ),
    fun i k => a.v i k / (a.den:ℝ)⟩

def Data.R (a : Data) : ℝ := a.radius / (a.den:ℝ)

theorem Data.admits {a : Data} (ok : a.ok) : Admits a.input a.R := by
  simp only [Data.ok,decide_eq_true_eq,Int.natCast_natAbs] at ok
  obtain ⟨d,r,m,s,g,v⟩ := ok
  have hd : 0 < (a.den:ℝ) := by exact_mod_cast d
  unfold R input
  constructor
  · exact div_pos (by exact_mod_cast r) hd
  · intro i; exact div_pos (by exact_mod_cast m i) hd
  · simp only [Fin.sum_univ_three,← add_div]
    field_simp
    have b : 64*((a.m 0:ℝ)+a.m 1+a.m 2)*a.den^2 < a.radius^3 := by exact_mod_cast s
    linarith
  · intro i j ij
    obtain ⟨k,hk⟩ := g i j ij
    refine ⟨k,?_⟩
    rw [← sub_div,abs_div,abs_of_pos hd,div_lt_div_iff_of_pos_right hd]
    exact_mod_cast hk
  · intro i k
    rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos hd]
    have b : 100*|(a.v i k:ℝ)-5*a.p i k| < a.radius := by exact_mod_cast v i k
    field_simp
    linarith

namespace Plan
variable (q : Plan) {t : ℝ}

structure Valid : Prop where
  admission : q.data.ok
  gpos : 0 < q.g
  npos : 0 < q.N
  tube : ∀ i k, 80*mass (add (q.body i k).pos (C (-q.start i k))) ≤ 10*q.g*q.data.radius
  pairs : ∀ i j, i ≠ j → 0 ≤ low (q.weight i j) ∧ q.N*mass (q.pair i j) ≤ q.Q^8
  forces : ∀ i k, q.N*mass (q.defect i k) ≤ q.Q^3

theorem inspected (ok : q.inspect) : q.Valid := by
  simp only [inspect,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨a,g,n,b,c,d⟩ := ok
  exact ⟨a,g,n,b,c,d⟩

def pos (t : ℝ) : Triple := fun i k => run (q.body i k).pos t/q.Q
def x (t : ℝ) : Triple := fun i k => U t*run (q.body i k).pos t/q.Q
def v (t : ℝ) : Triple := fun i k => 5*run (q.body i k).vel t/q.Q
def f (t : ℝ) : Triple := fun i k => run (q.body i k).acc t/q.Q

namespace Valid
variable {q} (h : q.Valid)
include h

theorem den : 0 < (q.data.den:ℝ) := by
  have b := h.admission
  simp only [Data.ok,decide_eq_true_eq] at b
  exact_mod_cast b.1

theorem G : 0 < (q.g:ℝ) := by exact_mod_cast h.gpos
theorem denom : 0 < (q.Q:ℝ) := by
  have := h.den
  have := h.G
  unfold Q
  push_cast
  positivity

theorem Npos : 0 < (q.N:ℝ) := by exact_mod_cast h.npos

theorem ratio (n : ℤ) : (↑(10*q.g*n:ℤ):ℝ)/q.Q = (n:ℝ)/q.data.den := by
  have := h.G
  unfold Q
  push_cast
  field_simp

theorem near (ht : 0 ≤ t) : ‖lift (q.pos t)-lift q.data.input.p‖ ≤ q.data.R/80 := by
  have hr := (Data.admits h.admission).radius
  have hq := h.denom
  apply lift_bound (by positivity)
  intro i k
  have u := bound (add (q.body i k).pos (C (-q.start i k))) _ _ (box ht).1 (box ht).2
  have b : 80*|run (q.body i k).pos t-q.start i k| ≤ (↑(10*q.g*q.data.radius:ℤ):ℝ) := by
    have m : 80*(mass (add (q.body i k).pos (C (-q.start i k))):ℝ) ≤
        (↑(10*q.g*q.data.radius:ℤ):ℝ) := by exact_mod_cast h.tube i k
    rw [ev_add,ev_C,Int.cast_neg,← sub_eq_add_neg] at u
    unfold run; linarith
  change |run (q.body i k).pos t/q.Q - (q.data.p i k:ℝ)/q.data.den| ≤
    (q.data.radius:ℝ)/q.data.den/80
  rw [← h.ratio,← h.ratio q.data.radius,← sub_div,abs_div,abs_of_pos hq]
  unfold start at b
  field_simp
  linarith

theorem launch : q.x 0 = q.data.input.p ∧ q.v 0 = q.data.input.v := by
  have g := h.G
  have d := h.den
  constructor <;> funext i k
  · simp only [x,body,run,ev_add,ev_lift,eval,Cells.val]
    norm_num [U,L,H,ev_init,Data.input,Q]
    field_simp
    ring
  · let p := q.tail i k
    let a := 5*q.g*q.data.p i k - init p
    let b := q.g*q.data.v i k - a - init (D p)
    change 5*run (add (C (2*a)) (liftH (add (C b) (D p)))) 0/q.Q = _
    simp only [run,ev_add,ev_lift,ev_C]
    norm_num [U,L,H,ev_init,Data.input,Q,b,a]
    field_simp
    ring

omit h in
theorem derivatives (q : Plan) (ht : 0 ≤ t) (i k : Body) :
    HasDerivAt (fun s => q.x s i k) (q.v t i k) t ∧
    HasDerivAt (fun s => q.v s i k) (q.f t i k/U t^2) t := by
  let p := q.tail i k
  let a := 5*q.g*q.data.p i k - init p
  let b := q.g*q.data.v i k - a - init (D p)
  let w := add (C b) (D p)
  have u := Power.up ht
  have X (s : ℝ) (hs : U s ≠ 0) : q.x s i k =
      (U s*↑(2*a:ℤ)+2*Real.log (U s)*b+2*run p s)/q.Q := by
    change U s*run (add [[2*a,b]] (liftH p)) s/q.Q = _
    simp [run,eval,Cells.val,H,L]
    field_simp
  have V (s : ℝ) : q.v s i k = 5*(↑(2*a:ℤ)+(1+H s)*run w s)/q.Q := by
    change 5*run (add (C (2*a)) (liftH w)) s/q.Q = _
    simp [run]
  constructor
  · rw [V]
    apply HasDerivAt.congr_of_eventuallyEq _ ((du.continuousAt.eventually_ne u.ne').mono X)
    apply (((du.mul_const (↑(2*a:ℤ):ℝ)).fun_add (((du.log u.ne').const_mul 2).mul_const (b:ℝ))
      |>.fun_add ((drun p ht).const_mul 2) |>.div_const (q.Q:ℝ))).congr_deriv
    simp only [w,run,ev_add,ev_C,H]
    field_simp
    ring
  · rw [show (fun s => q.v s i k) = _ from funext V]
    apply ((((((dH ht).const_add 1).fun_mul (drun w ht)).const_add (↑(2*a:ℤ):ℝ)).const_mul 5)
      |>.div_const (q.Q:ℝ)).congr_deriv
    change _ = run (scale 50 (add (D w) (scale (-1) w))) t/q.Q/U t^2
    simp only [run,ev_add,ev_scale,Int.cast_ofNat,Int.cast_neg,Int.cast_one,H]
    field_simp
    ring

end Valid
end Plan
end ThreeBody.Spatial.Cert
