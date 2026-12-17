module

public import CorrectedTideEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Feed a uniform cubic envelope to the launch clock. The scale charges
the larger of instantaneous forcing and accumulated frequency change. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.Survivor.Cubic
open Space Space.Tidal Space.Tidal.Scattering Space.Burrau Real Set
open scoped RealInnerProductSpace
variable {M : Masses} {b : Bounds M} {f : ℝ → Triple3} {t : ℝ}

def scale (b : Bounds M) (Q V : Triple3) :=
  max (1 / b.gap Q^3) ((K M Q V + allowance b Q V)*allowance b Q V/64)

theorem square (box : Box b) (h : b.Arc f 0 t) :
    |K M (f t) (deriv f t)^2 - K M (f 0) (deriv f 0)^2| ≤
      2*allowance b (f 0) (deriv f 0) := by
  have a := (box.state h).1
  have c := (box.state (h.restrict (left_mem_Icc.mpr h.time))).1
  have hw := energy h
  rw [K,K,a.sq,c.sq,mul_div_assoc,mul_div_assoc]
  unfold specific at hw
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hw]

private theorem cube {x y a : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (e : |x^2-y^2| ≤ 2*a) : |x^3-y^3| ≤ 4*(y+a)*a := by
  have ha : 0 ≤ a := by linarith only [(abs_nonneg _).trans e]
  have u := zero_lt_one.trans_le hx
  have v := zero_lt_one.trans_le hy
  rw [sq_sub_sq,abs_mul,abs_of_pos (add_pos u v)] at e
  have h : x ≤ y+a := by
    linarith only [e,le_abs_self (x-y),mul_le_mul_of_nonneg_left
      (show 2 ≤ x+y by linarith) (abs_nonneg (x-y))]
  have k : x^2+x*y+y^2 ≤ 2*(y+a)*(x+y) := by
    nlinarith only [mul_le_mul_of_nonneg_right h (add_pos u v).le,
      mul_nonneg ha (add_pos u v).le,mul_nonneg u.le v.le]
  rw [show x^3-y^3 = (x-y)*(x^2+x*y+y^2) by ring,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ x^2+x*y+y^2)]
  linarith only [mul_le_mul_of_nonneg_left k (abs_nonneg (x-y)),
    mul_le_mul_of_nonneg_left e (show 0 ≤ y+a by positivity)]

theorem frequency (box : Box b) (h : b.Arc f 0 t) :
    |rate M (f t) (deriv f t)-rate M (f 0) (deriv f 0)| ≤
      256*scale b (f 0) (deriv f 0) := by
  have e := cube (box.state h).2.1
    (box.state (h.restrict (left_mem_Icc.mpr h.time))).2.1 (square box h)
  rw [rate,rate,← sub_div,abs_div,abs_of_pos (gm_pos M)]
  apply (div_le_self (abs_nonneg _) box.grav).trans
  unfold scale
  exact e.trans (by apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _)
    (by norm_num : (0:ℝ) ≤ 256)); exact le_of_eq (by ring))

theorem drift (box : Box b) (h : b.Arc f 0 t) :
    let x := pair (f t)
    let y := pair (deriv f t)
    let w := Bounds.field M (f t)
    let d := scale b (f 0) (deriv f 0)
    |driftQ (gm M) x y w| ≤ 256*d ∧ |driftD (gm M) x y w| ≤ 256*d := by
  obtain ⟨s,lo,hi⟩ := box.state h
  unfold K at lo hi
  let d := scale b (f 0) (deriv f 0)
  have z := h.zone t (right_mem_Icc.mpr h.time)
  have r := z.small.trans box.radius
  have small : 1/b.gap (f t)^3 ≤ d :=
    (div_le_div_of_nonneg_left zero_le_one (pow_pos h.initial.clear 3)
      (pow_le_pow_left₀ h.initial.clear.le (gap_le h) 3)).trans (le_max_left ..)
  have hd := (div_pos one_pos (pow_pos z.outer 3)).le.trans small
  have bound {a : ℝ} (ha : a ≤ 4) : a/b.gap (f t)^3 ≤ 4*d := by
    apply le_trans (div_le_div_of_nonneg_right ha (pow_pos z.outer 3).le)
    rw [div_eq_mul_one_div (4:ℝ)]
    exact mul_le_mul_of_nonneg_left small (by norm_num)
  have force := z.tide.trans (bound (by
    linarith only [mul_le_mul box.out r (norm_nonneg _) one_pos.le]))
  have dk : |driftK (gm M) (pair (f t)) (pair (deriv f t)) (Bounds.field M (f t))| ≤
      4*d := by
    rw [driftK,abs_div,abs_neg,abs_of_pos s.positive]
    exact (div_le_self (abs_nonneg _) lo).trans ((z.work_le h.bound.le).trans (bound box.work))
  dsimp only
  constructor
  · apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_div,abs_div,abs_of_pos s.positive,abs_of_pos (gm_pos M)]
    have m := (div_le_self (abs_nonneg _) lo).trans dk
    have n := (div_le_self s.positive.le box.grav).trans hi
    have i := (abs_real_inner_le_norm (pair (f t)) (Bounds.field M (f t))).trans
      (mul_le_mul r force (norm_nonneg _) (by norm_num))
    linarith only [hd,mul_le_mul m s.frame.bounds.2.2.1 (abs_nonneg _) (by positivity),
      mul_le_mul n i (abs_nonneg _) (by norm_num)]
  · rw [driftD,abs_div,abs_of_pos (gm_pos M)]
    apply (div_le_self (abs_nonneg _) box.grav).trans
    rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos s.positive,abs_norm,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    have j := mul_le_mul (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2)) dk
      (abs_nonneg _) (by norm_num)
    linarith only [mul_le_mul j r (norm_nonneg _) (by positivity)]

theorem clock (box : Box b) (h : b.Arc f 0 t) :
    Clock (fun u => P M (f u) (deriv f u)) (fun u => C M (f u) (deriv f u))
      (rate M (f 0) (deriv f 0)) (scale b (f 0) (deriv f 0)) t := by
  constructor
  intro u hu
  have a := h.restrict hu
  have s := (box.state a).1
  have v := pair_deriv (f:=f) (h.velocity u hu)
  have g := pair_deriv (f:=deriv f) (h.force u hu)
  rw [Bounds.relative] at g
  have p := eccS_rate (u:=fun r => pair (f r)) (v:=fun r => pair (deriv f r)) s v g
  rw [eccS_identity s] at p
  obtain ⟨dq,dd⟩ := drift box a
  refine ⟨omega (gm M) (pair (f u)) (pair (deriv f u)),
    freq (gm M) (pair (f u)) (pair (deriv f u)),_,_,p,?_,(eccS_identity s).symm,
    s.frame.bounds.2.2.1,s.frame.bounds.2.2.2,dq,dd,frequency box a⟩
  exact eccC_rate (u:=fun r => pair (f r)) (v:=fun r => pair (deriv f r)) s v g

end ThreeBody.Foundation.Survivor.Cubic
