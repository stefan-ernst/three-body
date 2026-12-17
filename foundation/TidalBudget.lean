module

public import LaunchClock
public import ThreeBody.SpatialTidalEscape
public import ThreeBody.SpatialKeplerRates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite, launch-computable tidal budget in normalized units.
The work integral is bounded once, not multiplied by the horizon twice. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.Survivor
open Space Space.Tidal Space.Tidal.Scattering Space.Burrau Real Set
open scoped RealInnerProductSpace
variable {M : Masses} {b : Bounds M} {f : ℝ → Triple3} {t : ℝ}

structure Box (b : Bounds M) : Prop where
  grav : 1 ≤ gm M
  upper : gm M ≤ 2
  out : M.G*M.m₁ ≤ 1
  radius : b.L ≤ 2
  floor : 1/64 ≤ b.minimum
  speed : 1 ≤ b.v

def δ (b : Bounds M) (Q : Triple3) := 1 / b.gap Q ^ 2
def K (M : Masses) (Q V : Triple3) := root (gm M) (pair Q) (pair V)
def P (M : Masses) (Q V : Triple3) := eccS (gm M) (pair Q) (pair V)
def C (M : Masses) (Q V : Triple3) := eccC (gm M) (pair Q) (pair V)
def rate (M : Masses) (Q V : Triple3) := (K M Q V)^3 / gm M

namespace Box
variable (box : Box b)
include box

theorem work : b.work ≤ 4 := by
  have c : b.cap ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    linarith [mul_le_mul box.upper box.radius b.length.le (by norm_num)]
  rw [Bounds.work]
  nlinarith [mul_le_mul box.out c b.cap_pos.le one_pos.le]

theorem state (h : b.Arc f 0 t) :
    BoundState (gm M) (pair (f t)) (pair (deriv f t)) ∧
    1 ≤ K M (f t) (deriv f t) ∧ K M (f t) (deriv f t) ≤ 16 := by
  have g : 1/2 ≤ gm M/b.L := (le_div_iff₀ b.length).mpr (by linarith [box.grav,box.radius])
  have v := h.bound
  unfold specific at v
  have e : 1 ≤ 2*gm M/‖pair (f t)‖ - ‖pair (deriv f t)‖^2 := by
    rw [mul_div_assoc]
    linarith
  have s : BoundState (gm M) (pair (f t)) (pair (deriv f t)) :=
    ⟨gm_pos M,b.lower.trans h.inside.1,by linarith⟩
  have top : 2*gm M/‖pair (f t)‖ ≤ 256 :=
    (div_le_iff₀ s.pos).mpr (by linarith [box.floor,h.inside.1,box.upper])
  refine ⟨s,?_,?_⟩
  · apply le_of_sq_le_sq _ s.positive.le
    rw [s.sq,one_pow]; exact e
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [K,s.sq]
    linarith [sq_nonneg ‖pair (deriv f t)‖]

theorem energy (h : b.Arc f 0 t) :
    |K M (f t) (deriv f t)^2 - K M (f 0) (deriv f 0)^2| ≤ 4*δ b (f 0) := by
  have hw := h.transfer (m:=fun u => specific M (f u) (deriv f u)) b.work_pos.le (by
    intro s hs
    have a := h.restrict hs
    refine ⟨_,Bounds.energy_rate (h.zone s hs) (h.velocity s hs) (h.force s hs),?_⟩
    rw [Real.norm_eq_abs]
    exact (h.zone s hs).work_le a.bound.le)
  rw [Real.norm_eq_abs] at hw
  have d := h.initial.clear
  have tail : b.tail b.work (f 0) ≤ 2*δ b (f 0) := by
    rw [Bounds.tail,δ]
    have := b.pace
    field_simp
    linarith [box.work,box.speed]
  have a := (box.state h).1
  have c := (box.state (h.restrict (left_mem_Icc.mpr h.time))).1
  rw [K,K,a.sq,c.sq,mul_div_assoc,mul_div_assoc]
  unfold specific at hw
  obtain ⟨u,v⟩ := abs_le.mp hw
  apply abs_le.mpr
  constructor <;> linarith [b.cost_nonneg b.work_pos.le (f t)]

theorem frequency (h : b.Arc f 0 t) :
    |rate M (f t) (deriv f t)-rate M (f 0) (deriv f 0)| ≤ 256*δ b (f 0) := by
  let x := K M (f t) (deriv f t)
  let y := K M (f 0) (deriv f 0)
  have hx : 1 ≤ x ∧ x ≤ 16 := (box.state h).2
  have hy : 1 ≤ y ∧ y ≤ 16 := (box.state (h.restrict (left_mem_Icc.mpr h.time))).2
  have u : 0 ≤ x := by linarith
  have v : 0 ≤ y := by linarith
  have d : 0 ≤ δ b (f 0) := by unfold δ; positivity
  have e : |x^2-y^2| ≤ 4*δ b (f 0) := box.energy h
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg u v)] at e
  have k : x^2+x*y+y^2 ≤ 32*(x+y) := by
    nlinarith [mul_le_mul_of_nonneg_right hx.2 u,mul_le_mul_of_nonneg_right hy.2 v,
      mul_le_mul_of_nonneg_right hx.2 v]
  change |x^3/gm M-y^3/gm M| ≤ _
  rw [← sub_div,abs_div,abs_of_pos (gm_pos M),div_le_iff₀ (gm_pos M),
    show x^3-y^3 = (x-y)*(x^2+x*y+y^2) by ring,abs_mul,abs_of_nonneg (by positivity : 0 ≤ x^2+x*y+y^2)]
  linarith only [mul_le_mul_of_nonneg_left k (abs_nonneg (x-y)),e,d,
    mul_le_mul_of_nonneg_left box.grav d]

private theorem force (h : b.Arc f 0 t) (far : 1 ≤ b.gap (f 0)) :
    ‖Bounds.field M (f t)‖ ≤ 4*δ b (f 0) ∧
    |⟪pair (deriv f t),Bounds.field M (f t)⟫| ≤ 4*δ b (f 0) := by
  have a := h.zone t (right_mem_Icc.mpr h.time)
  have g : b.gap (f 0) ≤ b.gap (f t) := by
    linarith [h.growth,mul_nonneg b.pace.le h.time]
  have l : (b.gap (f 0))^2 ≤ b.gap (f t)^3 := by
    rw [pow_succ]
    exact (pow_le_pow_left₀ h.initial.clear.le g 2).trans
      (le_mul_of_one_le_right (sq_nonneg _) (far.trans g))
  have d : 4/b.gap (f t)^3 ≤ 4*δ b (f 0) := by
    rw [δ,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos h.initial.clear 2) l
  refine ⟨a.tide.trans (le_trans ?_ d),(a.work_le h.bound.le).trans
    ((div_le_div_of_nonneg_right box.work (pow_pos a.outer 3).le).trans d)⟩
  apply div_le_div_of_nonneg_right _ (pow_pos a.outer 3).le
  linarith [mul_le_mul box.out (a.small.trans box.radius) (norm_nonneg _) one_pos.le]

theorem drift (h : b.Arc f 0 t) (far : 1 ≤ b.gap (f 0)) :
    let x := pair (f t)
    let y := pair (deriv f t)
    let w := Bounds.field M (f t)
    |driftQ (gm M) x y w| ≤ 256*δ b (f 0) ∧ |driftD (gm M) x y w| ≤ 256*δ b (f 0) := by
  obtain ⟨s,lo,hi⟩ := box.state h
  unfold K at lo hi
  obtain ⟨w,z⟩ := box.force h far
  have r := h.inside.2.le.trans box.radius
  have d : 0 ≤ δ b (f 0) := by unfold δ; positivity
  have dk : |driftK (gm M) (pair (f t)) (pair (deriv f t)) (Bounds.field M (f t))| ≤
      4*δ b (f 0) := by
    rw [driftK,abs_div,abs_neg,abs_of_pos s.positive]
    exact (div_le_self (abs_nonneg _) lo).trans z
  dsimp only
  constructor
  · apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_div,abs_div,abs_of_pos s.positive,abs_of_pos (gm_pos M)]
    have m := (div_le_self (abs_nonneg _) lo).trans dk
    have n := (div_le_self s.positive.le box.grav).trans hi
    have i := (abs_real_inner_le_norm (pair (f t)) (Bounds.field M (f t))).trans
      (mul_le_mul r w (norm_nonneg _) (by norm_num))
    linarith only [d,mul_le_mul m s.frame.bounds.2.2.1 (abs_nonneg _) (by positivity),
      mul_le_mul n i (abs_nonneg _) (by norm_num)]
  · rw [driftD,abs_div,abs_of_pos (gm_pos M)]
    apply (div_le_self (abs_nonneg _) box.grav).trans
    rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos s.positive,abs_norm,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have j := mul_le_mul (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2)) dk
      (abs_nonneg _) (by norm_num)
    linarith only [mul_le_mul j r (norm_nonneg _) (by positivity)]

theorem clock (h : b.Arc f 0 t) (far : 1 ≤ b.gap (f 0)) :
    Clock (fun u => P M (f u) (deriv f u)) (fun u => C M (f u) (deriv f u))
      (rate M (f 0) (deriv f 0)) (δ b (f 0)) t := by
  constructor
  intro u hu
  have a := h.restrict hu
  have s := (box.state a).1
  have v := pair_deriv (f:=f) (h.velocity u hu)
  have g := pair_deriv (f:=deriv f) (h.force u hu)
  rw [Bounds.relative] at g
  have p := eccS_rate (u:=fun r => pair (f r)) (v:=fun r => pair (deriv f r)) s v g
  rw [eccS_identity s] at p
  let x := pair (f u)
  let y := pair (deriv f u)
  let w := Bounds.field M (f u)
  unfold P C
  refine ⟨omega (gm M) x y,freq (gm M) x y,driftQ (gm M) x y w,driftD (gm M) x y w,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact p
  · exact eccC_rate (u:=fun r => pair (f r)) (v:=fun r => pair (deriv f r)) s v g
  · exact (eccS_identity s).symm
  · exact s.frame.bounds.2.2.1
  · exact s.frame.bounds.2.2.2
  · exact (box.drift a far).1
  · exact (box.drift a far).2
  · unfold rate K
    exact box.frequency a

end Box
end ThreeBody.Foundation.Survivor
