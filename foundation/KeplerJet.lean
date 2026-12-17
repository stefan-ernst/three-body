module

public import KeplerForms
public import Mathlib.FieldTheory.Differential.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Differentiate rational functions of z while freezing the coefficients.
The auxiliary derivative sends z to its actual time derivative. -/
@[expose] public section
noncomputable section
namespace ThreeBody.KeplerForms
open Polynomial IntermediateField Differential
open scoped Differential

variable {E : Type*} [Field E] [Differential E]
variable {F : Subfield E} {z x y u v : E}

def Jet (F : Subfield E) (z x u : E) : Prop :=
  ∃ P Q : F[X], aeval z Q ≠ 0 ∧ x * aeval z Q = aeval z P ∧
    u * aeval z Q + x * (aeval z (derivative Q) * z′) = aeval z (derivative P) * z′

namespace Jet
theorem fixed (h : x ∈ F) : Jet F z x 0 := by
  refine ⟨C ⟨x,h⟩,1,?_⟩
  simp
  rfl

theorem self (F : Subfield E) (z : E) : Jet F z z z′ := by
  exact ⟨X,1,by simp⟩

theorem add (a : Jet F z x u) (b : Jet F z y v) : Jet F z (x+y) (u+v) := by
  obtain ⟨P,Q,q,r,s⟩ := a
  obtain ⟨A,B,b,c,d⟩ := b
  refine ⟨P*B+A*Q,Q*B,by rw [map_mul]; exact mul_ne_zero q b,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,← r,← c]
    ring
  · simp only [map_add,derivative_mul,map_mul,← r,← c]
    linear_combination (aeval z B)*s + (aeval z Q)*d

theorem mul (a : Jet F z x u) (b : Jet F z y v) :
    Jet F z (x*y) (x*v+y*u) := by
  obtain ⟨P,Q,q,r,s⟩ := a
  obtain ⟨A,B,b,c,d⟩ := b
  refine ⟨P*A,Q*B,by rw [map_mul]; exact mul_ne_zero q b,?_,?_⟩
  · rw [map_mul,map_mul,← r,← c]
    ring
  · simp only [derivative_mul,map_add,map_mul,← r,← c]
    linear_combination y*(aeval z B)*s + x*(aeval z Q)*d

theorem inv (a : Jet F z x u) : Jet F z x⁻¹ (-x⁻¹^2*u) := by
  by_cases hx : x = 0
  · simpa [hx] using (fixed (F:=F) (z:=z) (F.zero_mem))
  obtain ⟨P,Q,q,r,s⟩ := a
  refine ⟨Q,P,r ▸ mul_ne_zero hx q,by rw [← r,inv_mul_cancel_left₀ hx],?_⟩
  rw [← r]
  field_simp
  linear_combination -s

theorem neg (a : Jet F z x u) : Jet F z (-x) (-u) := by
  simpa using (fixed (z:=z) (F.neg_mem F.one_mem)).mul a

theorem sub (a : Jet F z x u) (b : Jet F z y v) : Jet F z (x-y) (u-v) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

theorem div (a : Jet F z x u) (b : Jet F z y v) :
    Jet F z (x/y) (y⁻¹^2*(y*u-x*v)) := by
  by_cases hy : y = 0
  · simpa [hy] using (fixed (F:=F) (z:=z) F.zero_mem)
  rw [div_eq_mul_inv,show y⁻¹^2*(y*u-x*v) = x*(-y⁻¹^2*v)+y⁻¹*u by field_simp; ring]
  exact a.mul b.inv

theorem unique (hz : Transcendental F z) (a : Jet F z x u) (b : Jet F z x v) : u = v := by
  obtain ⟨P,Q,q,r,s⟩ := a
  obtain ⟨A,B,b,c,d⟩ := b
  have e : P*B = A*Q := (transcendental_iff_injective.mp hz) (by
    rw [map_mul,map_mul,← r,← c]; ring)
  have h := congrArg (fun p => aeval z (derivative p)) e
  simp only [derivative_mul,map_add,map_mul,← r,← c] at h
  apply mul_right_cancel₀ (mul_ne_zero q b)
  linear_combination (aeval z B)*s - (aeval z Q)*d + z′*h

theorem poly (F : Subfield E) (z : E) (P : F[X]) :
    Jet F z (aeval z P) (aeval z (derivative P)*z′) :=
  ⟨P,1,by simp⟩

theorem fraction (hz : Transcendental F z) (a : Jet F z x u) :
    ∃ P Q : F[X], Q ≠ 0 ∧ IsCoprime P Q ∧ x * aeval z Q = aeval z P ∧
      u * (aeval z Q)^2 = aeval z (wr P Q)*z′ := by
  have hx : x ∈ F⟮z⟯ := by
    obtain ⟨P,Q,q,r,_⟩ := a
    exact (mem_adjoin_simple_iff F x).mpr ⟨P,Q,(eq_div_iff q).mpr r⟩
  let e := RatFunc.algEquivOfTranscendental z hz
  let g := e.symm ⟨x,hx⟩
  have eq := congrArg e g.num_div_denom
  unfold e at eq
  rw [map_div₀,RatFunc.algEquivOfTranscendental_algebraMap,
    RatFunc.algEquivOfTranscendental_algebraMap] at eq
  have eq' : aeval z g.num / aeval z g.denom = x := by
    apply_fun (F⟮z⟯).val at eq
    rw [map_div₀,← aeval_algHom_apply,← aeval_algHom_apply] at eq
    simpa only [g,e,AlgEquiv.apply_symm_apply] using! eq
  have q : aeval z g.denom ≠ 0 := fun h => g.denom_ne_zero (transcendental_iff.mp hz _ h)
  refine ⟨_,_,g.denom_ne_zero,g.isCoprime_num_denom,(eq_div_iff q).mp eq'.symm,?_⟩
  have j := (poly F z g.num).div (poly F z g.denom)
  rw [eq'] at j
  rw [unique hz a j,wr,map_sub,map_mul,map_mul]
  field_simp

theorem frozen [CharZero E] (hz : Transcendental F z) (hn : z′ ≠ 0) (a : Jet F z x 0) : x ∈ F := by
  obtain ⟨P,Q,q,co,r,s⟩ := fraction hz a
  rw [zero_mul] at s
  have h := transcendental_iff.mp hz _ ((mul_eq_zero.mp s.symm).resolve_right hn)
  obtain ⟨p,d⟩ := constant_of_wr q co h
  have ne : aeval z Q ≠ 0 := fun h => q (transcendental_iff.mp hz _ h)
  rw [show x = _ from (eq_div_iff ne).mpr r,eq_C_of_natDegree_eq_zero p,
    eq_C_of_natDegree_eq_zero d,aeval_C,aeval_C]
  exact F.div_mem (P.coeff 0).property (Q.coeff 0).property

end Jet
end ThreeBody.KeplerForms
