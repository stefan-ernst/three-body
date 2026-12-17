module

public import KeplerJet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A mixed rational time form forces rigidity: no nontrivial rational
function in the phase can be a primitive or exponential over the base. -/
@[expose] public section
noncomputable section
namespace ThreeBody.KeplerForms
open Polynomial IntermediateField Differential
open scoped Differential
variable {E : Type*} [Field E] [Differential E] {F : Subfield E} {z x y : E}

def Closed (F : Subfield E) := ∀ x ∈ F, x′ ∈ F
def Full (F : Subfield E) := ∀ x : E, x′ = 0 → x ∈ F

structure Rate (z a b c : E) : Prop where
  da : a′ = 0
  db : b′ = 0
  dc : c′ = 0
  ha : a ≠ 0
  hb : b ≠ 0
  nz : z ≠ 0
  law : (a*z^2 + b*z + c)*z′ = z^2

def Commutes (F : Subfield E) (z x : E) :=
  ∃ u, Jet F z x u ∧ Jet F z x′ u′

namespace Commutes

theorem fixed (h : Closed F) (hx : x ∈ F) : Commutes F z x :=
  ⟨0,Jet.fixed hx,by rw [map_zero]; exact Jet.fixed (h x hx)⟩

theorem add (hx : Commutes F z x) (hy : Commutes F z y) : Commutes F z (x+y) := by
  obtain ⟨u,p,q⟩ := hx
  obtain ⟨v,r,s⟩ := hy
  exact ⟨_,p.add r,by rw [map_add,map_add]; exact q.add s⟩

theorem mul (hx : Commutes F z x) (hy : Commutes F z y) : Commutes F z (x*y) := by
  obtain ⟨u,p,q⟩ := hx
  obtain ⟨v,r,s⟩ := hy
  refine ⟨_,p.mul r,?_⟩
  simp only [map_add,Derivation.leibniz,smul_eq_mul]
  convert (p.mul s).add (r.mul q) using 1
  ring

theorem inv (hx : Commutes F z x) : Commutes F z x⁻¹ := by
  obtain ⟨u,p,q⟩ := hx
  refine ⟨_,p.inv,?_⟩
  simp only [Derivation.leibniz_inv,smul_eq_mul,map_neg,Derivation.leibniz,pow_two]
  convert ((p.inv.mul p.inv).neg.mul q) using 1; ring

end Commutes

namespace Rate
variable {a b c : E} (h : Rate z a b c)
include h

theorem moving : z′ ≠ 0 := by
  intro eq
  have k := h.law
  rw [eq,mul_zero] at k
  exact pow_ne_zero 2 h.nz k.symm

theorem explicit : z′ = z^2 / (a*z^2+b*z+c) := by
  have ne : a*z^2+b*z+c ≠ 0 := left_ne_zero_of_mul (h.law ▸ pow_ne_zero 2 h.nz)
  exact (eq_div_iff ne).mpr ((mul_comm ..).trans h.law)

theorem commute (fc : Closed F) (full : Full F) (hx : x ∈ F⟮z⟯) : Commutes F z x := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    have j := Jet.self F x
    have k := (((Jet.fixed (full a h.da)).mul (j.mul j)).add
      ((Jet.fixed (full b h.db)).mul j)).add (Jet.fixed (full c h.dc))
    refine ⟨_,j,?_⟩
    rw [h.explicit,pow_two]
    simp only [Derivation.leibniz_div,Derivation.leibniz,map_add,h.da,h.db,h.dc,smul_eq_mul]
    exact (j.mul j).div k
  | algebraMap r => exact Commutes.fixed fc r.property
  | add _ _ _ _ i j => exact i.add j
  | mul _ _ _ _ i j => exact i.mul j
  | inv _ _ i => exact i.inv

variable [CharZero E]

theorem primitive (hz : Transcendental F z) (fc : Closed F) (full : Full F)
    (hx : x ∈ F⟮z⟯) (hd : x′ ∈ F) : x ∈ F := by
  obtain ⟨u,p,q⟩ := h.commute fc full hx
  have fu := full u (q.unique hz (Jet.fixed hd))
  by_cases un : u = 0
  · exact Jet.frozen hz h.moving (un ▸ p)
  -- Remove the rational primitive of a + c/z². The remaining
  -- primitive would have derivative u*b/z with respect to z.
  have j := Jet.self F z
  have m := p.sub ((Jet.fixed fu).mul (((Jet.fixed (full a h.da)).mul j).sub
    ((Jet.fixed (full c h.dc)).div j)))
  have eq : u - (u * (a*z′+z*0-z⁻¹^2*(z*0-c*z′))+(a*z-c/z)*0) = u*b/z*z′ := by
    have := h.nz
    field_simp
    linear_combination -u*h.law
  rw [eq] at m
  obtain ⟨P,Q,n,co,_,e⟩ := Jet.fraction hz m
  let d : F := ⟨u*b,F.mul_mem fu (full b h.db)⟩
  have k : X * wr P Q = C d * Q^2 := by
    apply transcendental_iff_injective.mp hz
    rw [map_mul,aeval_X,map_mul,aeval_C,map_pow]
    change z * _ = u*b * _
    apply mul_right_cancel₀ h.moving
    rw [mul_assoc z,← e]
    have := h.nz
    field_simp
  exact False.elim ((mul_ne_zero un h.hb) (congrArg Subtype.val (residue n co k)))

theorem exponential (hz : Transcendental F z) (fc : Closed F) (full : Full F)
    (hx : x ∈ F⟮z⟯) (hd : x′/x ∈ F) : x ∈ F := by
  by_cases xn : x = 0
  · rw [xn]; exact F.zero_mem
  obtain ⟨u,p,q⟩ := h.commute fc full hx
  have fu : u/x ∈ F := by
    apply full
    rw [Derivation.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    have t := (q.div p).unique hz (Jet.fixed hd)
    rw [mul_comm u x′]
    exact t
  by_cases un : u = 0
  · exact Jet.frozen hz h.moving (un ▸ p)
  obtain ⟨P,Q,n,_,r,e⟩ := Jet.fraction hz p
  have pn : P ≠ 0 := by
    intro eq
    rw [eq,map_zero] at r
    exact n (transcendental_iff.mp hz _ ((mul_eq_zero.mp r).resolve_left xn))
  let A : F := ⟨u/x*a,F.mul_mem fu (full a h.da)⟩
  let B : F := ⟨u/x*b,F.mul_mem fu (full b h.db)⟩
  let C₀ : F := ⟨u/x*c,F.mul_mem fu (full c h.dc)⟩
  have an : A ≠ 0 := fun k => mul_ne_zero (div_ne_zero un xn) h.ha (congrArg Subtype.val k)
  exfalso
  apply no_log (b:=B) (c:=C₀) pn n an
  apply transcendental_iff_injective.mp hz
  simp only [map_mul,map_add,map_pow,aeval_X,aeval_C,← r]
  change z^2 * _ = (u/x*a*z^2+u/x*b*z+u/x*c) * (x*_ * _)
  calc
    _ = (a*z^2+b*z+c) * (aeval z (wr P Q)*z′) := by
      linear_combination -(aeval z (wr P Q))*h.law
    _ = _ := by rw [← e]; field_simp

end Rate
end ThreeBody.KeplerForms
