module

public import ThreeBody.PredictionPlane
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-73. The eight mass pairings and two rotations have a common
kernel of dimension eleven in the independent reciprocal lift. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open BlockArc Module

def verticalLift : Vec 3 →ₗ[ℝ] Z where
  toFun := fun p i => Sum.elim (fun _ => 0) p i
  map_add' := by intro p q; funext i; cases i <;> simp
  map_smul' := by intro c p; funext i; cases i <;> simp

theorem verticalLift_zero (p : Vec 3) : Vertical (verticalLift p) := fun _ => rfl

def enlargeSheet (T : Slide →L[ℝ] Z) : Slide × Vec 3 →ₗ[ℝ] Z :=
  T.toLinearMap.coprod verticalLift

def transverseRows (m : Body → ℚ) (T : Slide →L[ℝ] Z) (a b : Z) :
    Slide × ℝ × ℝ →ₗ[ℝ] Module.Dual ℝ Z where
  toFun := fun p => (massForm m (T p.1 + p.2.1 • a + p.2.2 • b)).toLinearMap
  map_add' := by
    intro p q
    ext v
    simp [add_smul]; ring
  map_smul' := by
    intro c p
    ext v
    simp [smul_smul]

variable {T : Slide →L[ℝ] Z} {m : Body → ℚ} {a b : Z}

theorem enlarge_inj (rank : ∀ u, Vertical (T u) → u = 0) :
    Function.Injective (enlargeSheet T) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨u,v⟩ eq
  change T u + verticalLift v = 0 at eq
  have hu : u = 0 := rank u fun i => by
    have h := congrFun eq (.inl i)
    simpa only [Pi.add_apply,Pi.zero_apply,verticalLift_zero v i,add_zero] using h
  rw [hu,map_zero,zero_add] at eq
  exact Prod.ext hu (funext fun e => congrFun eq (.inr e))

theorem transverse_inj (hm : ∀ i, 0 < m i) (rank : ∀ u, Vertical (T u) → u = 0)
    (spin : massForm m a b ≠ 0)
    (ta : ∀ u, massForm m a (T u) = 0) (tb : ∀ u, massForm m b (T u) = 0) :
    Function.Injective (transverseRows m T a b) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨u,c,d⟩ h
  have eq (v : Z) : massForm m (T u + c • a + d • b) v = 0 := LinearMap.congr_fun h v
  have self (v : Z) : massForm m v v = 0 := by linarith [mass_skew m v v]
  have hc : c = 0 := by
    have e := eq b
    simp only [map_add,map_smul,add_apply,smul_apply,
      smul_eq_mul,self,mass_skew m (T u),tb,neg_zero,zero_add,mul_zero,add_zero] at e
    exact (mul_eq_zero.mp e).resolve_right spin
  have hd : d = 0 := by
    have e := eq a
    rw [hc,zero_smul,add_zero,map_add,map_smul,add_apply,smul_apply,
      mass_skew m (T u),ta,mass_skew m b,neg_zero,zero_add] at e
    exact (mul_eq_zero.mp e).resolve_right (neg_ne_zero.mpr spin)
  simp only [hc,hd,zero_smul,add_zero] at eq
  exact Prod.ext (rank u (mass_radical hm eq)) (Prod.ext hc hd)

theorem mass_kernel (hm : ∀ i, 0 < m i) (rank : ∀ u, Vertical (T u) → u = 0)
    (iso : ∀ u v, massForm m (T u) (T v) = 0)
    (spin : massForm m a b ≠ 0)
    (ta : ∀ u, massForm m a (T u) = 0) (tb : ∀ u, massForm m b (T u) = 0)
    (v : Z) (tv : ∀ u, massForm m (T u) v = 0)
    (av : massForm m a v = 0) (bv : massForm m b v = 0) :
    ∃ u, Vertical (v - T u) := by
  let L := transverseRows m T a b
  let F := enlargeSheet T
  have mem (z : Z) (t : ∀ u, massForm m (T u) z = 0)
      (p : massForm m a z = 0) (q : massForm m b z = 0) :
      z ∈ (LinearMap.range L).dualCoannihilator := by
    apply (Submodule.mem_dualCoannihilator z).mpr
    rintro _ ⟨⟨u,c,d⟩,rfl⟩
    change massForm m (T u + c • a + d • b) z = 0
    simp [t,p,q]
  have sub : LinearMap.range F ≤ (LinearMap.range L).dualCoannihilator := by
    rintro _ ⟨⟨u,p⟩,rfl⟩
    change T u + verticalLift p ∈ _
    apply mem <;> simp [ta,tb,iso,mass_vertical m (verticalLift_zero p)]
  have dim := Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.range L)
  have e : LinearMap.range F = (LinearMap.range L).dualCoannihilator := by
    apply Submodule.eq_of_le_of_finrank_eq sub
    have l : Function.Injective L := transverse_inj hm rank spin ta tb
    have f : Function.Injective F := enlarge_inj rank
    rw [LinearMap.finrank_range_of_inj l] at dim
    rw [LinearMap.finrank_range_of_inj f]
    simp [Slide,Vec,Z,Coord,BlockArc.Physical,Body,Module.finrank_prod] at dim ⊢
    omega
  obtain ⟨⟨u,p⟩,eq⟩ := (show v ∈ LinearMap.range F from e.symm ▸ mem v tv av bv)
  change T u + verticalLift p = v at eq
  exact ⟨u,by rw [← eq,add_sub_cancel_left]; exact verticalLift_zero p⟩

end ThreeBody.PredictionTarget
