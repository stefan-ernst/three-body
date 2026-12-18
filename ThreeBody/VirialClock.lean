module

public import ThreeBody.LaunchVariation
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-98. Complete a transverse metric by an exact Newtonian clock.
Positions and velocities are in the freely moving centre frame. -/
@[expose] public noncomputable section
namespace ThreeBody.VirialClock
open LaunchVariation Set
variable {m : Body → ℝ} {I : Set ℝ} {x v u w : Path 3} {s t : ℝ}

def potential (m : Body → ℝ) (p : Triple) :=
  binding m p 0 1 + binding m p 0 2 + binding m p 1 2

theorem force (p : Triple) (apart : ∀ i j, i ≠ j → 0 < separation (p i) (p j)) :
    pair m p (accel m p) = -potential m p := by
  let term (i j : Body) :=
    if i = j then (0:ℝ) else
      ∑ k, m i * (p i k * (m j * (p j k-p i k) / separation (p i) (p j)^3))
  have split : pair m p (accel m p) = ∑ i, ∑ j, term i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [dot,accel,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j <;> simp [term,h]
  have edge (i j : Body) (ne : i ≠ j) : term i j + term j i = -binding m p i j := by
    have hp := apart i j ne
    have eq := length_sq (p j - p i)
    rw [edge_length] at eq
    calc
      _ = -(m i * m j) * dot (p j - p i) (p j - p i) / separation (p i) (p j)^3 := by
        simp [term,ne,Ne.symm ne,dot,Fin.sum_univ_three]
        rw [separation_symm (p j) (p i)]
        ring
      _ = _ := by rw [← eq,binding]; field_simp
  rw [split,potential]
  simp only [Fin.sum_univ_three]
  have diag (i) : term i i = 0 := by simp [term]
  linarith only [edge 0 1 (by decide),edge 0 2 (by decide),edge 1 2 (by decide),
    diag 0,diag 1,diag 2]

theorem virial (a : Solves m I x v) (ht : t ∈ I) :
    HasDerivAt (fun r => pair m (x r) (v r))
      (2*energy m (x t) (v t) + potential m (x t)) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i r => m i * dot (x r i) (v r i))
    (A' := fun i => m i * (dot (v t i) (v t i) + dot (x t i) (accel m (x t) i)))
    (fun i _ => (dot_deriv (p := fun r => x r i) (q := fun r => v r i)
      (a.velocity t ht i) (a.gravity t ht i)).const_mul _)
  apply h.congr_deriv
  simp only [mul_add,Finset.sum_add_distrib]
  change _ + pair m (x t) (accel m (x t)) = _
  rw [force _ (a.apart t ht)]
  simp only [energy,potential,Fin.sum_univ_three]
  ring

/-- On a compact invariant carrier take a maximum of the dilation
moment and use the ordinary local orbit there. -/
theorem negative (a : Solves m I x v) (ht : t ∈ I)
    (top : IsLocalMax (fun r => pair m (x r) (v r)) t) :
    energy m (x t) (v t) < 0 := by
  have eq := top.hasDerivAt_eq_zero (virial a ht)
  have pos (i j) (ne : i ≠ j) : 0 < binding m (x t) i j :=
    mul_pos (mul_pos (a.positive _) (a.positive _)) (inv_pos.mpr (a.apart _ ht _ _ ne))
  unfold potential at eq
  linarith [pos 0 1 (by decide),pos 0 2 (by decide),pos 1 2 (by decide)]

def beta (m : Body → ℝ) (p v u w : Triple) := pair m v u - 2*deltaD m p v u w

theorem speed (a : Solves m I x v) (ht : t ∈ I) :
    beta m (x t) (v t) (v t) (accel m (x t)) = -2*energy m (x t) (v t) := by
  rw [beta,deltaD,force _ (a.apart t ht)]
  simp only [energy,potential,pair,Fin.sum_univ_three]
  ring

theorem invariant (a : Solves m I x v) (b : Tangent m I x u w)
    (ho : IsOpen I) (hc : IsPreconnected I) (hs : s ∈ I) (ht : t ∈ I)
    (fixed : deltaE m (x s) (v s) (u s) (w s) = 0) :
    beta m (x t) (v t) (u t) (w t) = beta m (x s) (v s) (u s) (w s) := by
  have e := endpoint a b ho hc hs ht
  rw [fixed] at e
  unfold beta
  linarith

/-- The longitudinal square adds no one-step defect at fixed energy. -/
theorem complete (a : Solves m I x v) (b : Tangent m I x u w)
    (ho : IsOpen I) (hc : IsPreconnected I) (hs : s ∈ I) (ht : t ∈ I)
    (fixed : deltaE m (x s) (v s) (u s) (w s) = 0)
    (q : ℝ → ℝ) (E : ℝ) :
    (q t + (beta m (x t) (v t) (u t) (w t) / (-2*E))^2) -
      (q s + (beta m (x s) (v s) (u s) (w s) / (-2*E))^2) = q t - q s := by
  rw [invariant a b ho hc hs ht fixed]
  ring

end ThreeBody.VirialClock
