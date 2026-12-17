module

public import AxialFlight
public import AxialEnergy
public import AxialCrossing
public import AxialForecast
public import AxialRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-52: a direct distance forecast for a confined spatial family.
The all-time claims about shape are independent of forecast accuracy. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Foundation.Axial
open Space Space.Tidal Space.Burrau Set

variable {b : ℝ} {f : ℝ → Triple3} {r v z w d : ℝ → ℝ}

theorem Reduced.reverse (h : Reduced b r v z w d) :
    Reduced b (fun t => r (-t)) (fun t => -v (-t)) (fun t => -z (-t))
      (fun t => w (-t)) (fun t => d (-t)) := by
  refine ⟨by simp [h.r0],by simp [h.v0],by simp [h.z0],by simp [h.w0],
    fun t => h.pos _,fun t => h.side _,fun t => by simp [h.sq],?_,?_,?_,?_⟩
  · intro t; convert! (h.hr (-t)).comp t (hasDerivAt_id' t).neg using 1; ring
  · intro t; convert! ((h.hz (-t)).comp t (hasDerivAt_id' t).neg).neg using 1; ring
  · intro t; convert! ((h.hv (-t)).comp t (hasDerivAt_id' t).neg).neg using 1; ring
  · intro t; convert! (h.hw (-t)).comp t (hasDerivAt_id' t).neg using 1; ring

theorem Reduced.direct (h : Reduced b r v z w d) (hb : 0 < b) (small : b ≤ 1/256)
    {t : ℝ} (short : |t| * b^2 ≤ 1/65536) :
    |d t-prediction b t| ≤ 512*(1+|t|)*b^4 := by
  have forward {R V Z W D : ℝ → ℝ} (a : Reduced b R V Z W D) :
      |D (|t|) - prediction b (|t|)| ≤ 512*(1+|t|)*b^4 := by
    have hz (s) := (a.bounds hb small s).2.2.2.1
    have hw (s) := (a.bounds hb small s).2.2.2.2
    exact a.forecast hb small hz hw (fun s hr => raw hb small hr (hz s) (a.side s) (a.sq s))
      (abs_nonneg _) short
  rcases le_total 0 t with ht | ht
  · simpa only [abs_of_nonneg ht] using forward h
  · simpa only [abs_of_nonpos ht,neg_neg,prediction,mul_neg,Real.cos_neg] using forward h.reverse

/-- All three separations stay in a compact interval away from zero. -/
def Confined (P : Triple3) :=
  9/10 ≤ radius P ∧ radius P ≤ distance P ∧ distance P ≤ 11/10 ∧
  ‖P.2.1-P.1‖ = distance P

/-- A collinear and a noncollinear shape occur beyond every positive date.
In this family the two equal sides equal the half-base exactly at a crossing. -/
def Changing (f : ℝ → Triple3) :=
  ∀ T ≥ 0, ∃ s u, T ≤ s ∧ T ≤ u ∧ distance (f s) = radius (f s) ∧
    radius (f u) < distance (f u)

theorem predict (hb : 0 < b) (small : b ≤ 1/256) :
    ∃ f, MaximalFlight masses sites (launch b) univ f ∧
      (∀ t, Sundman.ordinary (f t) ∧ Confined (f t)) ∧ Changing f ∧
      ∀ t, |t| * b^2 ≤ 1/65536 →
        |distance (f t)-prediction b t| ≤ 512*(1+|t|)*b^4 := by
  obtain ⟨f,H⟩ := global b
  have a := reduced H
  have bounds := a.bounds hb small
  refine ⟨f,H,?_,?_,fun t ht => a.direct hb small ht⟩
  · intro t
    obtain ⟨lo,rd,hi,_⟩ := bounds t
    exact ⟨safe H t,lo,rd,hi,Isosceles.equal_distances (Isosceles.symmetric_flight H rfl
      (sym b).1 (sym b).2 (mem_univ t))⟩
  · intro T hT
    obtain ⟨s,u,hs,hu,zero,ne⟩ := a.persistence
      (fun t => ⟨(bounds t).1.trans (bounds t).2.1,(bounds t).2.2.1⟩) hb T hT
    refine ⟨s,u,hs,hu,(sq_eq_sq₀ (a.side s).le (a.pos s).le).mp ?_,?_⟩
    · rw [a.sq,zero]; ring
    · exact lt_of_not_ge (fun h => by
        have e := pow_le_pow_left₀ (a.side u).le h 2
        linarith [a.sq u,sq_pos_of_ne_zero ne])

end ThreeBody.Foundation.Axial
