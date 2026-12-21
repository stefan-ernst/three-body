module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TB-222: a spin chart, the center frequencies, and the joint
answer bound with one unspecified scalar at the last date. -/
@[expose] public noncomputable section
namespace ThreeBody.EulerBatch

-- X = (r,0,z), P = (u,v,w); C = Y × Q.  No division by the
-- altitude of the instantaneous triangle, including at syzygy.
theorem spin {r u v w z a b c : ℝ} (hr : 0 < r) (hc : c < 1) :
    (-z*v+a = 0 ∧ z*u-r*w+b = 0 ∧ r*v+c = 1) ↔
      (v = (1-c)/r ∧ z = a/v ∧ w = (z*u+b)/r) := by
  have pos (e : v = (1-c)/r) : 0 < v := e.symm ▸ div_pos (sub_pos.mpr hc) hr
  constructor
  · rintro ⟨hx,hy,hz⟩
    have e : v = (1-c)/r := (eq_div_iff hr.ne').mpr (by linarith)
    exact ⟨e,(eq_div_iff (pos e).ne').mpr (by linarith),(eq_div_iff hr.ne').mpr (by linarith)⟩
  · rintro ⟨e,hz,hw⟩
    have x := (eq_div_iff (pos e).ne').mp hz
    have y := (eq_div_iff hr.ne').mp hw
    have t := (eq_div_iff hr.ne').mp e
    exact ⟨by linarith,by linarith,by linarith⟩

def planar (L x : ℝ) := (x-1-2*L)*(x-1+L)+4*x

theorem frequencies {g v : ℝ} (hg : 1 < g) (hv : 0 < v)
    (root : planar (g^2) (-v^2) = 0) : g < v ∧ v < g+1 := by
  have low : planar (g^2) (-g^2) < 0 := by
    unfold planar
    nlinarith
  have high : 0 < planar (g^2) (-(g^2+1)) := by
    unfold planar
    nlinarith
  have diff (x : ℝ) :
      planar (g^2) (-x) - planar (g^2) (-v^2) =
        (x-v^2)*(x+v^2+g^2-2) := by unfold planar; ring
  constructor
  · by_contra! bad
    have p := mul_nonneg (show 0 ≤ g^2-v^2 by nlinarith)
      (show 0 ≤ g^2+v^2+g^2-2 by nlinarith)
    linarith [diff (g^2)]
  · by_contra! bad
    have p := mul_nonpos_of_nonpos_of_nonneg (show g^2+1-v^2 ≤ 0 by nlinarith)
      (show 0 ≤ g^2+1+v^2+g^2-2 by nlinarith)
    linarith [diff (g^2+1)]

-- A supported center triple has either three radial entries, or
-- at least two transverse entries. No one of them can sum to the other two.
theorem noSum {g v x y z : ℝ} (hg : 1 < g) (gap : v < g+1)
    (hx : g ≤ x ∧ x ≤ v) (hy : g ≤ y ∧ y ≤ v) (hz : 1 ≤ z ∧ z ≤ v) :
    x+y ≠ z ∧ x+z ≠ y ∧ y+z ≠ x := by
  exact ⟨by linarith,by linarith,by linarith⟩

open Polynomial Finset

variable {ι : Type} [Fintype ι]

/-- Each candidate Boolean row is witnessed by ONE common parameter,
not one per observation. Distinct rows force distinct root intervals. -/
theorem patterns (P : ι → ℝ[X]) (S : Finset (ι → Bool))
    (realized : ∀ b ∈ S, ∃ u : ℝ, ∀ i, if b i then 0 < (P i).eval u
                                       else (P i).eval u < 0) :
    S.card ≤ (∑ i, (P i).natDegree) + 1 := by
  classical
  let R := univ.biUnion fun i => (P i).roots.toFinset
  have size : R.card ≤ ∑ i, (P i).natDegree :=
    card_biUnion_le.trans (sum_le_sum fun i _ =>
      (Multiset.toFinset_card_le _).trans (card_roots' (P i)))
  let rank := fun x : ℝ => (R.filter (· < x)).card
  have sep (x y : ℝ) (xy : x ≤ y) (i : ι)
      (flip : ((P i).eval x < 0 ∧ 0 < (P i).eval y) ∨
        (0 < (P i).eval x ∧ (P i).eval y < 0)) : rank x < rank y := by
    have nz : P i ≠ 0 := by
      intro e
      simp [e] at flip
    obtain ⟨t,ht,zero⟩ : ∃ t ∈ Set.Ioo x y, (P i).eval t = 0 := by
      rcases flip with h|h
      · exact intermediate_value_Ioo xy (P i).continuous.continuousOn h
      · exact intermediate_value_Ioo' xy (P i).continuous.continuousOn ⟨h.2,h.1⟩
    have mem : t ∈ R :=
      mem_biUnion.mpr ⟨i,mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots nz).mpr zero)⟩
    apply card_lt_card
    have sub : R.filter (· < x) ⊆ R.filter (· < y) :=
      monotone_filter_right R (fun _ _ h => lt_of_lt_of_le h xy)
    apply (ssubset_iff_of_subset sub).mpr
    exact ⟨t,mem_filter.mpr ⟨mem,ht.2⟩,fun h => ht.1.not_gt (mem_filter.mp h).2⟩
  choose! u hu using realized
  have inj {b c : ι → Bool} (hb : b ∈ S) (hc : c ∈ S)
      (eq : rank (u b) = rank (u c)) (le : u b ≤ u c) : b = c := by
    funext i
    have x := hu b hb i
    have y := hu c hc i
    by_contra ne
    apply eq.not_lt
    apply sep _ _ le i
    cases eb : b i <;> cases ec : c i <;> simp [eb,ec] at x y ne ⊢
    · exact Or.inl ⟨x,y⟩
    · exact Or.inr ⟨x,y⟩
  suffices S.card ≤ (range (R.card+1)).card by
    rw [card_range] at this
    omega
  apply card_le_card_of_injOn (fun b => rank (u b))
  · intro b _
    exact mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _))
  · intro b hb c hc e
    rcases le_total (u b) (u c) with h|h
    · exact inj hb hc e h
    · exact (inj hc hb e.symm h).symm

end ThreeBody.EulerBatch
