module

public import ThreeBody.EndpointMargins
import Mathlib.Tactic.Linarith

/-! TB-108. R20a from the geometric promise to the generated signed
record. `construct` only needs Boolean real tests. `physical` uses
classical truth to discharge those tests, not a bit-cost theorem. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Grid
open BlockArc BlockCheck EndpointForms PredictionTarget
open BlockLearn (ulp)

variable {b c n : ℕ} {g : Grid b c n} {q : Query} {C W : Carriers} {A : Maps} {L : ℝ}
variable {P : ℕ → Fin (n+1) → Physical → Functional b}

def Width (g : Grid b c n) (A : Maps) (W : Carriers)
    (P : ℕ → Fin (n+1) → Physical → Functional b) :=
  ∀ j ≤ g.m, ∀ i k, Height (P j i k) g.F ∧
    ∀ x ∈ W j, (g.tile i).contains x → |P j i k (g.maps.φ x) - A j x k| ≤ g.τ

namespace Promise
variable (h : g.Promise q C W A L)
include h

theorem learner_spec (width : g.Width A W P) :
    (g.learner q).Spec (g.model A W L P) := by
  have top : g.r 0 ≤ g.r g.m := ((h.margins truth).radii le_rfl).1
  refine ⟨?_,h.nest,?_,h.flow,?_,?_,fun j hj => (h.hit j hj).1,
    fun j hj => (h.hit j hj).2,?_⟩
  · intro x hx
    obtain ⟨reg,room⟩ := h.room _ hx
    change dist _ (A 0 (EndpointForms.cast x)) ≤ g.error L 0
    rw [h.cell _ hx,error,pow_zero,one_mul]
    exact Taylor.accurate _ h.small h.size x reg room
  · intro j hj x hx y dy
    have bound := (h.bounds (Nat.le_of_lt hj)).2.2.1
    have hy := h.middle j hj x hx y (dy.trans bound)
    have mid := h.middle j hj x hx (A j x) (by simpa using h.pos)
    refine ⟨hy,?_⟩
    exact (h.gain j hj y hy _ mid (dy.trans (bound.trans (by linarith [h.pos])))).trans
      (mul_le_mul_of_nonneg_left dy (zero_le_one.trans h.one))
  · intro j hj x hx k
    have inc := g.indexed x (h.cover _ hj _ hx)
    have box (i) : |g.maps.row x i| ≤ 1 := by
      have unit := (h.mapBox _).unit _ inc i
      rw [← Features.row_eq] at unit
      exact_mod_cast unit
    change |P (j+1) (g.index x) k (BlockLearn.realRow (BlockLearn.unitRow (g.maps.row x))) -
      A (j+1) (EndpointForms.cast x) k| ≤ g.τ
    rw [BlockLearn.unitRow_eq _ box,show BlockLearn.realRow (g.maps.row x) =
        g.maps.φ (EndpointForms.cast x) from funext (g.maps.row_eq x)]
    exact (width _ hj _ k).2 _ hx inc
  · intro j hj i k l
    have pos := h.bounds (Nat.le_of_lt hj)
    have hp := pos.1.le.trans pos.2.1
    exact (((width _ hj i k).1.dummy g.bits (0 : Answer) l)).trans
      (le_add_of_nonneg_left (mul_nonneg (by linarith [h.one] : 0 ≤ 1+L) hp))
  · intro j hj
    exact (h.bounds hj).1.le.trans (h.bounds hj).2.1

theorem training {test : Test} (ok : Exact test) (width : g.Width A W P) :
    (g.recipe test).Training C (g.model A W L P) := by
  intro j hj D eligible
  obtain ⟨_,le,small,budget⟩ := h.bounds hj
  have nearby (x) (hx : x ∈ region D) (y) (d : dist y x ≤ g.r 0) : y ∈ W j := by
    rcases eligible with sub | ⟨lt,sub⟩
    · exact h.collar j hj x (sub hx) y d
    · exact h.nest j lt (h.collar _ lt x (sub hx) y d)
  have inside (x) (hx : x ∈ region D) : x ∈ W j := nearby x hx x (by simpa using h.pos)
  constructor
  · intro x hx
    obtain ⟨i,inc⟩ := h.cover j hj x (inside x hx)
    have mem := (g.active_iff ok (.mask D) i).mpr ⟨x,hx,inc⟩
    exact ⟨_,List.mem_map.mpr ⟨i,mem,rfl⟩,((g.tile i).applies_iff x).mpr inc⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    have near (z) (hz : (g.maps.patch test (.mask D) (g.tile i) g.bits (g.F+g.bits)).near
        (region D) g.τ z) : EndpointForms.cast z ∈ W j := by
      obtain ⟨_,x,hx,_,d⟩ := hz
      exact nearby x hx _ (d.trans (le.trans small))
    refine ⟨g.τ,g.maps.selects ok (.mask D) (h.mapBox i) _ _,near,?_,budget⟩
    intro k
    obtain ⟨coeff,fit⟩ := width j hj i k
    exact ⟨P j i k,coeff.dummy g.bits (none : Option Answer),
      fun x hx gx => fit x (inside x hx) (((g.tile i).applies_iff x).mp gx),
      fun z hz => fit _ (near z hz) (((g.tile i).applies_iff _).mp hz.1)⟩

theorem guards {test : Test} (ok : Exact test) :
    (g.recipe test).GuardInputs C A := by
  intro j hj D ps
  let V := Source.band D ps (2*g.radius j)
  change V.points ⊆ g.enlarged C A j → _
  intro sub
  constructor
  · intro x hx
    obtain ⟨i,inc⟩ := h.coverOuter j hj x (sub hx)
    have mem := (g.active_iff ok V i).mpr ⟨x,hx,inc⟩
    exact ⟨_,List.mem_map.mpr ⟨i,mem,rfl⟩,((g.tile i).applies_iff x).mpr inc⟩
  · intro p hp
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hp
    obtain ⟨y,hy,iy⟩ := (g.active_iff ok V i).mp mem
    refine ⟨ulp g.guardBits,g.guards.selects ok V (h.guardBox i) _ _,?_⟩
    intro x bad ix
    have atTile := (g.tile i).applies_iff
    obtain ⟨Q,height,samples,large⟩ :=
      h.separator j hj i ⟨y,sub hy,iy⟩ x bad ((atTile x).mp ix)
    refine ⟨Q,?_,fun z hz iz => samples z (sub hz) ((atTile z).mp iz),?_,large⟩
    · intro l
      have d := height.dummy 0 (none : Option Answer) l
      rw [Nat.add_zero,BlockLearn.ulp,pow_zero,div_one] at d
      exact d
    · exact fun z w iz iw d =>
        height.change (h.guardBox i) ((atTile z).mp iz) ((atTile w).mp iw) d g.fine

theorem widths : ∃ Q, g.Width A W Q := by
  classical
  have all : ∀ j, ∀ i k, ∃ Q : Functional b, j ≤ g.m →
      Height Q g.F ∧ ∀ x ∈ W j, (g.tile i).contains x →
        |Q (g.maps.φ x) - A j x k| ≤ g.τ := by
    intro j i k
    by_cases hj : j ≤ g.m
    · obtain ⟨Q,e⟩ := h.width j hj i k
      exact ⟨Q,fun _ => e⟩
    · exact ⟨0,fun e => (hj e).elim⟩
  choose Q witness using all
  exact ⟨Q,fun j hj i k => witness j i k hj⟩

theorem construct {test : Test} (ok : Exact test) {D : Mask}
    (seeded : region D ⊆ C g.m) (launch : view (EndpointRelation.start q) ∈ region D) :
    EndpointDomain.Pass q (g.record test q D) := by
  obtain ⟨Q,width⟩ := h.widths
  exact Recipe.discover (a := g.recipe test) (p := g.learner q) (M := g.model A W L Q)
    le_rfl (h.margins test) (h.learner_spec width) (h.training ok width) (h.guards ok) seeded launch

theorem single {test : Test} (ok : Exact test) (initial : view (EndpointRelation.start q) ∈ C g.m) :
    EndpointDomain.Pass q (g.record test q (seed (launch q))) := by
  apply h.construct ok
  · intro x hx
    rwa [(seed_iff _ _).mp hx,launch_eq]
  · exact (seed_iff ..).mpr (launch_eq q).symm

/-- No test, fitted polynomial, trajectory or certificate required
as input to this implication. The Boolean tests use classical truth. -/
theorem physical (initial : view (EndpointRelation.start q) ∈ C g.m) :
    let data := g.record truth q (seed (launch q))
    EndpointDomain.Pass q data ∧
      Correct q.input q.T q.p (fun i => (data.answer i : ℝ)) := by
  have ok := h.single truth_exact initial
  exact ⟨ok,EndpointDomain.sound ok⟩

end Promise
end ThreeBody.EndpointDiscovery.Grid
