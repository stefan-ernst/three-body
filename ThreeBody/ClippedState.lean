module
public import ThreeBody.ClippedExistence
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith

/-! Signed, simultaneous readout of all Cartesian positions and velocities.
Only the five natural numbers in `Ticket` are searched for. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Clip
open Escape.Coupling Set

variable {a : Input} {x v y u : Path 3} {t T : ℝ} {p : ℕ}

def Plan.velocity (q : Plan) (a : Input) (t : ℝ) : Triple := fun i k =>
  a.v i k + ((impulseRow a q.w q.d q.n i k).read (degree q.d q.n)
    (Deform.U t) (Deform.S t)).re

theorem Plan.velocity_eq (q : Plan) (a : Input) (ht : 0 ≤ t) :
    q.velocity a t = vel a q.w q.n t := by
  funext i k
  have e := impulse_rep a (degree_weights q.H (width q.H q.N) q.d) q.n i k
  rw [velocity,w,e.good.collect t,e.eq _ ht]
  rfl

def flip (a : Input) : Input := {a with v := -a.v}

structure Arc (a : Input) (x v : Path 3) (T : ℝ) : Prop where
  sol : Solves a.m (uIcc 0 T) x v
  pos : x 0 = a.p
  speed : v 0 = a.v

theorem Arc.reverse (s : Arc a x v T) :
    Arc (flip a) (fun r => x (-r)) (fun r => -v (-r)) (-T) := by
  have mem (r : ℝ) (hr : r ∈ uIcc 0 (-T)) : -r ∈ uIcc 0 T := by
    rw [mem_uIcc] at hr ⊢
    rcases hr with h|h
    · right; constructor <;> linarith [h.1,h.2]
    · left; constructor <;> linarith [h.1,h.2]
  refine ⟨⟨s.sol.positive,fun r hr => s.sol.apart _ (mem r hr),?_,?_⟩,
    by simp [flip,s.pos],by simp [flip,s.speed]⟩
  · intro r hr i k
    simpa [Function.comp_def] using
      (s.sol.velocity _ (mem r hr) i k).comp r (hasDerivAt_id' r).fun_neg
  · intro r hr i k
    simpa [Function.comp_def,flip] using
      ((s.sol.gravity _ (mem r hr) i k).comp r (hasDerivAt_id' r).fun_neg).fun_neg

theorem arc_iff (ht : 0 ≤ T) : Arc a x v T ↔ Flight a x v T := by
  constructor <;> rintro ⟨s,hx,hv⟩ <;> exact ⟨by simpa only [uIcc_of_le ht] using s,hx,hv⟩

theorem Arc.unique (s : Arc a x v T) (f : Arc a y u T) (ht : t ∈ uIcc 0 T) :
    x t = y t ∧ v t = u t := by
  rcases le_total 0 T with h|h
  · rw [uIcc_of_le h] at ht
    exact ((arc_iff h).mp s).unique ((arc_iff h).mp f) ht
  rw [uIcc_of_ge h] at ht
  simpa using ((arc_iff (neg_nonneg.mpr h)).mp s.reverse).unique
    ((arc_iff (neg_nonneg.mpr h)).mp f.reverse) (t:=-t)
    ⟨neg_nonneg.mpr ht.2,neg_le_neg ht.1⟩

theorem Arc.restrict (s : Arc a x v T) (ht : t ∈ uIcc 0 T) : Arc a x v t :=
  ⟨⟨s.sol.positive,fun r hr => s.sol.apart r (uIcc_subset_uIcc_left ht hr),
    fun r hr => s.sol.velocity r (uIcc_subset_uIcc_left ht hr),
    fun r hr => s.sol.gravity r (uIcc_subset_uIcc_left ht hr)⟩,s.pos,s.speed⟩

structure Ticket where
  h : ℕ
  N : ℕ
  d : ℕ
  n : ℕ
  M : ℕ

namespace Ticket
variable (b : Ticket)

def plan : Plan := ⟨b.h,b.N,b.d,b.n⟩

def Forward (a : Input) (T : ℝ) (p : ℕ) :=
  Ready a b.plan.H ∧ Guard a b.plan b.M T ∧ (2*T+1)*b.plan.rate ≤ 1/2^p

def Accept (a : Input) (T : ℝ) (p : ℕ) :=
  if 0 ≤ T then b.Forward a T p else b.Forward (flip a) (-T) p

/-- Use the orientation of the certified interval even at its zero endpoint. -/
def state (a : Input) (T t : ℝ) : Triple × Triple :=
  if 0 ≤ T then (b.plan.formula a t,b.plan.velocity a t)
  else (b.plan.formula (flip a) (-t),-b.plan.velocity (flip a) (-t))

variable {b}

theorem forward_iff (mass : ∀ i, 0 < a.m i) (ht : 0 ≤ T) (p : ℕ) :
    (∃ x v, Arc a x v T) ↔ ∃ b : Ticket, b.Forward a T p := by
  constructor
  · rintro ⟨x,v,s⟩
    obtain ⟨h,⟨H,N,d,n⟩,M,hc,r,g,z⟩ := ((arc_iff ht).mp s).complete_state ht p
    change H = h at hc
    subst H
    exact ⟨⟨h,N,d,n,M⟩,r,g,z⟩
  · rintro ⟨b,_,g,_⟩
    obtain ⟨x,v,f⟩ := g.exists_flight mass
    exact ⟨x,v,(arc_iff ht).mpr f⟩

theorem accepts_iff (mass : ∀ i, 0 < a.m i) (T : ℝ) (p : ℕ) :
    (∃ b : Ticket, b.Accept a T p) ↔ ∃ x v, Arc a x v T := by
  by_cases ht : 0 ≤ T
  · simpa [Accept,ht] using (forward_iff mass ht p).symm
  simp only [Accept,ite_eq_right ht]
  rw [← forward_iff (a:=flip a) mass (neg_nonneg.mpr (le_of_not_ge ht))]
  constructor
  · rintro ⟨x,v,s⟩
    exact ⟨_,_,by simpa [flip] using s.reverse⟩
  · rintro ⟨x,v,s⟩
    exact ⟨_,_,s.reverse⟩

private theorem Forward.bound (h : b.Forward a T p) (s : Arc a x v T)
    (ht : t ∈ Icc 0 T) (i k : Body) :
    2*|x t i k-b.plan.formula a t i k| ≤ 1/2^p ∧
    2*|v t i k-b.plan.velocity a t i k| ≤ 1/2^p := by
  have z := ht.1.trans ht.2
  have r : (T+1)*b.plan.rate ≤ 1/2^p :=
    (mul_le_mul_of_nonneg_right (by linarith : T+1 ≤ 2*T+1)
      (by unfold Plan.rate plan; positivity : 0 ≤ b.plan.rate)).trans h.2.2
  rw [b.plan.velocity_eq a ht.1]
  obtain ⟨e,f⟩ := h.2.1.phase_bound ((arc_iff z).mp s) h.2.1.valid rfl ht i k
  exact ⟨e.trans r,f.trans r⟩

theorem Accept.bound (h : b.Accept a T p) (s : Arc a x v T)
    (ht : t ∈ uIcc 0 T) (i k : Body) :
    2*|x t i k-(b.state a T t).1 i k| ≤ 1/2^p ∧
    2*|v t i k-(b.state a T t).2 i k| ≤ 1/2^p := by
  by_cases z : 0 ≤ T
  · simp only [Accept,state,ite_eq_left z,uIcc_of_le z] at h ht ⊢
    exact h.bound s ht i k
  rw [uIcc_of_ge (le_of_not_ge z)] at ht
  simp only [Accept,state,ite_eq_right z,Pi.neg_apply] at h ⊢
  have w := h.bound s.reverse (t:=-t) ⟨neg_nonneg.mpr ht.2,neg_le_neg ht.1⟩ i k
  simpa only [neg_neg,Pi.neg_apply,sub_eq_add_neg,← neg_add,abs_neg] using w

end Ticket
end ThreeBody.Spatial.Clip
