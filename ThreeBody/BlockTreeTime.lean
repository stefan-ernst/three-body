module
public import ThreeBody.BlockTraversal

/-! TB-70. Polynomial time for a full adaptive tree from a fresh book,
on all trial parameters. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Visit
open Wire Cache BlockArc Polynomial

namespace Seed
def freshBook (u : Seed) : Records u.c u.c.n := fresh u.c.a u.plan.zero u.c.n
def initial (u : Seed) := u.input u.c.n (books (c := u.c) u.c.n u.freshBook)
def root : Scope Seed := ⟨_,arg,si,initial⟩
def space (u : Seed) := middleSize u.c u.M + state.len u.z
theorem fits (u : Seed) : Fit u.c u.M u.c.n u.freshBook :=
  Fit.init _ _ _ (fun _ => rfl)
theorem ready : Ready root id (fun u => u.c.n)
    (fun u => books (c := u.c) u.c.n u.freshBook) := root.start

theorem frameSize : ∃ q : ℕ[X], ∀ u : Seed, limit u.x u.space ≤ q.eval (root.word u).length := by
  have data := ready.data
  obtain ⟨a,b,c,d⟩ := allShort
  have one := Short.const 1
  have h := ((Short.cells.add one).add ((Short.degree.add one).add (a.add b)))
  obtain ⟨p,hp⟩ := h.use data
  obtain ⟨q,hq⟩ := (c.add (d.add b)).use data
  obtain ⟨t,ht⟩ := data.cost
  obtain ⟨v,hv⟩ := ready.start.cost
  refine ⟨q+(q+(p+t+v)),fun u => ?_⟩
  simp only [eval_add]
  apply Nat.add_le_add (hq u)
  apply Nat.add_le_add (hq u)
  refine le_trans ?_ (Nat.add_le_add (Nat.add_le_add (hp u) (ht u)) (hv u))
  simp only [Trial.budget,id,space,M,Seed.c,add_assoc,add_comm,add_left_comm,le_refl]

theorem execute (r : Coord) :
    Pass root.word (fun u => u.receive r u.c.n u.freshBook) := by
  obtain ⟨a,b,c,p,h⟩ := routines r
  obtain ⟨q,hq⟩ := frameSize
  obtain ⟨w,hw⟩ := workShort.use ready.data
  refine ⟨Flow.program a b c,q+(4+(w*(3*(p.comp q)+20)+2)),fun u => ?_⟩
  simp only [eval_add,eval_mul,eval_ofNat,eval_comp]
  have e := h.walk u u.c.n u.freshBook le_rfl u.fits
    (L := u.space) (Nat.le_add_right ..) (Nat.le_add_left ..)
  have le : u.calls u.c.n u.freshBook ≤ w.eval (root.word u).length :=
    (u.c.calls u.x.2 u.z).trans (hw u)
  constructor
  · refine (u.receive_bound r le_rfl u.fits).trans (le_trans ?_ (Nat.le_add_right ..))
    exact (Nat.le_add_right ..).trans (hq u)
  · refine e.execute.mono (le_trans ?_ (Nat.le_add_left ..))
    exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul le
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Engine.monotone p (hq u))) _)) _) _
end Seed
end ThreeBody.BlockLearn.Binary.Visit
