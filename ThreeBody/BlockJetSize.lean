module
public import ThreeBody.BlockJetRun
public import ThreeBody.BlockCounted

/-! TB-70. Intermediate Taylor tables, including those on rejected
trials. The common denominator is used only to prove a size estimate. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Wire Polynomial BlockArc

def Trial.budget (x : Trial.Data) : Attempt :=
  ⟨x.1.1,query.len x.2,x.1.2,x.2.p,_,Trial.within _ _,(Trial.fields _).2⟩

theorem Short.use {f : Attempt → ℕ} (h : Short f) {ι : Type} {s : Scope ι}
    {x : ι → Trial.Data} (a : s.Has Trial.data x) :
    ∃ p : ℕ[X], ∀ i, f (Trial.budget (x i)) ≤ p.eval (s.word i).length := by
  obtain ⟨p,k⟩ := h
  obtain ⟨q,e⟩ := a.cost
  refine ⟨p.comp q,fun i => ?_⟩
  rw [eval_comp]
  refine (k _).trans (Engine.monotone p ?_)
  rw [add_comm]; exact le_trans (le_of_eq (pair_len _ _ (x i)).symm) (e i)

def span (b r : ℕ) := b+1+b*r
theorem Wire.ofFn_bound {α : Type} {w : Wire α} {n b r : ℕ} {f : Fin n → α}
    (size : n ≤ b) (h : ∀ j, w.len (f j) ≤ r) :
    w.list.len (List.ofFn f) ≤ span b r := by
  refine (bound_list w (k := r) ?_).trans ?_
  · intro x hx; obtain ⟨j,rfl⟩ := (List.mem_ofFn' _ _).mp hx; exact h j
  · rw [List.length_ofFn]; exact Nat.add_le_add (Nat.succ_le_succ size) (Nat.mul_le_mul_right _ size)

theorem Short.spanBound {f g : Attempt → ℕ} (a : Short f) (b : Short g) :
    Short (fun i => span (f i) (g i)) := (a.add (Short.const 1)).add (a.mul b)
theorem Short.degree : Short (fun a => a.c.D) :=
  (Short.const 16).mul (Short.small fun i => i.le.2.1)
theorem Short.box : Short (fun a => a.c.box) := Short.small fun i => i.le.2.2.2.1
theorem Short.growth : Short (fun a => Cell.growth (a.h+a.c.box) a.c.D) :=
  (((Short.const 7).mul (Short.input.add box)).add
    ((Short.const 5).mul (degree.add (Short.const 1)))).add (Short.const 10)
theorem Short.rational {f : Attempt → ℕ} (a : Short f) : Short (fun i => 4*f i+7) :=
  ((Short.const 4).mul a).add (Short.const 7)

namespace Jet
def values (x : Trial.Data) (z : Start) :=
  Cell.table x.2.m (x.1.1.step x.2) (x.1.1.clip z)
def prefixAt (x : Trial.Data) (z : Start) (n : ℕ) :=
  List.ofFn fun j : Fin (n+1) => values x z n j.val
def height (a : Attempt) :=
  let c := a.c
  let L := a.h+c.box
  Cell.growth L c.D*c.D+L+(c.D*c.D+c.denBits a.h*(7*c.D+1))
def space (a : Attempt) := span (a.c.D+1) (21*(4*height a+7))

theorem short : Short space := by
  open Short in
    have d := Short.degree
    have den := ((d.add (Short.const 1)).add depth).add (input.mul (Short.const 3))
    have h : Short height := ((growth.mul d).add (input.add box)).add
      ((d.mul d).add (den.mul (((Short.const 7).mul d).add (Short.const 1))))
    exact (d.add (Short.const 1)).spanBound ((Short.const 21).mul h.rational)

theorem small (x : Trial.Data) (z : Start) (dy : x.1.1.Dyadic z) (n : ℕ) (hn : n ≤ x.1.1.D) :
    state.list.len (prefixAt x z n) ≤ space (Trial.budget x) := by
  have m := (Trial.fields x.2).1.mass
  obtain ⟨hm,hs,hz⟩ := Setup.inputs dy m
  have pos := Setup.common_pos x.1.1 x.2
  apply ofFn_bound (Nat.succ_le_succ hn)
  intro j; apply index_bound; intro i; apply rat_bound
  have le := (Nat.le_of_lt_succ j.isLt).trans hn
  have h := Cell.table_grid hm hs hz hn i j.val (Nat.le_of_lt_succ j.isLt)
  have b := h.bits (Nat.mul_pos (Nat.factorial_pos _) (by positivity))
    (Cell.denom_bound (Setup.common_le _ m))
  exact b.mono (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _)
    (Nat.add_le_add (Nat.mul_le_mul le le) (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _))))
end Jet
end ThreeBody.BlockLearn.Binary
