module
public import ThreeBody.BlockReservoir

/-! TB-70. A common bound for every frame used in a trace. The
initial state length is allowed separately from all midpoint bounds. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Visit
open Wire Cache BlockArc

def middleSize (c : Setup) (M : ℕ) := 21*(4*(c.level M c.n+c.D+1+c.D)+7)
def limit (x : Trial.Data) (L : ℕ) :=
  let c := x.1.1
  let M := query.len x.2
  let b := bookSize c M
  let argLen := c.n+1+(Trial.data.len x+(c.D+1+(L+b)))
  let retLen := savedSize c M+(graphSize c M+b)
  retLen+(retLen+argLen)

namespace Seed
abbrev M (a : Seed) := query.len a.x.2
def send (a : Seed) (n : ℕ) (s : Records a.c n) :=
  arg.put (a.input n (books (c := a.c) n s))
def receive (a : Seed) (i : Coord) (n : ℕ) (s : Records a.c n) :=
  let z := a.plan.run n s a.z
  ret.put (a.answer i n z.1 (books (c := a.c) n z.2))
def calls (a : Seed) (n : ℕ) (s : Records a.c n) :=
  (a.plan.run n s a.z).1.calls
def argLen (a : Seed) (L : ℕ) :=
  a.c.n+1+(Trial.data.len a.x+(a.c.D+1+(L+bookSize a.c a.M)))
def retLen (a : Seed) :=
  savedSize a.c a.M+(graphSize a.c a.M+bookSize a.c a.M)

variable (a : Seed) {n L : ℕ} {s : Records a.c n}
theorem send_bound (hn : n ≤ a.c.n) (h : Fit a.c a.M n s) (le : state.len a.z ≤ L) :
    (a.send n s).length ≤ a.argLen L := by
  unfold send
  rw [← Wire.len]
  simp only [arg,input,pair_len,unary_len]
  exact Nat.add_le_add (Nat.succ_le_succ hn) (Nat.add_le_add le_rfl
    (Nat.add_le_add a.k.isLt (Nat.add_le_add le (bookBound hn h))))

theorem receive_bound (i : Coord) (hn : n ≤ a.c.n) (h : Fit a.c a.M n s) :
    (a.receive i n s).length ≤ a.retLen := by
  obtain ⟨g,t⟩ := Fit.run a n s h
  simp only [receive]
  rw [← Wire.len]
  simp only [ret,answer,pair_len,retLen]
  apply Nat.add_le_add
  · apply index_bound; exact fun j => rationalSize hn (g.1 j)
  exact Nat.add_le_add (graphBound hn g (a.k,i)) (bookBound hn t)

theorem after_bound (hn : n ≤ a.c.n) (h : Fit a.c a.M n s) :
    state.len (a.after (a.plan.run n s a.z).1).z ≤ middleSize a.c a.M := by
  have g := (Fit.run a n s h).1
  apply index_bound; intro i
  simp only [after,Plan.middle,BlockTrain.Net.tabulate_eq]
  have le : a.c.level a.M n ≤ a.c.level a.M a.c.n :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _
  exact rat_bound (((g.1 i).weaken dvd_rfl le).bits (by positivity) le_rfl |>.chopped a.c.D)
end Seed

def work (a : Attempt) := 1+2*(a.c.n*(a.c.b*a.c.b+a.c.a*a.c.b))
theorem workShort : Short work :=
  (Short.const 1).add ((Short.const 2).mul (Short.cells.mul
    ((Short.dim.mul Short.dim).add (Short.dummy.mul Short.dim))))

theorem allShort :
    Short (fun a => middleSize a.c a.h) ∧ Short (fun a => bookSize a.c a.h) ∧
    Short (fun a => savedSize a.c a.h) ∧ Short (fun a => graphSize a.c a.h) := by
  have b := Short.dim
  have u := Short.dummy
  have d := Short.degree
  have n := Short.cells
  have one := Short.const 1
  have two := Short.const 2
  have t := Short.const 21
  have cap := ((b.mul b).add (u.mul b)).add one
  have l := Short.input.add Short.box
  have leaf := (((d.add one).add ((Short.growth.mul d).add l)).add one)
  have level := leaf.add ((b.add (Short.const 3)).mul n)
  have r := (level.add d).rational
  have z := t.mul r
  have row := cap.spanBound r
  have matrix := cap.spanBound row
  have deg : Short (fun a => a.c.deg) := by
    have v : Short (fun a => a.c.d) := Short.small fun i => i.le.2.2.2.2.1
    have w : Short (fun a => a.c.l) := Short.small fun i => i.le.2.2.2.2.2.2.1
    exact v.add (w.mul v)
  have scale := u.add ((((d.add one).add Short.box).mul deg).mul t)
  have det := (b.mul b).add (scale.mul b)
  have dual := b.spanBound (b.spanBound (det.add det).rational)
  have store := dual.add ((b.spanBound z).add ((b.spanBound (cap.add one)).add (cap.add one)))
  exact ⟨t.mul ((((level.add d).add one).add d).rational),n.spanBound store,z,
    row.add (n.spanBound (two.mul (two.mul matrix)))⟩
end ThreeBody.BlockLearn.Binary.Visit
