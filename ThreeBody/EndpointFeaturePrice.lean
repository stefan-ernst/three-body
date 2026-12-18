module

public import ThreeBody.EndpointHullSearch
public import ThreeBody.EndpointSignBits
import Mathlib.Tactic.Linarith

/-! Charge the nested feature bisections, including the accumulating
constraints. Bounds on returned rows hold for arbitrary replies. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Hull
open Signs Storage Polynomial
open Patterns (Reads)
open Request (Solver)
open BlockLearn (Bits)

variable {k n j b w : ℕ} {g : Formula} {p : Poly} {c r : ℚ}

def centerH (k : ℕ) := k*(k+1)
def cutAtom := Sized.signCost Sized.deg (X*(X+1)+Sized.height+1)
def extra (k : ℕ) := cutAtom.eval k + 8

private theorem next {j n : ℕ} (le : j + (n+1) ≤ k)
    (a : Bits (j*(k+1)) c) (d : Bits j r) (unit : |c|+r ≤ 1) (nn : 0 ≤ r) :
    Bits ((j+1)*(k+1)) (c-r/2) ∧ Bits ((j+1)*(k+1)) (c+r/2) ∧ Bits (j+1) (r/2) ∧
    |c-r/2|+r/2 ≤ 1 ∧ |c+r/2|+r/2 ≤ 1 := by
  have half := d.div (show Bits 1 2 from ⟨by decide,by decide⟩)
  rw [Nat.succ_mul]
  have h := abs_le.mp (show |c| ≤ 1-r by linarith)
  refine ⟨(a.sub half).mono (by omega),(a.add half).mono (by omega),half,?_,?_⟩ <;>
    apply le_sub_iff_add_le.mp <;> exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem increment (g : Formula) (a : Bits (centerH k) c)
    (d : Short (Sized.deg.eval k) (Sized.height.eval k) p) :
    let l := ge (MvPolynomial.C c - p)
    wire.len (g.both l) ≤ wire.len g + extra k ∧
    wire.len (g.both l.neg) ≤ wire.len g + extra k := by
  have atom : Sized k cutAtom (ge (MvPolynomial.C c - p)) := by
    apply Sized.sign
    rw [eval_add,eval_one,eval_add,eval_mul,eval_add,eval_X,eval_one]
    exact (Short.const a).sub d
  have h : Sized k (C (wire.len g)) g := by simp [Sized]
  have lo := h.both atom
  have hi := h.both atom.neg
  simp only [Sized,Sized.join,eval_add,eval_C,eval_ofNat] at lo hi
  unfold extra
  exact ⟨by omega,by omega⟩

theorem read_cut (size : Short (Sized.deg.eval k) (Sized.height.eval k) p)
    (le : j+n ≤ k) (a : Bits (j*(k+1)) c) (d : Bits j r)
    (unit : |c|+r ≤ 1) (nn : 0 ≤ r) (room : wire.len g + n*extra k ≤ w) :
    Reads w n (fun o => cut o p n c r g) ∧
    ∀ o, let out := cut o p n c r g
         wire.len out.1 ≤ wire.len g + n*extra k ∧ Bits (centerH k) out.2 ∧ |out.2| ≤ 1 := by
  induction n generalizing j c r g with
  | zero =>
    exact ⟨.pure _,fun _ => ⟨by simp [cut],a.mono (Nat.mul_le_mul_right _ (by omega)),by
      simp only [cut]; linarith⟩⟩
  | succ n ih =>
    obtain ⟨al,ar,half,ul,ur⟩ := next le a d unit nn
    obtain ⟨l,u⟩ := increment g (a.mono (Nat.mul_le_mul_right _ (by omega))) size
    let f := ge (MvPolynomial.C c - p)
    rw [Nat.succ_mul] at room
    obtain ⟨left,bl⟩ := ih (g := g.both f) (by omega) al half ul (by linarith) (by unfold f; omega)
    obtain ⟨right,br⟩ := ih (g := g.both f.neg) (by omega) ar half ur (by linarith) (by unfold f; omega)
    constructor
    · simp only [cut]
      rw [Nat.add_comm n 1]
      refine Reads.seq (w := w) (m := n) (fun bit o => if bit then cut o p n (c-r/2) (r/2) (g.both f)
        else cut o p n (c+r/2) (r/2) (g.both f.neg)) (.ask (g.both f) (by unfold f; omega)) ?_
      rintro (_|_) _
      · exact right
      · exact left
    · intro o
      simp only [cut,Nat.succ_mul]
      split
      · exact ⟨(bl o).1.trans (by unfold f; omega),(bl o).2⟩
      · exact ⟨(br o).1.trans (by unfold f; omega),(br o).2⟩

theorem read_locate {p : Fin b → Poly} (size : ∀ i, Short (Sized.deg.eval k) (Sized.height.eval k) (p i))
    (le : n ≤ k) (is : List (Fin b)) (room : wire.len g + (is.length*n)*extra k ≤ w) :
    Reads w (is.length*n) (fun o => locate o p n is g) ∧
    ∀ o i, Bits (centerH k) ((locate o p n is g).2 i) ∧ |(locate o p n is g).2 i| ≤ 1 := by
  induction is generalizing g with
  | nil => exact ⟨.pure _,fun _ _ => ⟨Bits.zero _,by simp [locate]⟩⟩
  | cons i is ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_mul] at room
    obtain ⟨tree,sz⟩ := read_cut (g := g) (w := w) (size i) (j := 0) (n := n)
      (by omega) (Bits.zero _) (Bits.one _) (by norm_num) zero_le_one (by omega)
    have tail (o : Solver) := ih (g := (cut o (p i) n 0 1 g).1)
      (by have := (sz o).1; omega)
    constructor
    · rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      refine Reads.seq (fun u o => let t := locate o p n is u.1
        (t.1,Function.update t.2 i u.2)) tree ?_
      rintro _ ⟨o,rfl⟩
      exact (tail o).1.map (fun t => (t.1,Function.update t.2 i (cut o (p i) n 0 1 g).2))
    · intro o l
      by_cases e : l = i
      · simpa [locate,e] using (sz o).2
      · simpa [locate,e] using (tail o).2 o l

end ThreeBody.EndpointDiscovery.Hull
