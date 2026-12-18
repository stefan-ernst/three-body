module
public import ThreeBody.BlockMachine

/-! TB-70. Uniform polynomial bound on the total serialized length
of all candidates up to and including the answer. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Polynomial BlockCheck

structure Attempt where
  c : Setup
  h : ℕ
  k : ℕ
  p : ℕ
  w : ℕ
  le : Search.Within c k w
  size : p ≤ h

def Short (f : Attempt → ℕ) :=
  ∃ P : ℕ[X], ∀ a, f a ≤ P.eval (a.h+a.w)

namespace Short
variable {f g : Attempt → ℕ}

theorem const (n : ℕ) : Short (fun _ => n) := ⟨C n,by simp⟩
theorem small (h : ∀ a, f a ≤ a.w) : Short f :=
  ⟨X,fun a => by rw [eval_X]; exact (h a).trans (Nat.le_add_left ..)⟩
theorem add (hf : Short f) (hg : Short g) : Short (fun a => f a+g a) := by
  obtain ⟨p,h⟩ := hf
  obtain ⟨q,k⟩ := hg
  exact ⟨p+q,fun a => by rw [eval_add]; exact Nat.add_le_add (h a) (k a)⟩
theorem mul (hf : Short f) (hg : Short g) : Short (fun a => f a*g a) := by
  obtain ⟨p,h⟩ := hf
  obtain ⟨q,k⟩ := hg
  exact ⟨p*q,fun a => by rw [eval_mul]; exact Nat.mul_le_mul (h a) (k a)⟩
theorem pow (hf : Short f) (n : ℕ) : Short (fun a => f a^n) := by
  obtain ⟨p,h⟩ := hf
  exact ⟨p^n,fun a => by rw [eval_pow]; exact Nat.pow_le_pow_left (h a) _⟩

local macro "polynomial" : tactic => `(tactic|
  repeat' first
    | with_reducible assumption
    | with_reducible apply Short.const
    | apply Short.add
    | apply Short.pow
    | apply Short.mul)

theorem dim : Short (fun a => a.c.b) := by
  have d : Short (fun a => a.c.d) := small fun a => a.le.2.2.2.2.1
  have l : Short (fun a => a.c.l) := small fun a => a.le.2.2.2.2.2.2.1
  exact ((d.add (l.mul d)).add (const 1)).pow 21
theorem dummy : Short (fun a => a.c.a) := by
  have u : Short (fun a => a.c.u) := small fun a => a.le.2.1
  have d : Short (fun a => a.c.d) := small fun a => a.le.2.2.2.2.1
  have l : Short (fun a => a.c.l) := small fun a => a.le.2.2.2.2.2.2.1
  have A : Short (fun a => a.c.A) := small fun a => a.le.2.2.2.2.2.1
  have B : Short (fun a => a.c.B) := small fun a => a.le.2.2.2.2.2.2.2.1
  unfold Setup.a Setup.logHeight height overhead
  polynomial
theorem count : Short (fun a => Size.base a.c) := by
  have cap := ((dim.mul dim).add (dummy.mul dim)).add (const 1)
  have u : Short (fun a => a.c.u) := small fun a => a.le.2.1
  exact ((const 9).mul ((((const 16).mul u).add (const 1)).mul
    (((const 2).mul cap).add (const 1)))).add (const 10)
theorem input : Short (fun a => a.h) := ⟨X,fun _ => by rw [eval_X]; exact Nat.le_add_right ..⟩
theorem cells : Short (fun a => a.c.n) := small fun a => a.le.1
theorem depth : Short (fun a => a.c.depth) := small fun a => a.le.2.2.1

theorem entries : Short (fun a => Heights.size a.c a.h) := by
  have n := cells
  have h := input
  have u : Short (fun a => a.c.u) := small fun a => a.le.2.1
  have box : Short (fun a => a.c.box) := small fun a => a.le.2.2.2.1
  have b := dim
  unfold Heights.size Heights.base Setup.level Setup.leafHeight Cell.growth InputBits.seed
    InputBits.squareSize Setup.D
  dsimp only
  polynomial

theorem sequence {u v w : Attempt → ℕ} (n : Short u) (h : Short v) (W : Short w) :
    Short (fun a => sequenceSize (u a) (v a) (w a)) := by
  unfold sequenceSize columnSize
  polynomial

theorem jacobian (w : Short f) : Short (fun a => Size.jacSize (f a)) := by
  unfold Size.jacSize
  polynomial

theorem kernel (w : Short f) : Short (fun a => Size.kernelSize (f a)) := by
  have volume := (w.mul ((const 3).mul ((w.add w).mul (w.add w)))).pow 3
  have adj := (const (2*Nat.factorial 21)).mul ((w.add (const 2)).pow 21)
  exact (const 21).mul (w.mul ((volume.pow 3).mul adj))

theorem arrays : Short (fun a => arraySize a.c.n (Heights.size a.c a.h) (Size.base a.c)) := by
  have h := entries
  have n := cells
  have w := count
  have jac := jacobian w
  have ker := kernel w
  exact ((const 21).mul (sequence n h w)).add
    (((const 21).mul ((const 21).mul (sequence n (((const 6).mul h).add (const 2)) jac))).add
      ((const 21).mul ((const 21).mul (sequence n ((const 58).mul h) ker))))

theorem read {u v w x : Attempt → ℕ} (n : Short u) (h : Short v) (k : Short w)
    (W : Short x) : Short (fun a => Heights.readSize (u a) (v a) (w a) (x a)) := by
  unfold Heights.readSize Fold.bound Fold.cost Fold.count
  polynomial

theorem output : Short (fun a => Heights.outputSize a.c a.h) :=
  read cells entries (((input.add depth).add cells).add (const 1)) count

theorem total : Short (fun a => candidateSize a.c a.h a.k a.p) := by
  have n := cells
  have d := depth
  have a := arrays
  have o := output
  have k : Short (fun a => a.k) := small fun a => a.le.2.2.2.2.2.2.2.2
  have p : Short (fun a => a.p) :=
    ⟨X,fun a => by rw [eval_X]; exact a.size.trans (Nat.le_add_right ..)⟩
  unfold candidateSize
  polynomial
end Short

theorem written (r d : ℕ) :
    ∃ Q : ℕ[X], ∀ (B : ℕ) (q : Query), Uniform.Promised r d B q →
      ∃ j, Uniform.Result q B j ∧ run (query.put q) = some (candidate.put (Search.trial q j)) ∧
        (∑ i ∈ Finset.range (j+1), candidate.len (Search.trial q i)) ≤
          Q.eval (Uniform.inputSize B q) := by
  obtain ⟨P,h⟩ := encoded r d
  obtain ⟨R,le⟩ := Short.total
  refine ⟨P*R.comp (X+P),fun B q a => ?_⟩
  obtain ⟨j,hj,f,out,cost⟩ := h B q a
  refine ⟨j,f,out,?_⟩
  rw [eval_mul,eval_comp,eval_add,eval_X]
  let N := Uniform.inputSize B q
  have bound (i) (hi : i ∈ Finset.range (j+1)) :
      candidate.len (Search.trial q i) ≤ R.eval (N+P.eval N) := by
    have ij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have e := le ⟨(Search.decode i).1,N,(Search.decode i).2,q.p,i,Search.bounded i,
      by unfold N Uniform.inputSize; omega⟩
    exact (cost i ij).trans (e.trans (Engine.monotone R (Nat.add_le_add_left (ij.trans hj.le) N)))
  refine (Finset.sum_le_card_nsmul _ _ _ bound).trans ?_
  rw [Finset.card_range,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hj

end ThreeBody.BlockLearn.Binary
