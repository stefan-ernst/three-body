module
public import ThreeBody.BlockEach

/-! TB-70. Bounded iteration on reachable prefixes. This variant of
`Fast.iterate` only needs a body proof for inputs reached in the loop. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Polynomial Wire
variable {ι α : Type}

theorem Pass.iterate {inWord : ι → Tape} {n : ι → ℕ} (u : ι → ℕ → Tape)
    (init : Pass inWord (fun i => unary.put (n i) ++ u i 0))
    (step : Pass (fun p : Σ i, Fin (n i) => u p.1 p.2.val)
      (fun p => u p.1 (p.2.val+1)))
    (q : ℕ[X]) (size : ∀ i j, j ≤ n i → (u i j).length ≤ q.eval (inWord i).length) :
    Pass inWord (fun i => u i (n i)) := by
  obtain ⟨a,p,h⟩ := init
  obtain ⟨b,r,g⟩ := step
  refine ⟨a.seq (Sink.discard.counted b),p+(1+(6*p+5)+(p*(1+r.comp q)+2))+q,fun i => ?_⟩
  simp only [eval_add,eval_mul,eval_one,eval_ofNat,eval_comp]
  have le : n i ≤ p.eval (inWord i).length := by
    have := (h i).1
    rw [List.length_append,← Wire.len,unary_len] at this; omega
  let M := r.eval (q.eval (inWord i).length)
  have run (j) (hj : j < n i) : Acts b (u i j) (u i (j+1)) M :=
    (g ⟨i,j,hj⟩).2.mono (Engine.monotone r (size i j hj.le))
  have c := Fast.runLoop (u i) M (n i) run
  refine ⟨(size i _ le_rfl).trans (Nat.le_add_left ..),((h i).2.seq c).mono ?_⟩
  have := Nat.mul_le_mul_right (1+M) le
  unfold M at *
  omega

namespace Scope
variable {s : Scope ι} {w : Wire α} {n : ι → ℕ}

theorem Has.cost {x : ι → α} (a : s.Has w x) :
    ∃ p : ℕ[X], ∀ i, w.len (x i) ≤ p.eval (s.word i).length := by
  obtain ⟨_,p,t⟩ := a; exact ⟨p,fun i => (t i).1⟩

def stage (s : Scope ι) (n : ι → ℕ) {w : Wire α} (t : Scan w) (a : ι → ℕ → α) :
    Scope (Σ i, Fin (n i)) :=
  ⟨_,s.wire.pair (unary.pair w),s.scan.pair (Scan.unary.pair t),
    fun p => (s.input p.1,p.2.val,a p.1 p.2.val)⟩

theorem Has.iterate (t : Scan w) (a : ι → ℕ → α) (k : s.Has unary n)
    (base : s.Has w (fun i => a i 0))
    (step : (s.stage n t a).Has w (fun p => a p.1 (p.2.val+1)))
    (q : ℕ[X]) (size : ∀ i j, j ≤ n i → w.len (a i j) ≤ q.eval (s.word i).length) :
    s.Has w (fun i => a i (n i)) := by
  let u (i : ι) (j : ℕ) := (s.wire.pair (unary.pair w)).put (s.input i,j,a i j)
  have init := k.pair (s.start.pair ((s.constant unary 0).pair base))
  have y := (s.stage n t a).start
  have i := y.map (Fast.fst s.scan (Scan.unary.pair t))
  have j := y.map ((Fast.fst Scan.unary t).comp (Fast.snd s.scan (unary.pair w)))
  have b := i.pair ((j.map Fast.succ).pair step)
  obtain ⟨p,h⟩ := k.cost
  have run : s.Has (s.wire.pair (unary.pair w)) (fun i => (s.input i,n i,a i (n i))) := by
    refine Pass.iterate (n := n) u init b (X+(p+q)) ?_
    intro i j e
    rw [eval_add,eval_X,eval_add]
    change (s.wire.pair (unary.pair w)).len _ ≤ _
    rw [pair_len,pair_len,unary_len]
    exact Nat.add_le_add le_rfl (Nat.add_le_add ((Nat.succ_le_succ e).trans
      (by simpa only [unary_len] using h i)) (size i j e))
  exact (run.tail s.scan).tail Scan.unary
end Scope
end ThreeBody.BlockLearn.Binary
