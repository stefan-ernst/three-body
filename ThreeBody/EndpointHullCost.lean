module

public import ThreeBody.EndpointHullBits

/-! The safe gate is rational and precedes all requests. Charge a
full training run, both directions of answer selection and rejection. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Hull
open BlockArc BlockCheck Storage Signs Polynomial EndpointDomain
open Patterns (Reads gap gapCost select askBit cuts)
open Request (Solver)
open BlockLearn (Bits)

def words := Patterns.messages.comp dataCost +
  (gapCost.comp dataCost + X*X*(cutAtom+8))
def count : ℕ[X] :=
  (2*(X+1)*(X*X+X*X)+1)*(2*(X+1)+X*X) + (18*(2*(2*(2*X+2)+2)+2*(3*X+2))+1)

variable {b k : ℕ} {c : Job b} {q : Query} {s : Bank b}

theorem read_loop (f : Fits c q k) (g : Small c s k)
    (safe : BlockLearn.Cell.Safe q.m (q.T / 2^c.m) c.R) (n : ℕ) :
    Reads (words.eval k) (n*(c.plan.keys.length+b*precision b c.height))
      (fun o => loop c q o n s) := by
  induction n generalizing s with
  | zero => exact .pure _
  | succ n ih =>
    have recd := record_input (data_size f g (z := 0) (fun _ => Bits.zero _))
    have safe' : BlockLearn.Cell.Safe q.m (step q (c.data s 0)) (c.data s 0).R := by
      rw [step,Job.depth]; exact safe
    have room (l) : wire.len (gap q (c.data s 0) l) + b*precision b c.height*extra k ≤
        words.eval k := by
      simp only [words,eval_add,eval_comp,eval_mul,eval_X,eval_ofNat,extra]
      exact (Nat.add_le_add (Patterns.gap_size recd safe' l)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul f.size f.cuts))).trans (Nat.le_add_left ..)
    rw [Nat.succ_mul,Nat.add_comm (n * _),Nat.add_assoc]
    simp only [loop,find]
    refine Reads.seq (fun result o => match result with
      | none => s
      | some l => loop c q o n (replace s l (sample c q o s l)))
      (Patterns.read_find c.plan.keys (gap q (c.data s 0))
        fun l => (Nat.le_add_right ..).trans (room l)) ?_
    rintro (_|l) _
    · exact .pure _
    · obtain ⟨tree,out⟩ := sample_cost f l (room l)
      refine Reads.seq (fun r o => loop c q o n (replace s l r)) tree ?_
      rintro _ ⟨o,rfl⟩
      exact ih (g.update _ (out o))

def trial (c : Job b) (q : Query) (h : ℕ) : Patterns.Attempt :=
  if gate q (c.plan.data [] 0) then fun o => run c q o h else fun _ => none

theorem trial_cost (f : Fits c q k) {h : ℕ} (le : 3*h+2 ≤ k) :
    Reads (words.eval k) (count.eval k) (trial c q h) ∧
    ∀ o d, trial c q h o = some d → recordWire.len d ≤ dataCost.eval k := by
  have sm (o : Solver) : Small c (train c q o) k := (initial f).loop_bound f _ o
  have bound (o u : Solver) :
      Request.checkWire.len (q,c.data (train c q o) (select q (c.data (train c q o) 0) u h)) ≤
        dataCost.eval k :=
    data_size f (sm o) (fun i => (Patterns.select_bits ..).mono le)
  unfold trial
  split
  case isFalse => exact ⟨.pure _,by simp⟩
  rename_i yes
  constructor
  · have safe := ((gate_iff ..).mp yes).2.2
    rw [step,Patterns.depth] at safe
    have work := read_loop f (initial f) safe (c.limit+1)
    have fit : (c.limit+1)*(c.plan.keys.length+b*precision b c.height) +
        (18*cuts h (3*h+2)+1) ≤ count.eval k := by
      rw [c.plan.key_count]
      change (c.limit+1)*(2*(c.m+1)+b*precision b c.height) + _ ≤ _
      simp only [count,cuts,Job.limit,eval_add,eval_mul,eval_X,eval_one,eval_ofNat]
      have := f.depth
      have := f.size
      have := f.height
      have := f.cuts
      have : h ≤ k := by omega
      gcongr
    refine Reads.mono ?_ fit
    have widen : Patterns.messages.eval (dataCost.eval k) ≤ words.eval k := by
      rw [words,eval_add,eval_comp]; exact Nat.le_add_right ..
    have cap : k ≤ dataCost.eval k := by
      rw [dataCost,eval_add,eval_X]; exact Nat.le_add_right ..
    refine Reads.seq (fun s u =>
      let d := c.data s (select q (c.data s 0) u h)
      if askBit u (violation q d) then none else some d) work ?_
    rintro _ ⟨o,rfl⟩
    have recd : Record q (c.data (train c q o) 0) (Patterns.expanded.eval (dataCost.eval k)) :=
      record_input ((data_size f (sm o) (z := 0) (fun _ => Bits.zero _)).trans (by
        rw [Patterns.expanded,eval_add,eval_X]; exact Nat.le_add_right ..))
    refine Reads.seq (fun z u => if askBit u (violation q (c.data (train c q o) z))
      then none else some (c.data (train c q o) z))
      ((Patterns.read_select recd (le.trans cap)).widen widen) ?_
    rintro _ ⟨u,rfl⟩
    have msg := Sized.verification _ _ (bound o u)
    have width : Sized.checkCost.eval (dataCost.eval k) ≤ words.eval k := by
      apply le_trans _ widen
      rw [Patterns.messages,eval_add,Patterns.width,eval_add,eval_comp]
      exact ((BlockLearn.Binary.Engine.monotone _ (by
        rw [Patterns.expanded,eval_add,eval_X]; exact Nat.le_add_right ..)).trans
          (Nat.le_add_left ..)).trans (Nat.le_add_right ..)
    exact (Reads.ask _ (msg.trans width)).map (fun bit => if bit then none else some _)
  · intro o d hit
    simp only [run] at hit
    split at hit
    · contradiction
    obtain rfl := Option.some.inj hit
    have len := bound o o
    rw [Request.checkWire,BlockLearn.Binary.Wire.pair_len] at len
    exact (Nat.le_add_left ..).trans len

end ThreeBody.EndpointDiscovery.Hull
