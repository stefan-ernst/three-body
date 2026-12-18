module

public import ThreeBody.EndpointRoundingCost

/-! One bound through the final verifier, also on rejection. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Patterns
open BlockArc BlockCheck Storage Signs EndpointDomain BlockLearn.Binary Polynomial
open Request (Solver)
open BlockLearn (Bits)

open Signs.Sized in
def cutCost : ℕ[X] :=
  let H := X+(0+(4+X))+1
  join pinCost (join branch (signCost 1 (H+0+1) + signCost 1 (0+H+1) + 4))

variable {q : Query} {d : Data} {k b : ℕ}

open Signs.Sized in
theorem cut_size (r : Record q d k) (i : Physical) (high : Bool) {x : ℚ}
    (small : Bits k x) : Sized k cutCost (cut q d i high x) := by
  have ten : Bits 4 10 := ⟨by decide,by decide⟩
  have tol : Bits (0+(4+k)) q.tolerance :=
    (Bits.one 0).div (ten.mul ((Bits.two _).mono r.precision))
  unfold cut cutCost
  apply (pinned r).both
  apply (relation r _ _ _).both
  apply Sized.neg
  split
  · apply Sized.enlarge (P := Sized.signCost 1 (X+(0+(4+X))+1+0+1))
    · apply Sized.sign
      simp only [eval_add,eval_zero,eval_one,eval_X,eval_ofNat]
      exact (Short.const (small.add tol)).sub (Short.var _)
    · rw [eval_add]; exact Nat.le_add_right ..
  · apply Sized.enlarge (P := Sized.signCost 1 (0+(X+(0+(4+X))+1)+1))
    · apply Sized.sign
      simp only [eval_add,eval_zero,eval_one,eval_X,eval_ofNat]
      exact (Short.var _).sub (Short.const (small.sub tol))
    · rw [eval_add]; exact Nat.le_add_left ..

def messages := width + cutCost.comp expanded
def calls (c : Plan) (b fuel : ℕ) :=
  fuel*(2*(c.m+1)+c.signs.length) + (18*cuts b (3*b+2)+1)
def input (c : Plan) (q : Query) (b fuel : ℕ) :=
  size c q 0 fuel + 18*(4*(3*b+2)+7)

theorem select_bits (q : Query) (d : Data) (o : Solver) (b : ℕ) (i : Physical) :
    Bits (3*b+2) (select q d o b i) := by
  apply pick_bits
  simp

theorem read_select (r : Record q d (expanded.eval k)) (le : 3*b+2 ≤ k) :
    Reads (messages.eval k) (18*cuts b (3*b+2)) (select q d · b) := by
  apply Reads.all
  intro i
  apply read_pick (u := 0) (fun o x => askBit o (cut q d i true x))
    (fun o x => askBit o (cut q d i false x))
  · intro x small
    have sz : Bits (expanded.eval k) x := small.mono (le.trans (by
      rw [expanded,eval_add,eval_X]; exact Nat.le_add_right ..))
    have msg (h : Bool) : wire.len (cut q d i h x) ≤ messages.eval k := by
      rw [messages,eval_add,eval_comp]
      exact (cut_size r i h sz).trans (Nat.le_add_left ..)
    exact Reads.seq (fun t o => (t,askBit o (cut q d i false x))) (.ask _ (msg true))
      (fun t _ => (Reads.ask _ (msg false)).map (t,·))
  · simp

theorem solve_cost (c : Plan) (q : Query) (b fuel : ℕ) :
    let k := input c q b fuel
    Reads (messages.eval k) (calls c b fuel) (solve c q b fuel) ∧
    ∀ o, Request.checkWire.len (q,candidate c q o b fuel) ≤ expanded.eval k := by
  intro k
  have init : packed c [] := by simp [packed]
  have le : size c q 0 fuel ≤ k := Nat.le_add_right ..
  have cap : 3*b+2 ≤ k := by unfold k input; omega
  have bound (o u : Solver) :
      let s := tables c q o fuel
      let d := c.data s (select q (c.data s 0) u b)
      Request.checkWire.len (q,d) ≤ expanded.eval k := by
    intro s d
    have a := Wire.index_bound physical (fun i => Wire.rat_bound (select_bits q (c.data s 0) u b i))
    obtain ⟨pack,len⟩ := bounded_book (q := q) o fuel init
    apply record_bound (s := s) (n := fuel) pack
    · unfold k input size
      omega
    · simp only [List.length_nil] at len
      unfold size at le
      exact len.trans (by omega)
  refine ⟨?_,fun o => bound o o⟩
  have widen : width.eval k ≤ messages.eval k := by
    rw [messages,eval_add]; exact Nat.le_add_right ..
  by_cases yes : gate q (c.data [] 0) = true
  · have safe := ((gate_iff ..).mp yes).2.2
    rw [step,depth] at safe
    have first := (read_learn (q := q) (k := k) (n := fuel) init (by simpa) safe).widen widen
    rw [c.key_count] at first
    unfold solve calls
    simp only [yes,↓reduceIte,candidate,tables]
    refine Reads.seq (fun s u =>
      let d := c.data s (select q (c.data s 0) u b)
      if askBit u (violation q d) then none else some d) first ?_
    rintro _ ⟨o,rfl⟩
    let s := tables c q o fuel
    obtain ⟨pack,len⟩ := bounded_book (q := q) o fuel init
    have recd : Record q (c.data s 0) (expanded.eval k) :=
      record_input (record_bound pack le (len.trans (by simp only [List.length_nil]; unfold size at le; omega)))
    refine Reads.seq (fun a u => if askBit u (violation q (c.data s a)) then none
      else some (c.data s a)) (read_select recd cap) ?_
    rintro _ ⟨u,rfl⟩
    have msg : wire.len (violation q (c.data s (select q (c.data s 0) u b))) ≤ messages.eval k := by
      apply le_trans _ widen
      rw [width,eval_add,eval_comp]
      exact (Sized.verification _ _ (bound o u)).trans (Nat.le_add_left ..)
    exact (Reads.ask _ msg).map (fun bit => if bit then none else some _)
  · unfold solve
    simp only [yes]
    exact .pure _

end ThreeBody.EndpointDiscovery.Patterns
