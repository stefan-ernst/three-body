module

public import ThreeBody.EndpointPatternSize

/-! Uniform decision tree for one finite dictionary, with a cap
on both the number of queries and the largest integer-sign tape. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Patterns
open BlockArc BlockCheck Storage Signs EndpointDomain BlockLearn.Binary Polynomial
open Request (Solver)

inductive Reads (w : ℕ) : {α : Type} → ℕ → (Solver → α) → Prop
  | pure {α : Type} (x : α) {n} : Reads w n (fun _ => x)
  | ask (f : Formula) (fit : wire.len f ≤ w) : Reads w 1 (fun o => askBit o f)
  | seq {α β : Type} {n m} {f : Solver → α} (g : α → Solver → β)
      (first : Reads w n f) (rest : ∀ x ∈ Set.range f, Reads w m (g x)) :
      Reads w (n+m) (fun o => g (f o) o)

variable {α β : Type} {n k w : ℕ} {f : Solver → α}

theorem Reads.map (h : Reads w n f) (g : α → β) : Reads w n (fun o => g (f o)) :=
  Reads.seq (m := 0) (fun x _ => g x) h (fun _ _ => .pure _)

theorem Reads.transcript (h : Reads w n f) {pay : Tape → ℕ} {P : ℕ[X]} (rate : Rate pay P)
    (o : Solver) :
    ∃ xs : List Formula, (xs.map (price pay)).sum ≤ n * Request.allowance P w ∧
      ∀ u, (∀ a ∈ xs, askBit u a = askBit o a) → f u = f o := by
  induction h with
  | pure => exact ⟨[],Nat.zero_le _,fun _ _ => rfl⟩
  | ask a le =>
    refine ⟨[a],?_,fun _ h => h _ (by simp)⟩
    simp only [List.map_singleton,List.sum_singleton,one_mul]
    exact Nat.add_le_add (Nat.add_le_add_right le 1) ((rate _).trans (Engine.monotone _ le))
  | @seq α β n m f g _ _ ih rest =>
    obtain ⟨xs,hx,ex⟩ := ih
    obtain ⟨ys,hy,ey⟩ := rest _ ⟨o,rfl⟩
    refine ⟨xs++ys,by rw [List.map_append,List.sum_append,Nat.add_mul]; exact Nat.add_le_add hx hy,?_⟩
    intro u eq
    dsimp only
    rw [ex u (fun a ha => eq a (List.mem_append_left _ ha))]
    exact ey u fun a ha => eq a (List.mem_append_right _ ha)

private theorem combined (a b : Formula) :
    wire.len (a.both b) ≤ wire.len a + wire.len b + 4 := by
  have h := Sized.both (k := 0) (P := C (wire.len a)) (Q := C (wire.len b))
    (a := a) (b := b) (by simp [Sized]) (by simp [Sized])
  simpa only [Sized,Sized.join,eval_add,eval_C,eval_ofNat] using h

theorem read_row (a b : Slot) (ps : Row) (g : Formula)
    (small : ∀ p ∈ ps, polyWire.len p ≤ k)
    (room : wire.len g + ps.length * (atomBound.eval k + 8) ≤ w) :
    Reads w ps.length (fun o => extract o a b ps g) := by
  induction ps generalizing g with
  | nil => exact .pure []
  | cons p ps ih =>
    let t := ge (pair a b p)
    have sz : Sized k atomBound t := atom_bound (small p (by simp)) _ _
    have neg := sz.neg
    rw [Sized] at sz
    rw [Sized,eval_add,eval_ofNat] at neg
    rw [List.length_cons,Nat.succ_mul] at room
    have yes := combined g t
    have no := combined g t.neg
    have sub := fun p (hp : p ∈ ps) => small p (List.mem_cons_of_mem _ hp)
    simp only [extract,List.length_cons,Nat.add_comm ps.length 1]
    refine Reads.seq (w := w) (m := ps.length) (fun bit o => if bit then p :: extract o a b ps (g.both t)
      else extract o a b ps (g.both t.neg)) (.ask (g.both t) (by omega)) ?_
    rintro (_|_) _
    · exact ih (g.both t.neg) sub (by omega)
    · exact (ih (g.both t) sub (by omega)).map (p :: ·)

theorem read_find (xs : List Key) (g : Key → Formula)
    (small : ∀ x, wire.len (g x) ≤ w) :
    Reads w xs.length (fun o => xs.find? fun x => askBit o (g x)) := by
  induction xs with
  | nil => exact .pure none
  | cons x xs ih =>
    simp only [List.find?_cons,List.length_cons,Nat.add_comm xs.length 1]
    refine Reads.seq (fun bit o => match bit with
      | true => some x
      | false => xs.find? fun y => askBit o (g y))
      (.ask _ (small x)) ?_
    rintro (_|_) _
    · exact ih
    · exact .pure _

def width := gapCost.comp expanded + X*(atomBound+8) + Sized.checkCost.comp expanded

variable {c : Plan} {q : Query} {s : Book}

theorem bounded_book (o : Solver) (n : ℕ) (h : packed c s) :
    packed c (learn c q o n s) ∧ (learn c q o n s).length ≤ s.length+n := by
  induction n generalizing s with
  | zero => exact ⟨h,le_rfl⟩
  | succ n ih =>
    rw [learn]
    split
    · exact ⟨h,Nat.le_add_right ..⟩
    · rw [← Nat.add_assoc,Nat.add_right_comm s.length n 1]
      apply ih
      intro t ht
      rcases List.mem_cons.mp ht with rfl | old
      · exact extract_sub ..
      · exact h _ old

theorem read_learn (h : packed c s) (small : size c q 0 n + s.length ≤ k)
    (safe : BlockLearn.Cell.Safe q.m (q.T / 2^c.m) c.R) :
    Reads (width.eval k) (n*(c.keys.length+c.signs.length)) (fun o => learn c q o n s) := by
  induction n generalizing s with
  | zero => exact .pure _
  | succ n ih =>
    have len : s.length ≤ k := by omega
    have recd := record_input (record_bound h (show size c q 0 (n+1) ≤ k by omega) len)
    have smallStep : BlockLearn.Cell.Safe q.m (step q (c.data s 0)) (c.data s 0).R := by
      rw [step,depth]; exact safe
    have gaps (key : Key) : wire.len (gap q (c.data s 0) key) +
        c.signs.length * (atomBound.eval k + 8) ≤ width.eval k := by
      have cost := gap_size recd smallStep key
      have count := (unpack (w := polyWire) (xs := c.signs)
        (show polyWire.list.len c.signs ≤ k by unfold size at small; omega)).1
      simp only [width,eval_add,eval_mul,eval_X,eval_comp,eval_ofNat]
      exact (Nat.add_le_add cost (Nat.mul_le_mul_right _ count)).trans (Nat.le_add_right ..)
    rw [Nat.succ_mul,Nat.add_comm (n * _),Nat.add_assoc]
    simp only [learn]
    refine Reads.seq (fun result o => match result with
      | none => s
      | some key => learn c q o n ((key,extract o 0 (slot key) c.signs
          (gap q (c.data s 0) key))::s))
      (read_find c.keys (gap q (c.data s 0)) fun key => (Nat.le_add_right ..).trans (gaps key)) ?_
    rintro (_|key) _
    · exact .pure _
    · have signs := unpack (w := polyWire) (xs := c.signs)
        (show polyWire.list.len c.signs ≤ k by unfold size at small; omega)
      refine Reads.seq (fun r o => learn c q o n ((key,r)::s))
        (read_row _ _ _ _ signs.2 (gaps key)) ?_
      rintro _ ⟨o,rfl⟩
      apply ih
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | old
        · exact extract_sub ..
        · exact h _ old
      · rw [List.length_cons]
        unfold size at *
        omega

end ThreeBody.EndpointDiscovery.Patterns
