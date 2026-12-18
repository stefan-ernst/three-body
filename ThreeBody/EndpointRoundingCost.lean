module

public import ThreeBody.EndpointDictionary

/-! Query count and heights for the exact interval selector. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Patterns
open BlockCheck Rounding
open Request (Solver)
open BlockLearn (Bits)

variable {α : Type} {w n b : ℕ}

theorem Reads.mono {f : Solver → α} (h : Reads w n f) {m} (le : n ≤ m) :
    Reads w m f := by
  rw [← Nat.add_sub_of_le le]
  exact Reads.seq (fun x _ => x) h (fun _ _ => .pure _)

theorem Reads.widen {f : Solver → α} (h : Reads w n f) {v} (le : w ≤ v) :
    Reads v n f := by
  induction h with
  | pure => exact .pure _
  | ask a fit => exact .ask a (fit.trans le)
  | seq g _ _ ih rest => exact .seq g ih rest

theorem Reads.all (f : Solver → Answer) (one : ∀ i, Reads w n (fun o => f o i)) :
    Reads w (18*n) f := by
  classical
  have aux (s : Finset BlockArc.Physical) :
      Reads w (s.card*n) (fun o i => if i ∈ s then f o i else 0) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty,↓reduceIte]
      exact .pure _
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
      have eq : (fun (o : Solver) j => if j ∈ insert i s then f o j else 0) =
          fun o j => if j = i then f o i else if j ∈ s then f o j else 0 := by
        funext o j
        by_cases e : j = i <;> simp [e]
      rw [eq]
      exact Reads.seq (fun a o j => if j = i then f o i else a j) ih
        (fun a _ => (one i).map fun x j => if j = i then x else a j)
  simpa [Fintype.card_congr Storage.physical] using aux Finset.univ

private theorem grid_bits {u : ℤ} (le : u.natAbs ≤ 2^(3*b+2)) :
    Bits (3*b+2) (grid b u) := by
  have h : (scale b : ℤ).natAbs ≤ 2^(3*b+2) := by
    rw [Int.natAbs_natCast]
    exact Nat.pow_le_pow_right (by decide) (by omega : 2*b+2 ≤ 3*b+2)
  simpa [grid,Rat.divInt_eq_div] using Bits.reduce le h

private theorem move {u : ℤ} (room : u.natAbs + 2^(n+1) ≤ 2^(3*b+2)) :
    (u+(2:ℤ)^n).natAbs + 2^n ≤ 2^(3*b+2) ∧
    (u-(2:ℤ)^n).natAbs + 2^n ≤ 2^(3*b+2) := by
  have a := Int.natAbs_add_le u ((2:ℤ)^n)
  have z := Int.natAbs_add_le u (-((2:ℤ)^n))
  rw [pow_succ] at room
  simp only [Int.natAbs_neg,Int.natAbs_pow,show (2:ℤ).natAbs = 2 from rfl] at a z
  rw [sub_eq_add_neg]
  omega

private theorem filtered {u : ℤ} {r : ℚ} (mem : r ∈ candidates b u) :
    Bits (3*b+2) r := by
  have h := of_decide_eq_true (List.mem_filter.mp mem).2
  exact (show Bits b r from ⟨h.1,h.2⟩).mono (by omega)

theorem pick_bits (up down : ℚ → Bool) {u : ℤ}
    (room : u.natAbs + 2^n ≤ 2^(3*b+2)) : Bits (3*b+2) (pick up down b n u) := by
  induction n generalizing u with
  | zero =>
    rw [pick]
    cases e : (candidates b u).find? fun x => !(up x || down x) with
    | none => exact Bits.zero _
    | some x => exact filtered (List.mem_of_find?_eq_some e)
  | succ n ih =>
    simp only [pick]
    split
    · exact ih (move room).1
    · split
      · exact ih (move room).2
      · exact grid_bits ((Nat.le_add_right ..).trans room)

variable (up down : Solver → ℚ → Bool)

def pairTest (w b cost : ℕ) := ∀ x, Bits (3*b+2) x →
  Reads w cost (fun o => (up o x,down o x))

variable {cost : ℕ}

theorem test_list (ok : pairTest up down w b cost) (xs : List ℚ)
    (bound : ∀ x ∈ xs, Bits (3*b+2) x) :
    Reads w (cost*xs.length) (fun o => xs.find? fun x => !(up o x || down o x)) := by
  induction xs with
  | nil => exact .pure _
  | cons x xs ih =>
    simp only [List.find?_cons,List.length_cons,Nat.mul_succ,Nat.add_comm _ cost]
    refine Reads.seq (fun t o => match !(t.1 || t.2) with
      | true => some x
      | false => xs.find? fun y => !(up o y || down o y))
      (ok _ (bound x (by simp))) ?_
    intro t _
    split
    · exact .pure _
    · exact ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))

def cuts (b n : ℕ) (cost : ℕ := 2) := cost*(2*(2*b+2)+2)+cost*n

theorem read_pick (ok : pairTest up down w b cost) {u : ℤ}
    (room : u.natAbs + 2^n ≤ 2^(3*b+2)) :
    Reads w (cuts b n cost) (fun o => pick (up o) (down o) b n u) := by
  induction n generalizing u with
  | zero =>
    have le : (candidates b u).length ≤ 2*(2*b+2)+2 := by
      unfold candidates
      exact (List.length_filter_le ..).trans (by simp)
    exact ((test_list up down ok _ (fun _ hx => filtered hx)).map
      (fun x => x.getD 0)).mono (by simpa [cuts] using Nat.mul_le_mul_left cost le)
  | succ n ih =>
    rw [show cuts b (n+1) cost = cost+cuts b n cost by unfold cuts; rw [Nat.mul_succ cost n]; omega]
    simp only [pick]
    refine Reads.seq (fun t o =>
      if t.1 then pick (up o) (down o) b n (u+2^n)
      else if t.2 then pick (up o) (down o) b n (u-2^n)
      else grid b u) (ok _ (grid_bits (u := u) ((Nat.le_add_right ..).trans room))) ?_
    intro t _
    split
    · exact ih (move room).1
    · split
      · exact ih (move room).2
      · exact .pure _

end ThreeBody.EndpointDiscovery.Patterns
