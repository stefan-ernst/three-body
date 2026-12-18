module

public import ThreeBody.EndpointSaturate
public import ThreeBody.EndpointSignCost

/-! Charge every copy of the expanded tables and every refinement
of a missing-conclusion query, even on an unsuccessful trial. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Patterns
open BlockArc BlockCheck Storage Signs EndpointDomain BlockLearn.Binary Polynomial

def size (c : Plan) (q : Query) (a : Answer) (fuel : ℕ) :=
  query.len q + (Wire.rat.len c.R + (c.order+1 +
    (c.m + polyWire.list.len c.signs + (Wire.rat.indexed physical).len a + fuel)))

def packed (c : Plan) (s : Book) := ∀ t ∈ s, t.2.Sublist c.signs

theorem extract_sub (o a b ps f) : (extract o a b ps f).Sublist ps := by
  induction ps generalizing f with
  | nil => exact .slnil
  | cons p ps ih =>
    rw [extract]
    split
    · exact .cons_cons _ (ih _)
    · exact .cons _ (ih _)

def formBound : ℕ[X] := X+1+X*(X+1+X*X)
def expanded : ℕ[X] := X + ((X+1)+1+(X+1)*(formBound + formBound))

variable {q : Query} {c : Plan} {a : Answer} {s : Book} {n k : ℕ}

theorem record_bound (h : packed c s) (small : size c q a n ≤ k) (len : s.length ≤ k) :
    Request.checkWire.len (q,c.data s a) ≤ expanded.eval k := by
  have signs : polyWire.list.len c.signs ≤ k := by unfold size at small; omega
  have one (key : Key) : formWire.len (rows s key) ≤ formBound.eval k := by
    have many : Many k (Many k (fun p => polyWire.len p ≤ k)) (rows s key) := by
      refine ⟨?_,fun r hr => ?_⟩
      · rw [rows,List.length_map]
        exact (List.length_filter_le ..).trans len
      · have sub : r.Sublist c.signs := h _ ((row_iff ..).mp hr)
        have bounds := unpack signs
        exact ⟨sub.length_le.trans bounds.1,fun p hp => bounds.2 p (sub.subset hp)⟩
    simp only [formBound,eval_add,eval_mul,eval_X,eval_one]
    exact many.len polyWire.list fun _ row => row.len polyWire fun _ hp => hp
  have stages : Many (k+1) (fun t => formWire.len t.1 ≤ formBound.eval k ∧
      formWire.len t.2 ≤ formBound.eval k) (c.data s a).stages := by
    constructor
    · simp only [Plan.data,List.length_map,List.length_range]
      unfold size at small
      omega
    · intro t ht
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
      exact ⟨one _,one _⟩
  have bound := stages.len (formWire.pair formWire) (h := formBound.eval k + formBound.eval k)
    (fun _ h => by rw [Wire.pair_len]; exact Nat.add_le_add h.1 h.2)
  simp only [Request.checkWire,Wire.pair_len,recordWire,Wire.via_len,Wire.unary_len,
    expanded,eval_add,eval_mul,eval_X,eval_one]
  unfold size at small
  unfold listCost at bound
  change query.len q + (Wire.rat.len c.R + (c.order+1 +
    ((formWire.pair formWire).list.len (c.data s a).stages +
      (Wire.rat.indexed physical).len a))) ≤ _
  omega

open Signs.Sized in
def gapCost := join (join branch (join graphCost jetCost) + join branch (join branch branch) +
  pinCost + (join (branch+4) (join branch branch+4) + 4)) (tableCost+4)

open Signs.Sized in
theorem gap_size {d : Data} (r : Record q d k) (safe : BlockLearn.Cell.Safe q.m (step q d) d.R)
    (key : Key) : Sized k gapCost (gap q d key) := by
  unfold gapCost gap
  apply Sized.both
  · unfold need
    split
    · split
      · exact ((Sized.domain r 0 0).both ((Sized.graph 1).both (Sized.jet r safe))).enlarge
          (by simp only [eval_add]; omega)
      · exact ((Sized.domain r _ 0).both ((relation r _ 0 2).both (relation r _ 2 1))).enlarge
          (by simp only [eval_add]; omega)
    · split
      · exact (pinned r).enlarge (by simp only [eval_add]; omega)
      · exact ((Sized.domain r _ 0).neg.both
          ((Sized.domain r _ 1).both (relation r _ 1 0)).neg).neg.enlarge
          (by simp only [eval_add]; omega)
  · apply Sized.neg
    apply form
    unfold field
    split
    · exact (r.stages _).2
    · exact (r.stages _).1

def atomBound := Sized.signCost Sized.deg Sized.height

theorem atom_bound {p : SignPoly} (le : polyWire.len p ≤ k) (a b : Slot) :
    Sized k atomBound (ge (pair a b p)) := by
  apply Sized.sign
  simpa only [Sized.deg,Sized.height,eval_mul,eval_add,eval_one,eval_X,eval_ofNat]
    using pair_short le a b

end ThreeBody.EndpointDiscovery.Patterns
