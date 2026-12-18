module

public import ThreeBody.EndpointMeshBits

/-! TB-108. Retained data through first success, including every
failed trial. A length rejection retains an empty slot. No bound on
the work or temporary space needed to produce a slot. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Mesh
open BlockCheck EndpointDomain Storage BlockLearn.Binary

def retain (q : Query) (i : ℕ) (d : Data) : List Data :=
  if (recordWire.put d).length ≤ limit q i then [d] else []

def logOf (q : Query) (n : ℕ) (candidate : ℕ → Data) :=
  (List.range n).map fun i => retain q i (candidate i)

def history (q : Query) (n : ℕ) (test : Test) := logOf q n (trial test q)

def capped (verify : Data → Bool) (q : Query) (n : ℕ) (test : Test) :=
  (history q n test).flatten.find? verify

theorem history_queries (q : Query) (n : ℕ) :
    Questions (∑ i ∈ Finset.range n, charge i) (history q n) := by
  induction n with
  | zero => exact .pure _
  | succ n ih =>
    unfold history logOf
    simp only [List.range_succ,List.map_append,List.map_singleton,Finset.sum_range_succ]
    exact ih.pair (trial_queries q n) (fun xs x => xs ++ [retain q n x])

theorem log_bits (q : Query) (n : ℕ) (candidate : ℕ → Data) :
    (recordWire.list.list.put (logOf q n candidate)).length ≤
      n+1 + ∑ i ∈ Finset.range n, (limit q i + 2) := by
  rw [← Wire.len,Wire.list_len]
  refine Nat.add_le_add (by simp [logOf]) ?_
  induction n with
  | zero => simp [logOf]
  | succ n ih =>
    simp only [logOf,List.range_succ,List.map_append,List.map_singleton,
      List.sum_append,List.sum_singleton,Finset.sum_range_succ]
    apply Nat.add_le_add ih
    rw [Wire.list_len,retain]
    split
    · simp only [List.length_singleton,List.map_singleton,List.sum_singleton,Wire.len]
      omega
    · simp

theorem history_bits (q : Query) (n : ℕ) (test : Test) :
    (recordWire.list.list.put (history q n test)).length ≤
      n+1 + ∑ i ∈ Finset.range n, (limit q i + 2) :=
  log_bits q n (trial test q)

private theorem earliest {P : ℕ → Prop} (ex : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j < i, ¬ P j := by
  classical
  exact ⟨Nat.find ex,Nat.find_spec ex,fun _ => Nat.find_min ex⟩

theorem log_success (q : Query) (candidate : ℕ → Data)
    (verify : Data → Bool) (checker : ∀ d, verify d = true ↔ Pass q d)
    (hit : ∃ i, (recordWire.put (candidate i)).length ≤ limit q i ∧ Pass q (candidate i)) :
    ∃ i, (logOf q i candidate).flatten.find? verify = none ∧
      (logOf q (i+1) candidate).flatten.find? verify = some (candidate i) ∧
      Pass q (candidate i) ∧
      BlockArc.Correct q.input q.T q.p (fun k => ((candidate i).answer k : ℝ)) := by
  obtain ⟨i,⟨le,pass⟩,miss⟩ := earliest hit
  have empty : (logOf q i candidate).flatten.find? verify = none := by
    apply List.find?_eq_none.mpr
    intro d hd accepted
    obtain ⟨xs,mem,hx⟩ := List.mem_flatten.mp hd
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    unfold retain at hx
    split at hx
    · rename_i size
      obtain rfl := List.mem_singleton.mp hx
      exact miss j (List.mem_range.mp hj) ⟨size,(checker _).mp accepted⟩
    · nomatch hx
  refine ⟨i,empty,?_,pass,sound pass⟩
  have slot : retain q i (candidate i) = [candidate i] := by simp [retain,le]
  unfold logOf at empty ⊢
  rw [List.range_succ,List.map_append,List.flatten_append,List.find?_append,empty]
  simp [slot,(checker _).mpr pass]

theorem capped_success (q : Query) (test : Test) (ok : Exact test)
    (verify : Data → Bool) (checker : ∀ d, verify d = true ↔ Pass q d)
    (ordinary : (q.T:ℝ) ∈ Spatial.Clip.domain q.input) :
    ∃ i, capped verify q i test = none ∧ capped verify q (i+1) test = some (trial test q i) ∧
      Pass q (trial test q i) ∧
      BlockArc.Correct q.input q.T q.p (fun k => ((trial test q i).answer k : ℝ)) :=
  log_success q (trial test q) verify checker (fits ok ordinary)

end ThreeBody.EndpointDiscovery.Mesh
