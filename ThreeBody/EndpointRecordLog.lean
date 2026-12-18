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

def history (q : Query) (n : ℕ) (test : Test) :=
  (List.range n).map fun i => retain q i (trial test q i)

def capped (verify : Data → Bool) (q : Query) (n : ℕ) (test : Test) :=
  (history q n test).flatten.find? verify

theorem history_queries (q : Query) (n : ℕ) :
    Questions (∑ i ∈ Finset.range n, charge i) (history q n) := by
  induction n with
  | zero => exact .pure _
  | succ n ih =>
    unfold history
    simp only [List.range_succ,List.map_append,List.map_singleton,Finset.sum_range_succ]
    exact ih.pair (trial_queries q n) (fun xs x => xs ++ [retain q n x])

theorem history_bits (q : Query) (n : ℕ) (test : Test) :
    (recordWire.list.list.put (history q n test)).length ≤
      n+1 + ∑ i ∈ Finset.range n, (limit q i + 2) := by
  rw [← Wire.len,Wire.list_len]
  refine Nat.add_le_add (by simp [history]) ?_
  induction n with
  | zero => simp [history]
  | succ n ih =>
    simp only [history,List.range_succ,List.map_append,List.map_singleton,
      List.sum_append,List.sum_singleton,Finset.sum_range_succ]
    apply Nat.add_le_add ih
    rw [Wire.list_len,retain]
    split
    · simp only [List.length_singleton,List.map_singleton,List.sum_singleton,Wire.len]
      omega
    · simp

private theorem earliest {P : ℕ → Prop} (ex : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j < i, ¬ P j := by
  classical
  exact ⟨Nat.find ex,Nat.find_spec ex,fun _ => Nat.find_min ex⟩

theorem capped_success (q : Query) (test : Test) (ok : Exact test)
    (verify : Data → Bool) (checker : ∀ d, verify d = true ↔ Pass q d)
    (ordinary : (q.T:ℝ) ∈ Spatial.Clip.domain q.input) :
    ∃ i, capped verify q i test = none ∧ capped verify q (i+1) test = some (trial test q i) ∧
      Pass q (trial test q i) ∧
      BlockArc.Correct q.input q.T q.p (fun k => ((trial test q i).answer k : ℝ)) := by
  obtain ⟨i,⟨le,pass⟩,miss⟩ := earliest (fits ok ordinary)
  have empty : capped verify q i test = none := by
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
  have slot : retain q i (trial test q i) = [trial test q i] := by simp [retain,le]
  unfold capped history at empty ⊢
  rw [List.range_succ,List.map_append,List.flatten_append,List.find?_append,empty]
  simp [slot,(checker _).mpr pass]

end ThreeBody.EndpointDiscovery.Mesh
