module

public import ThreeBody.EndpointComplete
public import ThreeBody.EndpointQueryBound

/-! R20a §4. Include all failed indices before first success. This is
the decision depth of building the records, conditional on a separate
acceptance test. It does not bound the successful index. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Mesh
open BlockCheck EndpointForms EndpointDomain

def charge (i : ℕ) : ℕ :=
  let (m,R,B,d,e,a,p,N,l) := (Encodable.decode (α := Params) i).getD default
  (grid m R B d e a p N l).cost 0 0

theorem trial_queries (q : Query) (i : ℕ) :
    Questions (charge i) (fun test => trial test q i) := by
  unfold charge trial
  obtain ⟨m,R,B,d,e,a,p,N,l⟩ := (Encodable.decode (α := Params) i).getD default
  exact (grid m R B d e a p N l).questions (r := 0) (j := 0)
    (fun _ => by
      change (1:ℚ)/2^l ≤ 2^0
      rw [pow_zero]
      exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
    (by simp [grid,unit]) (by simp [grid,unit]) (fun _ => regular _) (fun _ => regular _)
    q (seed (launch q))

def scan (verify : Data → Bool) (q : Query) (n : ℕ) (test : Test) :=
  ((List.range n).map (trial test q)).find? verify

theorem scan_queries (verify : Data → Bool) (q : Query) (n : ℕ) :
    Questions (∑ i ∈ Finset.range n, charge i) (scan verify q n) := by
  have all : Questions (∑ i ∈ Finset.range n, charge i)
      (fun test => (List.range n).map (trial test q)) := by
    induction n with
    | zero => exact .pure _
    | succ n ih =>
      simp only [List.range_succ,List.map_append,List.map_singleton,Finset.sum_range_succ]
      exact ih.pair (trial_queries q n) (fun xs x => xs ++ [x])
  exact all.map (fun xs => xs.find? verify)

theorem success (q : Query) (test : Test) (ok : Exact test)
    (verify : Data → Bool) (checker : ∀ d, verify d = true ↔ Pass q d)
    (ordinary : (q.T:ℝ) ∈ Spatial.Clip.domain q.input) :
    ∃ i, scan verify q i test = none ∧ scan verify q (i+1) test = some (trial test q i) ∧
      Pass q (trial test q i) ∧
      BlockArc.Correct q.input q.T q.p (fun k => ((trial test q i).answer k : ℝ)) := by
  obtain ⟨i,miss,pass,physical⟩ := (first q test ok).mp ordinary
  have empty : scan verify q i test = none := by
    apply List.find?_eq_none.mpr
    intro d hd
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hd
    exact fun h => miss j (List.mem_range.mp hj) ((checker _).mp h)
  refine ⟨i,empty,?_,pass,physical⟩
  unfold scan at *
  rw [List.range_succ,List.map_append,List.find?_append,empty]
  simp [(checker _).mpr pass]

end ThreeBody.EndpointDiscovery.Mesh
