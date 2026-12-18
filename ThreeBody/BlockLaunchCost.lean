module

public import ThreeBody.BlockComplete

/-! TB-108. Positive comparison with the mesh enumeration: charge the
verified block machine in the actual query length, with one admissible
scale anywhere below a uniform polynomial. No scale is given as input. -/
@[expose] public noncomputable section
namespace ThreeBody.BlockLearn.Binary
open BlockCheck BlockArc Polynomial Turing

private theorem prefix_cost {e : Engine} {p : ℕ[X]} (body : e.Trial p) (J : ℕ[X]) :
    ∃ Q : ℕ[X], ∀ q j, Search.First q 0 j → j < J.eval (query.len q) →
      ∃ steps, Nonempty (TM2OutputsInTime e.machine (query.put q)
          (some (candidate.put (Search.trial q j))) steps) ∧
        steps + query.len q + (∑ i ∈ Finset.range (j+1), candidate.len (Search.trial q i)) ≤
          Q.eval (query.len q) := by
  obtain ⟨R,size⟩ := Short.total
  let M := p.comp (X+J)
  refine ⟨M+J*(1+M)+X+J*R.comp (X+J),?_⟩
  intro q j first early
  let L := query.len q
  have input := Trial.fields q
  have le (i) (hi : i ≤ j) : L+i ≤ L+J.eval L := Nat.add_le_add_left (hi.trans early.le) _
  have cost (i) (hi : i ≤ j) := (body q i).mono (Engine.monotone p (le i hi))
  have reject (i) (hi : i < j) := cost i hi.le
  have accept := cost j le_rfl
  simp only [first.accepted] at accept
  have run := e.execute (query.put q) (candidate.put (Search.trial q j)) j (p.eval (L+J.eval L))
    (fun i hi => by simpa only [first.skipped i (Nat.zero_le _) hi] using reject i hi) accept
  have lengths (i) (hi : i ∈ Finset.range (j+1)) :
      candidate.len (Search.trial q i) ≤ R.eval (L+J.eval L) := by
    have bound := size ⟨(Search.decode i).1,L,(Search.decode i).2,q.p,i,Search.bounded i,input.2⟩
    exact (candidate_len _ input.1 _).trans
      (bound.trans (Engine.monotone R (le _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))))
  refine ⟨_,run,?_⟩
  simp only [M,eval_add,eval_mul,eval_comp,eval_X,eval_one]
  refine Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ early.le) _) _) ?_
  apply (Finset.sum_le_card_nsmul _ _ _ lengths).trans
  rw [Finset.card_range,smul_eq_mul]
  exact Nat.mul_le_mul_right _ early

/-- One machine before the exponent, scale bound, launch, date and
precision. Every earlier trial is included in both the run and the sum. -/
theorem launch_cost :
    ∃ e : Engine, ∀ r : ℕ, ∃ T : ℕ, ∀ W : ℕ[X], ∃ Q : ℕ[X], ∀ q : Query,
      (∀ i, 0 < q.m i) → (∀ i j, i ≠ j → 0 < q.square i j) →
      (∃ t, T ≤ t ∧ q.p+4 ≤ t ∧ t ≤ W.eval (query.len q) ∧ Uniform.Horizon q r t) →
      ∃ j steps, Search.First q 0 j ∧
        Nonempty (TM2OutputsInTime e.machine (query.put q)
          (some (candidate.put (Search.trial q j))) steps) ∧
        steps + query.len q + (∑ i ∈ Finset.range (j+1), candidate.len (Search.trial q i)) ≤
          Q.eval (query.len q) ∧
        Correct q.input q.T q.p (fun i => ((Search.trial q j).answer i : ℝ)) := by
  obtain ⟨e,p,body⟩ := Trial.implementation
  refine ⟨e,fun r => ?_⟩
  obtain ⟨T,stop⟩ := Uniform.scheduled r
  refine ⟨T,fun W => ?_⟩
  obtain ⟨Q,paid⟩ := prefix_cost body ((W^4+W^r+1)^16)
  refine ⟨Q,?_⟩
  rintro q mass apart ⟨t,ht,prec,limit,h⟩
  obtain ⟨j,hj,first,_⟩ := stop t ht q prec mass apart h
  have le : j < eval (query.len q) ((W^4+W^r+1)^16) := by
    simp only [eval_pow,eval_add,eval_one]
    exact hj.trans_le (Nat.pow_le_pow_left (Nat.add_le_add_right
      (Nat.add_le_add (Nat.pow_le_pow_left limit _) (Nat.pow_le_pow_left limit _)) _) _)
  obtain ⟨steps,run,cost⟩ := paid _ _ first le
  exact ⟨j,steps,first,run,cost,BlockCheck.sound _ _ first.accepted⟩

end ThreeBody.BlockLearn.Binary
