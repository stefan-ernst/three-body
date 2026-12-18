module
public import ThreeBody.BlockGates

/-! TB-70. Reduce execution of readout and the checker to column
sampling and the six `Arrays.passes` sites. All length bounds here
apply before acceptance and to arbitrary decoded budgets. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Trial
open Wire BlockCheck Polynomial

def snap (x : Data) := Snapshot.ofCandidate x.2 (build x)
def facts (x : Data) := Report.ofCandidate x.2 (build x)

theorem snap_size : ∃ p : ℕ[X], ∀ x, snapshot.len (snap x) ≤ p.eval (data.len x) := by
  obtain ⟨p,h⟩ := Short.output
  refine ⟨3*X+2+42*(4*p+7),fun ⟨⟨c,k⟩,q⟩ => ?_⟩
  obtain ⟨m,r⟩ := fields q
  have t := h ⟨c,query.len q,k,q.p,_,within c k,r⟩
  dsimp only at t
  rw [add_comm] at t
  obtain ⟨a,b,_⟩ := Heights.readout c m k
  have first := index_bound number (fun i => rat_bound (a i))
  have last := index_bound number (fun i => rat_bound (b i))
  have e := within c k
  simp only [pair_len,unary_len] at e t
  simp only [snapshot,snap,Snapshot.ofCandidate,build,Budget.two,pair_len,unary_len,
    data,eval_add,eval_mul,eval_X,eval_ofNat]
  change query.len q + (c.n+1+(c.depth+1)+
    ((rat.indexed number).len ((c.candidate q k).sample 0) +
      (rat.indexed number).len ((c.candidate q k).sample |q.T|))) ≤ _
  have := e.1
  have := e.2.2.1
  omega

theorem fact_tail (x : Data) :
    candidate.put (build x) = prefixBits x ++ info.put (facts x).2.1 := by
  rw [split_candidate,info,put_pair]
  simp only [prefixBits,columns,facts,Report.ofCandidate,build,Setup.candidate,finish,draft,answers]

theorem facts_size : ∃ p : ℕ[X], ∀ x, report.len (facts x) ≤ p.eval (data.len x) := by
  obtain ⟨p,h⟩ := snap_size
  obtain ⟨q,k⟩ := size
  refine ⟨p+q+1,fun x => ?_⟩
  have le : info.len (facts x).2.1 ≤ candidate.len (build x) := by
    rw [len,len,fact_tail,List.length_append]; exact Nat.le_add_left ..
  rw [report,pair_len,pair_len,eval_add,eval_add,eval_one,add_assoc]
  exact Nat.add_le_add (h x) (Nat.add_le_add (le.trans (k x)) le_rfl)

/-- Input: query, n, depth, arrays. Output: query, n, depth and
the 21 exact state components at zero and at the absolute date. -/
def Samples := ∃ (a : Code) (p : ℕ[X]), ∀ x,
  Acts a (query.put x.2 ++ prefixBits x) (snapshot.put (snap x)) (p.eval (data.len x))

/-- Append the bit of the actual six network tests. The routine
must keep the query and certificate for the sampling pass. -/
def Networks := ∃ (a : Code) (p : ℕ[X]), ∀ x : Data,
  let q := x.2
  let c := build x
  let s := query.put q ++ candidate.put c
  Acts a s (s ++ [decide (c.cores.passes q.m q.σ c.rate c.r c.M c.ε c.B)])
    (p.eval (data.len x))

theorem answer_eq (x : Data) : answers.put (Snapshot.rounded (snap x)) = answer x := by
  unfold answer answers
  apply congrArg
  funext i
  simp only [Snapshot.rounded,snap,Snapshot.ofCandidate,build,Setup.candidate,finish,
    Candidate.sample,Candidate.rate]

theorem readout (h : Samples) : Readout := by
  obtain ⟨a,p,k⟩ := h
  obtain ⟨b,q,t⟩ := Snapshot.read
  obtain ⟨r,g⟩ := snap_size
  refine ⟨a.seq b,p+q.comp r,fun x => ?_⟩
  rw [eval_add,eval_comp,← answer_eq]
  exact (k x).seq ((t (snap x)).2.mono (Engine.monotone q (g x)))

theorem feed (h : Samples) (v : Networks) :
    ∃ (a : Code) (p : ℕ[X]), ∀ x : Data,
      Acts a (query.put x.2 ++ candidate.put (build x)) (report.put (facts x))
        (p.eval (data.len x)) := by
  obtain ⟨a,p,k⟩ := h
  obtain ⟨b,q,t⟩ := v
  refine ⟨b.seq a,q+p,fun x => ?_⟩
  rw [eval_add]
  have e (s u w : Tape) (b : Bool) : (s++(u++w))++[b] = (s++u)++(w++[b]) := by
    simp only [List.append_assoc]
  have g := t x
  change Acts b _ ((query.put x.2 ++ candidate.put (build x)) ++ [(facts x).2.2]) _ at g
  rw [fact_tail,e] at g
  rw [fact_tail,report,put_pair,put_pair info bit]
  exact g.seq ((k x).tail _)

theorem verify (h : Samples) (v : Networks) : Verifier := by
  obtain ⟨a,p,k⟩ := feed h v
  obtain ⟨b,q,t⟩ := Report.gates
  obtain ⟨r,g⟩ := facts_size
  refine ⟨a.seq b,p+q.comp r,fun x => ?_⟩
  rw [eval_add,eval_comp,← Report.agrees]
  exact (k x).seq ((t (facts x)).2.mono (Engine.monotone q (g x)))

theorem array_reduction (c : Columns) (s : Samples) (v : Networks) :
    ∃ (e : Engine) (p : ℕ[X]), e.Trial p := assemble c (readout s) (verify s v)

end ThreeBody.BlockLearn.Binary.Trial
