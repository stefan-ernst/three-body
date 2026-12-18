module

public import ThreeBody.EndpointResample

/-! TB-117. Precision offsets rather than absolute orders. The stop
index in the proof is independent of the requested precision. -/
@[expose] public section
namespace ThreeBody.EndpointTensor
open BlockArc BlockLearn BlockCheck
open Spatial.Clip (domain)
open EndpointSquare (Plan decode)

def plan (i p : ℕ) : Plan := {decode i with d := (decode i).d + p}

def evaluate (a : Plan) (q : Query) : Pair :=
  read (compile q.m (a.h q) a.d a.exponent a.n) (BlockLearn.launch q a.d)

theorem evaluate_eq (a : Plan) (q : Query) :
    evaluate a q = (fun i => EndpointPolynomial.atQ (BlockLearn.launch q a.d)
      ((a.packet q).out i),a.guard q) := by
  rw [evaluate,(compiled ..).1]
  rfl

def trial (q : Query) (i : ℕ) : Option Answer :=
  let a := plan i q.p
  if |a.h q| ≤ 1 ∧ (∀ j, 0 < q.m j) ∧ (∀ j k, j ≠ k → 0 < q.square j k) ∧
      1 ≤ a.B ∧ 5*(|a.h q| * EndpointPolynomial.size q.m)*a.R^5 ≤ 1/4 ∧
      a.err a.N ≤ q.tolerance then
    let y := evaluate a q
    if ∀ j, y.2 j ≤ (2*a.B)^a.exponent then some (fun j => y.1 (.inl j)) else none
  else none

theorem trial_eq (q : Query) (i : ℕ) :
    trial q i = if |(plan i q.p).h q| ≤ 1 ∧ (plan i q.p).Test q
      then some ((plan i q.p).result q) else none := by
  by_cases ok : |(plan i q.p).h q| ≤ 1 ∧ (plan i q.p).Test q
  · rw [ite_eq_left ok]
    obtain ⟨unit,m,b,c,d,e,g⟩ := ok
    simp only [trial,evaluate_eq]
    rw [ite_eq_left ⟨unit,m,b,c,d,e⟩,ite_eq_left g]
    rfl
  · rw [ite_eq_right ok]
    simp only [trial,evaluate_eq]
    split
    · rename_i h
      obtain ⟨unit,m,b,c,d,e⟩ := h
      exact ite_eq_right (fun g => ok ⟨unit,m,b,c,d,e,g⟩)
    · rfl

def scan (q : Query) (i : ℕ) : Option {z : Answer // Correct q.input q.T q.p (fun j => (z j:ℝ))} :=
  match h : trial q i with
  | some z => some ⟨z,by
      rw [trial_eq] at h
      split at h
      · rename_i ok
        cases h
        exact Plan.sound ok.2
      · contradiction⟩
  | none => scan q (i+1)
partial_fixpoint

def run (q : Query) : Option Answer := (scan q 0).map Subtype.val

theorem sound {q : Query} {z : Answer} (ok : run q = some z) :
    Correct q.input q.T q.p (fun i => (z i:ℝ)) := by
  obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact v.property

private theorem reaches (q : Query) {stop : ℕ} (pass : trial q stop ≠ none)
    (i : ℕ) (hi : i ≤ stop) :
    ∃ j ≤ stop, (∀ k, i ≤ k → k < j → trial q k = none) ∧
      ∃ v, scan q i = some v ∧ trial q j = some v.val := by
  rw [scan]
  split
  · rename_i z ok
    exact ⟨i,hi,fun k lo lt => (lt.not_ge lo).elim,_,rfl,ok⟩
  · rename_i miss
    have lt := hi.lt_of_ne (by rintro rfl; exact pass miss)
    obtain ⟨j,hj,skip,h⟩ := reaches q pass (i+1) lt
    refine ⟨j,hj,fun k lo high => ?_,h⟩
    rcases lo.eq_or_lt with rfl|gt
    · exact miss
    · exact skip k gt high
termination_by stop-i

def First (q : Query) (s : ℕ) :=
  ∃ j ≤ s, (∀ k < j, trial q k = none) ∧
    ∃ z, trial q j = some z ∧ run q = some z

theorem uniform (q : Query) (ordinary : (q.T:ℝ) ∈ domain q.input) :
    ∃ s, ∀ p, First {q with p := p} s := by
  obtain ⟨b,n,d,unit,all⟩ := Plan.uniform q ordinary
  let s := Nat.pair b (Nat.pair n d)
  refine ⟨s,fun p => ?_⟩
  let r := {q with p := p}
  have pass : trial r s ≠ none := by
    have eq : plan s r.p = ⟨b,n,d+p⟩ := by simp [plan,EndpointSquare.decode,s,r]
    rw [trial_eq,eq,ite_eq_left ⟨unit,all p⟩]
    exact Option.some_ne_none _
  obtain ⟨j,le,skip,v,ok,last⟩ := reaches r pass 0 (Nat.zero_le _)
  exact ⟨j,le,fun k => skip k (Nat.zero_le _),v.val,last,by change run r = _; rw [run,ok]; rfl⟩

theorem exact_domain (q : Query) :
    (q.T:ℝ) ∈ domain q.input ↔ ∃ z, run q = some z := by
  constructor
  · intro h
    obtain ⟨_,all⟩ := uniform q h
    obtain ⟨_,_,_,z,_,ok⟩ := all q.p
    exact ⟨z,ok⟩
  · rintro ⟨_,ok⟩
    obtain ⟨x,v,h,_⟩ := sound ok
    exact ⟨x,v,h⟩

end ThreeBody.EndpointTensor
