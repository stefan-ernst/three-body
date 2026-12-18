module

public import ThreeBody.ReturnDrift

/-! TB-98. Run the checker on the centered query. A rejection restores
the original input. Success writes the inertial answer followed by
the centered certificate. -/
@[expose] public section
namespace ThreeBody.ReturnCell.Program
open BlockCheck BlockLearn BlockLearn.Binary Wire Code Polynomial Turing

private theorem columns : Trial.Columns := Trial.from_traces Trial.traces

private theorem make : Trial.Constructor := Trial.constructor columns Trial.roundedReadout

private theorem rounded : Fast Trial.data answers (fun x => (Trial.build x).answer) := by
  have front := (Trial.writes Trial.header).append columns
  have input := Trial.writes (Fast.snd (Budget.setup_scan.pair Scan.unary) query)
  obtain ⟨a,p,k⟩ := Trial.roundedReadout
  obtain ⟨b,r,t⟩ := (input.append front).thenRun (p := p) k
  obtain ⟨s,h⟩ := Trial.size
  refine ⟨b,s+r,fun x => ?_⟩
  rw [eval_add]
  refine ⟨le_trans ?_ ((h x).trans (Nat.le_add_right ..)),(t x).mono (Nat.le_add_left ..)⟩
  rw [len,len,Trial.split,List.length_append,List.length_append]
  exact (Nat.le_add_left ..).trans (Nat.le_add_left ..)

def trial (x : ℕ × Query) := Search.trial (center x.2) x.1
def payload (x : ℕ × Query) := (restore x.2 (trial x).answer,trial x)
def output := answers.pair candidate
def accept (x : ℕ × Query) := Trial.accepted (x.1,center x.2)

private theorem prepare : Fast Trial.request Trial.request (fun x => (x.1,center x.2)) :=
  centered.right Scan.unary

theorem produce : Fast Trial.request output payload := by
  have s := Scan.unary.pair Scan.query
  have h := Budget.input.comp prepare
  have c : Fast Trial.request candidate trial :=
    ((Trial.fast make).comp h).congr fun x => Trial.agrees (x.1,center x.2)
  have a : Fast Trial.request answers (fun x => (trial x).answer) :=
    (rounded.comp h).congr fun x => congrArg Candidate.answer (Trial.agrees (x.1,center x.2))
  exact (read.comp ((Fast.snd Scan.unary query).pair a s)).pair c s

def response : Wire ((ℕ × Query) ⊕ (Answer × Candidate)) where
  put
    | .inl x => false::Trial.request.put x
    | .inr c => true::output.put c
  get s :=
    if s.headD false then
      let (c,t) := output.get s.tail
      (.inr c,t)
    else
      let (x,t) := Trial.request.get s.tail
      (.inl x,t)
  parse a t := by cases a <;> simp [Wire.parse]

def result (x : ℕ × Query) := if accept x then Sum.inr (payload x) else Sum.inl x

theorem body : Fast Trial.request response result := by
  have test : Fast Trial.request bit accept :=
    (Trial.decide_fast make Trial.checked_program).comp prepare
  have no : Fast Trial.request response Sum.inl := by
    refine ⟨push .src false,X+1,fun x => ?_⟩
    rw [eval_add,eval_X,eval_one]
    exact ⟨rfl.le,fun _ _ _ => (write .src false _).mono (by omega)⟩
  have yes : Fast output response Sum.inr := by
    refine ⟨push .src true,X+1,fun x => ?_⟩
    rw [eval_add,eval_X,eval_one]
    exact ⟨rfl.le,fun _ _ _ => (write .src true _).mono (by omega)⟩
  exact Fast.ite (Scan.unary.pair Scan.query) test (yes.comp produce) no

def reply (q : Query) (i : ℕ) :=
  if accept (i,q) then some (output.put (payload (i,q))) else none

theorem packet (q : Query) (i : ℕ) :
    response.put (result (i,q)) = Link.packet (query.put q) i (reply q i) := by
  unfold result reply
  split <;> rfl

def Runs (e : Engine) (p : ℕ[X]) : Prop :=
  ∀ q : Query, ∀ i : ℕ,
    let s := query.put q
    e.Steps (e.frame s i (some e.start))
      (if accept (i,q) then haltList e.machine (output.put (payload (i,q))) else e.frame s i none)
      (p.eval (s.length+i))

theorem compile : ∃ e p, Runs e p := by
  obtain ⟨a,p,k⟩ := body
  refine ⟨Link.engine (Link.wrap a),p.comp (X+1)+4*X+7,fun q i => ?_⟩
  have run := (k (i,q)).2
  rw [packet,Trial.request,pair_len,unary_len,Trial.put_pair] at run
  have t := Link.link _ (Link.wrap_run run)
  have cost : 1+(1+(2*i+2)+p.eval (i+1+query.len q)+(1+(2*i+2))) ≤
      (p.comp (X+1)+4*X+7).eval ((query.put q).length+i) := by
    simp only [eval_add,eval_mul,eval_comp,eval_X,eval_one,eval_ofNat]
    rw [show i+1+query.len q = (query.put q).length+i+1 by unfold len; omega]
    omega
  have r := t.mono cost
  dsimp only
  unfold reply at r
  split
  · rename_i h; rw [ite_eq_left h] at r; exact r
  · rename_i h; rw [ite_eq_right h] at r; exact r

theorem Runs.first {e : Engine} {p : ℕ[X]} (run : Runs e p)
    {q : Query} {j : ℕ} (first : Search.First (center q) 0 j) :
    let s := query.put q
    let m := p.eval (s.length+j)
    Nonempty (TM2OutputsInTime e.machine s (some (output.put (payload (j,q)))) (m+j*(1+m))) := by
  intro s m
  apply e.execute
  · intro i hi
    have r := run q i
    have no : accept (i,q) = false := by
      unfold accept Trial.accepted
      simp only [first.skipped i (Nat.zero_le _) hi,Option.isSome_none]
    dsimp only at r
    rw [ite_eq_right (by simp [no])] at r
    exact r.mono (Engine.monotone p (Nat.add_le_add_left hi.le _))
  · have r := run q j
    have yes : accept (j,q) = true := by
      unfold accept Trial.accepted
      simp only [first.accepted,Option.isSome_some]
    dsimp only at r
    rwa [ite_eq_left yes] at r

end ThreeBody.ReturnCell.Program
