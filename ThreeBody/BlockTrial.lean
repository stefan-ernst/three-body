module
public import ThreeBody.BlockLink
public import ThreeBody.BlockOutput

/-! TB-70. The two open prefix programs and their connection to
`Engine.Trial`. The cost of verification is required on all constructed
candidates, including the rejected ones. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Wire Code BlockCheck Polynomial

namespace Trial

abbrev Data := (Setup × ℕ) × Query
def data : Wire Data := (Budget.setup.pair unary).pair query
def build (x : Data) := x.1.1.candidate x.2 x.1.2

def Constructor := ∃ (a : Code) (p : ℕ[X]), ∀ x : Data,
  Acts a (data.put x) (candidate.put (build x)) (p.eval (data.len x))

/-- The verifier receives only the encoded query and the candidate.
The decoded budgets occur in the time bound, not as extra advice. -/
def Verifier := ∃ (a : Code) (p : ℕ[X]), ∀ x : Data,
  Acts a (query.put x.2 ++ candidate.put (build x))
    (bit.put (check x.2 (build x)).isSome) (p.eval (data.len x))

def request := unary.pair query
def accepted (x : ℕ × Query) := (check x.2 (Search.trial x.2 x.1)).isSome

theorem field {α : Type} {n : ℕ} (w : Wire α) (f : Fin n → α) (i : Fin n) :
    w.len (f i) ≤ (w.table n).len f := by
  rw [tab_len]
  exact Finset.single_le_sum (f := fun j => w.len (f j)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

theorem fields (q : Query) : InputBits q (query.len q) ∧ q.p ≤ query.len q := by
  have ratBits {x : ℚ} {n : ℕ} (h : rat.len x ≤ n) : Bits n x := by
    rw [rat_len] at h
    exact ⟨(Nat.size_le.mp (show x.num.natAbs.size ≤ n by omega)).le,
      (Nat.size_le.mp (show x.den.size ≤ n by omega)).le⟩
  simp only [query,via_len,pair_len,unary_len]
  refine ⟨⟨fun i => ratBits ((field rat q.m i).trans (by omega)),?_,?_,ratBits (by omega)⟩,
    by omega⟩
  · intro i j
    exact ratBits (((field rat (q.x i) j).trans (field (rat.table 3) q.x i)).trans (by omega))
  · intro i j
    exact ratBits (((field rat (q.v i) j).trans (field (rat.table 3) q.v i)).trans (by omega))

theorem within (c : Setup) (k : ℕ) :
    Search.Within c k ((Budget.setup.pair unary).len (c,k)) := by
  simp only [Search.Within,Budget.setup,Budget.eight,Budget.four,Budget.two,
    pair_len,via_len,unary_len]
  omega

/-- No promise or scheduling hypothesis, even on malformed physical data. -/
theorem size : ∃ p : ℕ[X], ∀ x : Data, candidate.len (build x) ≤ p.eval (data.len x) := by
  obtain ⟨p,h⟩ := Short.total
  refine ⟨p,fun ⟨⟨c,k⟩,q⟩ => ?_⟩
  obtain ⟨b,r⟩ := fields q
  have a := h ⟨c,query.len q,k,q.p,_,within c k,r⟩
  dsimp only at a
  rw [add_comm] at a
  rw [data,pair_len]
  exact (candidate_len c b k).trans a

theorem fast (h : Constructor) : Fast data candidate build := by
  obtain ⟨a,p,t⟩ := h
  obtain ⟨q,k⟩ := size
  refine ⟨a,p+q,fun x => ?_⟩
  rw [eval_add]
  exact ⟨(k x).trans (Nat.le_add_left ..),(t x).mono (Nat.le_add_right ..)⟩

theorem agrees (x : ℕ × Query) : build (Search.decode x.1,x.2) = Search.trial x.2 x.1 := by
  simp only [build,Search.trial]

theorem put_pair {α β : Type} (w : Wire α) (v : Wire β) (x : α × β) :
    (w.pair v).put x = w.put x.1 ++ v.put x.2 := rfl

theorem checked {f : Data → Candidate} {ok : Data → Bool}
    (input : Fast data (query.pair candidate) (fun x => (x.2,f x)))
    (g : ∃ (a : Code) (p : ℕ[X]), ∀ x, Acts a (query.put x.2 ++ candidate.put (f x))
      (bit.put (ok x)) (p.eval (data.len x))) : Fast data bit ok := by
  obtain ⟨a,p,k⟩ := input
  obtain ⟨b,q,t⟩ := g
  refine ⟨a.seq b,p+q+1,fun x => ?_⟩
  simp only [eval_add,eval_one]
  have hx := (k x).2
  simp only [put_pair] at hx
  exact ⟨show 1 ≤ _ by omega,(hx.seq (t x)).mono (Nat.le_succ _)⟩

theorem decide_fast (h : Constructor) (g : Verifier) : Fast request bit accepted := by
  have s := Budget.setup_scan.pair Scan.unary
  have verified : Fast data bit (fun x => (check x.2 (build x)).isSome) :=
    checked (f := build) ((Fast.snd s query).pair (fast h) (s.pair Scan.query)) g
  refine (verified.comp Budget.input).congr ?_
  intro x
  simp only [agrees,accepted]

def response : Wire ((ℕ × Query) ⊕ Candidate) where
  put
    | .inl x => false::request.put x
    | .inr c => true::candidate.put c
  get s :=
    if s.headD false then
      let (c,t) := candidate.get s.tail
      (.inr c,t)
    else
      let (x,t) := request.get s.tail
      (.inl x,t)
  parse a t := by cases a <;> simp [Wire.parse]

def result (x : ℕ × Query) : (ℕ × Query) ⊕ Candidate :=
  if accepted x then .inr (Search.trial x.2 x.1) else .inl x

/-- Compute the candidate for checking. On success compute it once
more for output; this avoids any need to retain checker scratch data. -/
theorem body (h : Constructor) (g : Verifier) : Fast request response result := by
  have s := Scan.unary.pair Scan.query
  have no : Fast request response Sum.inl := by
    refine ⟨push .src false,X+1,fun x => ?_⟩
    rw [eval_add,eval_X,eval_one]
    exact ⟨rfl.le,fun _ _ _ => (write .src false _).mono (by omega)⟩
  have yes : Fast candidate response Sum.inr := by
    refine ⟨push .src true,X+1,fun x => ?_⟩
    rw [eval_add,eval_X,eval_one]
    exact ⟨rfl.le,fun _ _ _ => (write .src true _).mono (by omega)⟩
  have make : Fast request candidate (fun x => Search.trial x.2 x.1) :=
    (Fast.comp (fast h) Budget.input).congr agrees
  exact Fast.ite s (decide_fast h g) (yes.comp make) no

def output (q : Query) (i : ℕ) : Option Tape :=
  match check q (Search.trial q i) with
  | none => none
  | some _ => some (candidate.put (Search.trial q i))

theorem packet (q : Query) (i : ℕ) :
    response.put (result (i,q)) = Link.packet (query.put q) i (output q i) := by
  have aux (c : Candidate) (b : Option Answer) :
      response.put (if b.isSome then .inr c else .inl (i,q)) =
        Link.packet (query.put q) i (match b with
          | none => none
          | some _ => some (candidate.put c)) := by cases b <;> rfl
  exact aux (Search.trial q i) (check q (Search.trial q i))

theorem compile (h : Fast request response result) :
    ∃ (e : Engine) (p : ℕ[X]), e.Trial p := by
  obtain ⟨a,p,k⟩ := h
  refine ⟨Link.engine (Link.wrap a),p.comp (X+1)+4*X+7,fun q i => ?_⟩
  have run := (k (i,q)).2
  rw [packet,request,pair_len,unary_len,put_pair] at run
  have t := Link.link _ (Link.wrap_run run)
  dsimp only
  have cost : 1+(1+(2*i+2)+p.eval (i+1+query.len q)+(1+(2*i+2))) ≤
      (p.comp (X+1)+4*X+7).eval ((query.put q).length+i) := by
    simp only [eval_add,eval_mul,eval_comp,eval_X,eval_one,eval_ofNat]
    rw [show i+1+query.len q = (query.put q).length+i+1 by unfold len; omega]
    omega
  have r := t.mono cost
  unfold output at r
  cases e : check q (Search.trial q i) <;> rw [e] at r <;> exact r

theorem link (h : Constructor) (g : Verifier) :
    ∃ (e : Engine) (p : ℕ[X]), e.Trial p := compile (body h g)

end Trial
end ThreeBody.BlockLearn.Binary
