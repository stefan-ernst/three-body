module

public import ThreeBody.EndpointRecordLog

/-! TB-108. Two binary interfaces: adaptive existential queries and
independent verification of the retained query/record pairs. Both
charges include the failed attempts before the first passing slot. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Request
open BlockArc BlockCheck Storage BlockLearn.Binary Polynomial
open EndpointDomain (Data Pass)

def capAt (q : Query) (i : ℕ) :=
  let (m,R,B,d,e,a,p,N,l) := (Encodable.decode (α := Mesh.Params) i).getD default
  ceiling (Mesh.grid m R B d e a p N l) (Mesh.height q R m e a N l+1) 0 0

def attempt (q : Query) (solve : Solver) (i : ℕ) :=
  Mesh.trial (limited (capAt q i) solve) q i

def log (q : Query) (n : ℕ) (solve : Solver) := Mesh.logOf q n (attempt q solve)

def checkWire := query.pair recordWire
def verify (check : Solver) (q : Query) (d : Data) := check (checkWire.put (q,d))
def Checker (check : Solver) := ∀ q d, verify check q d = true ↔ Pass q d

open Classical in
def classicalCheck : Solver := fun xs =>
  let (q,d) := (checkWire.get xs).1
  decide (Pass q d)

theorem classical_checker : Checker classicalCheck := by
  intro q d
  have e := checkWire.parse (q,d) []
  rw [List.append_nil] at e
  simp [verify,classicalCheck,e]

def scan (q : Query) (n : ℕ) (solve check : Solver) :=
  (log q n solve).flatten.find? (verify check q)

def solverCost (q : Query) (P : ℕ[X]) (n : ℕ) :=
  ∑ i ∈ Finset.range n, Mesh.charge i * allowance P (capAt q i)

def checkFee (pay : Tape → ℕ) (q : Query) (d : Data) :=
  checkWire.len (q,d) + 1 + pay (checkWire.put (q,d))

def CheckRate (pay : Tape → ℕ) (P : ℕ[X]) :=
  ∀ q d, pay (checkWire.put (q,d)) ≤ P.eval (checkWire.len (q,d))

def checkCost (q : Query) (P : ℕ[X]) (n : ℕ) :=
  ∑ i ∈ Finset.range n, allowance P (query.len q + Mesh.limit q i)

variable {pay audit : Tape → ℕ} {P Q : ℕ[X]} {solve check : Solver}

/-- A common bound for the interaction with both services on a promised
grid. The query length includes signed rational time and unary precision.
Only the correctness conclusion requires the geometric witnesses. -/
theorem uniform (P Q : ℕ[X]) :
    ∃ R : ℕ[X], ∀ {b c n h : ℕ} {g : Grid b c n} {q : Query} {f : Monomials b}
      {u : Monomials c} {pay audit : Tape → ℕ},
      Layout g q f u h → Rate pay P → CheckRate audit Q →
      let cap := ceiling g h f.D u.D
      let bound := R.eval (query.len q + budget g h f.D u.D)
      cap ≤ bound ∧ Paid pay bound (build g q cap) ∧
      ∀ {C W : Carriers} {A : Maps} {L : ℝ} {solve : Solver},
        g.Promise q C W A L → Accurate solve cap → EndpointForms.view (EndpointRelation.start q) ∈ C g.m →
        let d := build g q cap solve
        checkFee audit q d ≤ bound ∧ Pass q d ∧
        Correct q.input q.T q.p (fun k => (d.answer k : ℝ)) := by
  obtain ⟨S,hS⟩ := request_polynomial
  obtain ⟨M,hM⟩ := solver_polynomial P
  obtain ⟨D,hD⟩ := polynomial
  refine ⟨S+M+((X+D)+1+Q.comp (X+D)),?_⟩
  intro b c n h g q f u pay audit sz rate prices
  let k := query.len q + budget g h f.D u.D
  have le : budget g h f.D u.D ≤ k := Nat.le_add_left ..
  dsimp only
  simp only [eval_add,eval_comp,eval_X,eval_one]
  refine ⟨((hS sz).trans (Engine.monotone S le)).trans (by unfold k; omega),
    (hM sz rate).mono ((Engine.monotone M le).trans (by unfold k; omega)),?_⟩
  intro C W A L solve pr ok initial
  obtain ⟨size,_,pass,out⟩ := hD pr sz truth_exact initial
  unfold build
  rw [same pr sz ok le_rfl initial]
  refine ⟨?_,pass,out⟩
  let d := g.record truth q (EndpointForms.seed (EndpointForms.launch q))
  have len : checkWire.len (q,d) ≤ k+D.eval k := by
    rw [checkWire,Wire.pair_len]
    exact Nat.add_le_add (Nat.le_add_right ..) (size.trans (Engine.monotone D le))
  exact (Nat.add_le_add (Nat.add_le_add_right len 1)
    ((prices q d).trans (Engine.monotone Q len))).trans (Nat.le_add_left ..)

theorem log_paid (q : Query) (n : ℕ) (rate : Rate pay P) :
    Paid pay (solverCost q P n) (log q n) := by
  induction n with
  | zero => exact .pure _
  | succ n ih =>
    unfold log Mesh.logOf solverCost
    simp only [List.range_succ,List.map_append,List.map_singleton,Finset.sum_range_succ]
    exact ih.pair (charge rate (capAt q n) (Mesh.trial_queries q n))
      (fun xs d => xs ++ [Mesh.retain q n d])

private theorem slot_paid (q : Query) (d : Data) (n : ℕ) (rate : CheckRate audit Q) :
    ((Mesh.retain q n d).map (checkFee audit q)).sum ≤ allowance Q (query.len q + Mesh.limit q n) := by
  unfold Mesh.retain
  split
  · rename_i le
    simp only [List.map_singleton,List.sum_singleton]
    have bound : checkWire.len (q,d) ≤ query.len q + Mesh.limit q n := by
      rw [checkWire,Wire.pair_len]
      exact Nat.add_le_add_left le _
    exact Nat.add_le_add (Nat.add_le_add_right bound _)
      ((rate q d).trans (Engine.monotone Q bound))
  · exact Nat.zero_le _

theorem check_paid (q : Query) (n : ℕ) (solve : Solver) (rate : CheckRate audit Q) :
    ((log q n solve).flatten.map (checkFee audit q)).sum ≤ checkCost q Q n := by
  induction n with
  | zero => simp [log,Mesh.logOf,checkCost]
  | succ n ih =>
    simp only [log,Mesh.logOf,checkCost,List.range_succ,List.map_append,List.map_singleton,
      List.flatten_append,List.flatten_singleton,List.sum_append,Finset.sum_range_succ]
    exact Nat.add_le_add ih (slot_paid q _ n rate)

private theorem fits (q : Query) (ok : ∀ i, Accurate solve (capAt q i))
    (ordinary : (q.T:ℝ) ∈ Spatial.Clip.domain q.input) :
    ∃ i, (recordWire.put (attempt q solve i)).length ≤ Mesh.limit q i ∧
      Pass q (attempt q solve i) := by
  obtain ⟨_,_,arc⟩ := ordinary
  obtain ⟨t,B,d,e,a,p,N,l,pr⟩ := Mesh.promised arc
  let u : Mesh.Params := (t.m,t.R,B,d,e,a,p,N,l)
  let i := Encodable.encode u
  have eq : capAt q i = ceiling (Mesh.grid t.m t.R B d e a p N l)
      (Mesh.height q t.R t.m e a N l+1) 0 0 := by
    unfold i
    rw [capAt,Encodable.encodek,Option.getD_some]
  have h := correct pr (Mesh.layout q t.m t.R B d e a p N l) (ok i) eq.ge t.start
  refine ⟨i,?_⟩
  unfold attempt i
  rw [Mesh.limit,Mesh.trial,Encodable.encodek,Option.getD_some]
  exact ⟨h.1,h.2.1⟩

/-- No correctness of the learner or intersection solver is needed
for signed physical soundness once the separate checker accepts. -/
theorem sound {q : Query} {n : ℕ} {d : Data} (checker : Checker check)
    (hit : scan q n solve check = some d) :
    Correct q.input q.T q.p (fun k => (d.answer k : ℝ)) :=
  EndpointDomain.sound ((checker q d).mp (List.find?_some hit))

theorem success (q : Query) (ok : ∀ i, Accurate solve (capAt q i)) (checker : Checker check)
    (rate : Rate pay P) (prices : CheckRate audit Q)
    (ordinary : (q.T:ℝ) ∈ Spatial.Clip.domain q.input) :
    ∃ i, scan q i solve check = none ∧ scan q (i+1) solve check = some (attempt q solve i) ∧
      Pass q (attempt q solve i) ∧
      Correct q.input q.T q.p (fun k => ((attempt q solve i).answer k : ℝ)) ∧
      Paid pay (solverCost q P (i+1)) (log q (i+1)) ∧
      ((log q (i+1) solve).flatten.map (checkFee audit q)).sum ≤ checkCost q Q (i+1) ∧
      (recordWire.list.list.put (log q (i+1) solve)).length ≤
        i+1+1 + ∑ j ∈ Finset.range (i+1), (Mesh.limit q j + 2) := by
  obtain ⟨i,miss,hit,pass,out⟩ :=
    Mesh.log_success q (attempt q solve) _ (checker q) (fits q ok ordinary)
  exact ⟨i,miss,hit,pass,out,log_paid q _ rate,check_paid q _ solve prices,Mesh.log_bits ..⟩

theorem domain_for (q : Query) (ok : ∀ i, Accurate solve (capAt q i)) (checker : Checker check) :
    (q.T:ℝ) ∈ Spatial.Clip.domain q.input ↔
      ∃ i, scan q i solve check = none ∧
        scan q (i+1) solve check = some (attempt q solve i) ∧ Pass q (attempt q solve i) := by
  constructor
  · intro ordinary
    obtain ⟨i,miss,yes,pass,_⟩ := Mesh.log_success q _ _ (checker q) (fits q ok ordinary)
    exact ⟨i,miss,yes,pass⟩
  · rintro ⟨_,_,hit,_⟩
    obtain ⟨x,v,arc,_⟩ := sound checker hit
    exact ⟨x,v,arc⟩

/-- Nonvacuity of both semantic interfaces, independently of any prices.
This statement does not supply a real decision algorithm. -/
theorem domain_iff (q : Query) :
    (q.T:ℝ) ∈ Spatial.Clip.domain q.input ↔
      ∃ i, scan q i classicalSolver classicalCheck = none ∧
        scan q (i+1) classicalSolver classicalCheck = some (attempt q classicalSolver i) ∧
        Pass q (attempt q classicalSolver i) :=
  domain_for q (fun _ => classical_accurate _) classical_checker

end ThreeBody.EndpointDiscovery.Request
