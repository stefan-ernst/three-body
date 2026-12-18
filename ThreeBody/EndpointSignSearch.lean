module

public import ThreeBody.EndpointSignWire
public import ThreeBody.EndpointSignCheck
public import ThreeBody.EndpointRequestSearch

/-! TB-108. One bit oracle for both interfaces. No accuracy is needed
for the conditional price of the determining transcript, even on failed
trials. The price hypotheses include the expanded formula lengths. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Signs
open BlockArc BlockCheck BlockLearn.Binary Polynomial
open EndpointDomain (Data Pass)
open Request (Solver)

def Answers (oracle : Solver) := ∀ a, oracle (wire.put a) = true ↔ Sat a

def ask (oracle : Solver) : Solver := fun xs =>
  oracle (wire.put (question (Request.wire.get xs).1))
def check (oracle : Solver) : Solver := fun xs =>
  let (q,d) := (Request.checkWire.get xs).1
  !(oracle (wire.put (violation q d)))
def run (q : Query) (n : ℕ) (oracle : Solver) := Request.scan q n (ask oracle) (check oracle)

private theorem read {α : Type} (w : Wire α) (x : α) : (w.get (w.put x)).1 = x := by
  simpa using congrArg Prod.fst (w.parse x [])

variable {oracle : Solver}

theorem accurate (ok : Answers oracle) (cap : ℕ) : Request.Accurate (ask oracle) cap := by
  intro r _
  rw [ask,read,ok,question_iff]

theorem checker (ok : Answers oracle) : Request.Checker (check oracle) := by
  intro q d
  simp only [Request.verify,check,read,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    ok _,violation_iff,not_not]

theorem domain_iff (q : Query) (ok : Answers oracle) :
    (q.T:ℝ) ∈ Spatial.Clip.domain q.input ↔
      ∃ i, run q i oracle = none ∧ run q (i+1) oracle = some (Request.attempt q (ask oracle) i) ∧
        Pass q (Request.attempt q (ask oracle) i) :=
  Request.domain_for q (fun _ => accurate ok _) (checker ok)

/-- Any hit suffices, independently of the trial number or margins. -/
theorem hit {q : Query} {n : ℕ} {d : Data} (ok : Answers oracle)
    (found : run q n oracle = some d) :
    Correct q.input q.T q.p (fun k => (d.answer k : ℝ)) :=
  Request.sound (checker ok) found

theorem exists_iff (q : Query) (ok : Answers oracle) :
    (∃ n d, run q n oracle = some d) ↔ (q.T:ℝ) ∈ Spatial.Clip.domain q.input := by
  constructor
  · rintro ⟨_,_,found⟩
    obtain ⟨x,v,arc,_⟩ := hit ok found
    exact ⟨x,v,arc⟩
  · intro ordinary
    obtain ⟨i,_,found,_⟩ := (domain_iff q ok).mp ordinary
    exact ⟨i+1,_,found⟩

def price (pay : Tape → ℕ) (a : Formula) := wire.len a + 1 + pay (wire.put a)

def Rates (pay : Tape → ℕ) (P Q : ℕ[X]) :=
  (∀ r, price pay (question r) ≤ P.eval (Request.wire.len r)) ∧
  (∀ q d, price pay (violation q d) ≤ Q.eval (Request.checkWire.len (q,d)))

def askPrice (pay : Tape → ℕ) (xs : Tape) := price pay (question (Request.wire.get xs).1)
def checkPrice (pay : Tape → ℕ) (xs : Tape) :=
  price pay (Function.uncurry violation (Request.checkWire.get xs).1)

variable {pay : Tape → ℕ} {P Q : ℕ[X]}

theorem Rates.ask (rates : Rates pay P Q) : Request.Rate (askPrice pay) P := by
  intro r
  rw [askPrice,read]
  exact rates.1 r

theorem Rates.check (rates : Rates pay P Q) : Request.CheckRate (checkPrice pay) Q := by
  intro q d
  rw [checkPrice,read]
  exact rates.2 q d

theorem check_le (pay : Tape → ℕ) (q : Query) (d : Data) :
    price pay (violation q d) ≤ Request.checkFee (checkPrice pay) q d := by
  rw [Request.checkFee,checkPrice,read]
  exact Nat.le_add_left ..

theorem determining {α : Type} {k : ℕ} {f : Solver → α}
    (tree : Request.Paid (askPrice pay) k f) (oracle : Solver) :
    ∃ xs : List Formula, (xs.map (price pay)).sum ≤ k ∧
      ∀ other, (∀ a ∈ xs, other (wire.put a) = oracle (wire.put a)) →
        f (ask other) = f (ask oracle) := by
  obtain ⟨xs,hx,same⟩ := tree.transcript (ask oracle)
  refine ⟨xs.map question,?_,?_⟩
  · rw [List.map_map]
    refine (List.sum_le_sum ?_).trans hx
    intro r _
    rw [Request.fee,askPrice,read]
    exact Nat.le_add_left ..
  · intro other agree
    apply same
    intro r hr
    simp only [ask,read]
    exact agree _ (List.mem_map_of_mem hr)

/-- One list of actual integer formulas suffices to replay the whole
prefix. Costs include the one-bit replies and all retained checks. -/
theorem transcript (q : Query) (n : ℕ) (oracle : Solver) (rates : Rates pay P Q) :
    ∃ xs : List Formula, (xs.map (price pay)).sum ≤
        Request.solverCost q P n + Request.checkCost q Q n ∧
      ∀ other, (∀ a ∈ xs, other (wire.put a) = oracle (wire.put a)) →
        run q n other = run q n oracle := by
  obtain ⟨xs,hx,same⟩ := determining (Request.log_paid q n rates.ask) oracle
  let ys := (Request.log q n (ask oracle)).flatten
  have hy := Request.check_paid q n (ask oracle) rates.check
  refine ⟨xs ++ ys.map (violation q),?_,?_⟩
  · rw [List.map_append,List.sum_append,List.map_map]
    exact Nat.add_le_add hx ((List.sum_le_sum (fun d _ => check_le pay q d)).trans hy)
  · intro other agree
    have eq := same other (fun r hr => agree _ (List.mem_append_left _ hr))
    unfold run Request.scan
    rw [eq]
    apply List.find?_congr
    intro d hd
    have ans := agree (violation q d) (List.mem_append_right _ (List.mem_map_of_mem hd))
    simp only [Request.verify,check,read,ans]

end ThreeBody.EndpointDiscovery.Signs
