module

public import ThreeBody.EndpointRestrictedRules
public import ThreeBody.EndpointJetSeeds

/-! TB-108. A query-only decision tree, including failed degree trials.
The height cap on the hidden generators pays for the equation mask.
Computing a short subbasis is not charged by the decision tree. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Restricted
open BlockArc BlockCheck EndpointDomain Signs Hull Polynomial
open Patterns (Reads Attempt first first_hit first_source read_first)
open Request (Solver)
open BlockLearn.Binary (query)

variable {q : Query} {o : Solver} {e : Data} {n d k : ℕ}

def batch (q : Query) (n d : ℕ) : Attempt :=
  fun o => Hull.scan q n (restrict (mask q d) o)

def scan (q : Query) (n : ℕ) : Attempt :=
  first (fun i => first (batch q i) (i+1)) (n+1)

theorem hit (le : d ≤ n)
    (found : ∃ e, Hull.scan q n (restrict (mask q d) o) = some e) :
    ∃ e, scan q n o = some e := by
  apply first_hit (Nat.lt_succ_self n)
  apply first_hit (Nat.lt_succ_of_le le)
  exact found

theorem source (win : scan q n o = some e) :
    ∃ i ≤ n, ∃ d ≤ i,
      Hull.scan q i (restrict (mask q d) o) = some e := by
  obtain ⟨i,hi,h⟩ := first_source win
  obtain ⟨d,hd,h⟩ := first_source h
  exact ⟨i,by omega,d,by omega,h⟩

theorem accepted (ok : Answers o) (win : scan q n o = some e) :
    ∃ d ≤ n, wire.len (mask q d) ≤ maskCost.eval d ∧ Equations.Relative q e (zone q d) ∧
      Correct q.input q.T q.p (fun i => (e.answer i:ℝ)) := by
  obtain ⟨i,hi,d,hd,h⟩ := source win
  obtain ⟨_,_,_,_,_,_,_,_,_,_,trialHit⟩ := Hull.source h
  unfold trial at trialHit
  split at trialHit
  · simp only [Hull.run] at trialHit
    split at trialHit
    · contradiction
    rename_i no
    obtain rfl := Option.some.inj trialHit
    have t := (accepts ok q d _).mp no
    exact ⟨d,hd.trans hi,mask_size q d,t,(Equations.certified (strengthen t)).sound⟩
  · contradiction

/-- One extra conjunction on each branch. A continuation only has
to be handled on the (possibly smaller) range of its new prefix. -/
theorem pullback {α : Type} {f : Solver → α} {w : ℕ} (tree : Reads w n f)
    (a : Formula) (le : wire.len a ≤ k) :
    Reads (k+w+4) n (fun o => f (restrict a o)) := by
  induction tree with
  | pure => exact .pure _
  | ask u fit =>
    simp only [ask]
    apply Reads.ask
    have sa : Sized 0 (C k) a := by simpa [Sized] using le
    have su : Sized 0 (C w) u := by simpa [Sized] using fit
    simpa only [Sized,Sized.join,eval_add,eval_C,eval_ofNat] using sa.both su
  | seq g _ _ ih rest =>
    refine Reads.seq (fun x o => g x (restrict a o)) ih ?_
    rintro _ ⟨o,rfl⟩
    exact rest _ ⟨restrict a o,rfl⟩

def widthCost := maskCost + words.comp budget + 4
def countCost := (X+1)*((X+1)*attempts)

theorem uniform (q : Query) (le : query.len q + n ≤ k) :
    Reads (widthCost.eval k) (countCost.eval k) (scan q n) ∧
    ∀ o e, scan q n o = some e → Storage.recordWire.len e ≤ (dataCost.comp budget).eval k := by
  constructor
  · simp only [widthCost,countCost,eval_add,eval_mul,eval_X,eval_one,eval_ofNat]
    apply Reads.mono _ (Nat.mul_le_mul_right _ (show n+1 ≤ k+1 by omega))
    apply read_first
    intro i hi
    apply Reads.mono _ (Nat.mul_le_mul_right _ (show i+1 ≤ k+1 by omega))
    apply read_first
    intro j hj
    exact pullback (Hull.uniform q (n := i) (k := k) (by omega)).1 _
      ((mask_size q j).trans (BlockLearn.Binary.Engine.monotone maskCost (by omega)))
  · intro u e win
    obtain ⟨i,hi,_,_,h⟩ := source win
    exact (Hull.uniform q (n := i) (k := k) (by omega)).2 _ _ h

/-- Every old margin witness works for every degree trial. In
particular this applies to the local signed witnesses at any depth. -/
theorem baseline (ok : Answers o) (w : Witness q k) (d : ℕ) :
    ∃ e, scan q (max d k) o = some e := by
  obtain ⟨a,ha,m,hm,r,hr,t,ht,f,hf,A,z,p,small⟩ := w
  let c := grid m r t f a
  let E : Targets := fun l => Hull.outer c.features c.height (A l)
  have b : Bounds (zone q d) c q A E z := by
    refine ⟨?_,p.unit,fun _ _ _ _ _ _ h => h⟩
    exact ⟨p.mass,p.apart,p.safe,p.launch,
      fun x vx hx => p.room x ⟨vx.1,hx⟩,
      fun j lt x vx hx => p.nest j lt x ⟨vx.1,hx⟩,
      fun j lt x y vx vy hx hy => p.middle j lt x y ⟨vx.1,hx⟩ ⟨vy.1,hy⟩,
      fun j lt x y w vx vy vw hx hy hw =>
        p.double j lt x y w ⟨vx.1,hx⟩ ⟨vy.1,hy⟩ ⟨vw.1,hw⟩,
      fun x y vx hx vy => p.base x y ⟨vx.1,hx⟩ vy.1,
      fun y vy hy => p.last y ⟨vy.1,hy⟩⟩
  apply hit (d := d) (by omega)
  apply first_hit (j := a) (by omega)
  apply first_hit (Nat.lt_succ_of_le hm)
  apply first_hit (Nat.lt_succ_of_le hr)
  apply first_hit (Nat.lt_succ_of_le ht)
  apply first_hit (Nat.lt_succ_of_le hf)
  exact b.recover (fun _ h => h) ok small

def Result (q : Query) (o : Solver) (a : ℕ) :=
    let u := query.len q + a
    ∃ n ≤ a, (∀ i < n, scan q i o = none) ∧
      Reads (widthCost.eval u) (countCost.eval u) (scan q n) ∧
      ∃ e, scan q n o = some e ∧ Storage.recordWire.len e ≤ (dataCost.comp budget).eval u ∧
        ∃ j ≤ n, wire.len (mask q j) ≤ maskCost.eval j ∧ Equations.Relative q e (zone q j) ∧
          Correct q.input q.T q.p (fun i => (e.answer i:ℝ))

variable {m t r D₀ H N h l : ℕ} {A E : Targets} {z : Answer}

theorem from_zone {K : Z → Prop} (ok : Answers o) (sub : ∀ x, zone q d x → K x)
    (rules : Rules K q m t (2^r) A E z)
    (ans : ∀ i, BlockLearn.Bits h (z i)) (pos : 0 < N)
    (cube : ∀ l x y, A l x y → ‖x‖ ≤ 2^r ∧ ‖y‖ ≤ 2^r)
    (sep : Separated K r D₀ H N A E) :
    Result q o (max d (allowance m r t D₀ H N h)) := by
  classical
  let a := max d (allowance m r t D₀ H N h)
  obtain ⟨_,win⟩ := hit (n := a) (d := d) (q := q) (le_max_left ..)
    (recover ok sub rules ans pos cube sep (le_max_right ..))
  have ex : ∃ n, scan q n o ≠ none := ⟨a,by rw [win]; simp⟩
  have le : Nat.find ex ≤ a := Nat.find_min' ex (by rw [win]; simp)
  obtain ⟨e,yes⟩ := Option.ne_none_iff_exists'.mp (Nat.find_spec ex)
  obtain ⟨tree,len⟩ := uniform q (Nat.add_le_add_left le (query.len q))
  exact ⟨_,le,fun i hi => not_not.mp (Nat.find_min ex hi),tree,e,yes,len o e yes,accepted ok yes⟩

/-- Neither the cofactor system nor the targets nor their separators
are inputs to the prefix. Degree caps are tried from zero. -/
theorem first_acceptance (ok : Answers o) (g : Fin l → LocalPoly) (U : Fin l → Fin l → LocalPoly)
    (short : ∀ i, Storage.Short d d (g i)) (mult : ∀ i j, (U i j).totalDegree ≤ d)
    (pin : ∀ i, MvPolynomial.aeval (EndpointRelation.start q) (g i) = 0)
    (law : ∀ i, MvPolynomial.mkDerivation ℚ (vector q.m q.T) (g i) = ∑ j, U i j * g j)
    (rules : Rules (fun x => ∀ i, MvPolynomial.aeval x (g i) = 0) q m t (2^r) A E z)
    (ans : ∀ i, BlockLearn.Bits h (z i)) (pos : 0 < N)
    (cube : ∀ l x y, A l x y → ‖x‖ ≤ 2^r ∧ ‖y‖ ≤ 2^r)
    (sep : Separated (fun x => ∀ i, MvPolynomial.aeval x (g i) = 0) r D₀ H N A E) :
    Result q o (max d (allowance m r t D₀ H N h)) := by
  have inc := Equations.captures g U (fun i => (short i).degree) mult pin law
  exact from_zone ok (d := d) (fun _ hx i => hx _ ⟨inc i,short i⟩) rules ans pos cube sep

/-- Only seed heights count. Intermediate derivatives and multipliers
contribute their degrees, not their coefficient heights. -/
theorem from_prefixes (ok : Answers o) (g : Fin l → LocalPoly) (length : Fin l → ℕ)
    (U : ∀ i, Fin (length i+1) → LocalPoly)
    (closed : ∀ i, JetSeeds.Closes q (g i) (length i) (U i))
    (short : ∀ i, Storage.Short d d (g i)) (le : JetSeeds.budget q g U ≤ d)
    (rules : Rules (fun x => ∀ i, MvPolynomial.aeval x (g i) = 0) q m t (2^r) A E z)
    (ans : ∀ i, BlockLearn.Bits h (z i)) (pos : 0 < N)
    (cube : ∀ l x y, A l x y → ‖x‖ ≤ 2^r ∧ ‖y‖ ≤ 2^r)
    (sep : Separated (fun x => ∀ i, MvPolynomial.aeval x (g i) = 0) r D₀ H N A E) :
    Result q o (max d (allowance m r t D₀ H N h)) :=
  from_zone ok (d := d) (fun _ hx i => hx _ ⟨JetSeeds.seeds closed le _ i,short i⟩)
    rules ans pos cube sep

end ThreeBody.EndpointDiscovery.Restricted
