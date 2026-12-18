module

public import ThreeBody.EndpointHullGrid

/-! Query-only prefixes. The cap, depth, radius exponent, jet order
and tensor degree all run from zero. No feature tables are supplied. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Hull
open BlockArc BlockCheck Storage Signs Polynomial EndpointDomain
open BlockLearn.Binary (query)
open Patterns (first first_hit first_source Reads Attempt)
open Request (Solver)

def scan (q : Query) (n : ℕ) : Attempt :=
  first (fun a => first (fun m => first (fun r => first (fun t => first
    (fun d => trial (grid m r t d a) q a) (a+1)) (a+1)) (a+1)) (a+1)) (n+1)

def Witness (q : Query) (k : ℕ) :=
  ∃ a ≤ k, ∃ m ≤ a, ∃ r ≤ a, ∃ t ≤ a, ∃ d ≤ a, ∃ U z,
    Margin (grid m r t d a) U q z ∧ ∀ i, BlockLearn.Bits a (z i)

variable {q : Query} {n k : ℕ} {o : Solver} {e : Data}

theorem source (hit : scan q n o = some e) :
    ∃ a ≤ n, ∃ m ≤ a, ∃ r ≤ a, ∃ t ≤ a, ∃ d ≤ a,
      trial (grid m r t d a) q a o = some e := by
  obtain ⟨a,ha,h⟩ := first_source hit
  obtain ⟨m,hm,h⟩ := first_source h
  obtain ⟨r,hr,h⟩ := first_source h
  obtain ⟨t,ht,h⟩ := first_source h
  obtain ⟨d,hd,h⟩ := first_source h
  exact ⟨a,by omega,m,by omega,r,by omega,t,by omega,d,by omega,h⟩

theorem accepted (ok : Answers o) (hit : scan q n o = some e) : Pass q e ∧
    Correct q.input q.T q.p (fun i => (e.answer i:ℝ)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,win⟩ := source hit
  unfold trial at win
  split at win
  · exact sound ok win
  · contradiction

theorem recover (ok : Answers o) (h : Witness q k) : ∃ e, scan q k o = some e := by
  obtain ⟨a,ha,m,hm,r,hr,t,ht,d,hd,U,z,margin,sz⟩ := h
  apply first_hit (Nat.lt_succ_of_le ha)
  apply first_hit (Nat.lt_succ_of_le hm)
  apply first_hit (Nat.lt_succ_of_le hr)
  apply first_hit (Nat.lt_succ_of_le ht)
  apply first_hit (Nat.lt_succ_of_le hd)
  have yes : gate q ((grid m r t d a).plan.data [] 0) = true := by
    refine (gate_iff ..).mpr ⟨margin.mass,margin.apart,?_⟩
    rw [step,Patterns.depth]
    exact margin.safe
  rw [trial,ite_eq_left yes]
  exact ⟨_,(success ok margin sz).1⟩

private theorem batch {w v n : ℕ} {f : ℕ → Attempt}
    (h : ∀ i ≤ n, Reads w v (f i)) {j : ℕ} (le : j ≤ n) :
    Reads w ((n+1)*v) (first f (j+1)) :=
  (Patterns.read_first fun i hi => h i (by omega)).mono
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ le))

def attempts : ℕ[X] :=
  (X+1)*((X+1)*((X+1)*((X+1)*((X+1)*count.comp budget))))

theorem uniform (q : Query) (le : query.len q + n ≤ k) :
    Reads ((words.comp budget).eval k) (attempts.eval k) (scan q n) ∧
    ∀ o e, scan q n o = some e → recordWire.len e ≤ (dataCost.comp budget).eval k := by
  have one {a m r t d : ℕ} (ha : a ≤ k) (hm : m ≤ k) (hr : r ≤ k) (ht : t ≤ k) (hd : d ≤ k) :=
    trial_cost (fits (q := q) (by omega) hm hr ht hd ha) (h := a) (le_trans (by omega) (cap k))
  simp only [attempts,eval_comp,eval_mul,eval_add,eval_X,eval_one]
  constructor
  · refine batch (fun a ha => ?_) (show n ≤ k by omega)
    refine batch (fun m hm => ?_) ha
    refine batch (fun r hr => ?_) ha
    refine batch (fun t ht => ?_) ha
    exact batch (fun d hd => (one ha hm hr ht hd).1) ha
  · intro u e hit
    obtain ⟨a,ha,m,hm,r,hr,t,ht,d,hd,win⟩ := source hit
    have b : a ≤ k := by omega
    exact (one b (hm.trans b) (hr.trans b) (ht.trans b) (hd.trans b)).2 u e win

theorem first_acceptance :
    ∃ W N S : ℕ[X], ∀ {q k o}, Answers o → Witness q k →
      let u := query.len q + k
      ∃ n ≤ k, (∀ i < n, scan q i o = none) ∧
        Reads (W.eval u) (N.eval u) (scan q n) ∧
        ∃ e, scan q n o = some e ∧ recordWire.len e ≤ S.eval u ∧ Pass q e ∧
          Correct q.input q.T q.p (fun i => (e.answer i:ℝ)) := by
  classical
  refine ⟨words.comp budget,attempts,dataCost.comp budget,?_⟩
  intro q k o ok h u
  obtain ⟨_,hit⟩ := recover ok h
  have ex : ∃ n, scan q n o ≠ none := ⟨k,by rw [hit]; simp⟩
  have le : Nat.find ex ≤ k := Nat.find_min' ex (by rw [hit]; simp)
  obtain ⟨e,win⟩ := Option.ne_none_iff_exists'.mp (Nat.find_spec ex)
  obtain ⟨tree,len⟩ := uniform q (Nat.add_le_add_left le (query.len q))
  exact ⟨_,le,fun i hi => not_not.mp (Nat.find_min ex hi),tree,e,win,len o e win,accepted ok win⟩

end ThreeBody.EndpointDiscovery.Hull
