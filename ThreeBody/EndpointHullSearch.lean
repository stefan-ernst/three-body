module

public import ThreeBody.EndpointHullRules

/-! TB-108. Simultaneous determinant exchange for every endpoint
predicate. After a pivot, recheck every rule: an old enclosure
can shrink. The sum of the pivot counts nevertheless increases. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.Hull
open BlockArc BlockCheck EndpointDomain Patterns Signs
open Request (Solver)

variable {b : ℕ} (c : Job b) (q : Query) (o : Solver)

def Job.limit := 2*(c.m+1)*(b*b+c.height*b)
def Job.spent (s : Bank b) := ∑ k ∈ c.plan.keys.toFinset, (s k).used

def find (s : Bank b) :=
  c.plan.keys.find? fun k => askBit o (gap q (c.data s 0) k)

def sample (s : Bank b) (k : Key) :=
  (locate o (fun i => pair 0 (slot k) (c.features i)) (precision b c.height)
    (List.finRange b) (gap q (c.data s 0) k)).2

def replace (s : Bank b) (k : Key) (r : BlockLearn.Row b) :=
  match BlockLearn.pick ((s k).solve r) with
  | none => s
  | some j => Function.update s k ((s k).replace r j none)

def loop : ℕ → Bank b → Bank b
  | 0,s => s
  | n+1,s =>
    match find c q o s with
    | none => s
    | some k => loop n (replace s k (sample c q o s k))

def train := loop c q o (c.limit+1) fun _ => BlockLearn.Table.initial c.height none

def proposal (h : ℕ) :=
  let s := train c q o
  c.data s (select q (c.data s 0) o h)

def run (h : ℕ) : Option Data :=
  let d := proposal c q o h
  if askBit o (violation q d) then none else some d

variable {c q o} {s : Bank b} {U : Targets} {z : Answer} {k : Key}

theorem GoodBank.limit (g : GoodBank c U s) : c.spent s ≤ c.limit := by
  apply (Finset.sum_le_card_nsmul _ _ _ (fun i _ => BlockLearn.Table.limit (g i).basis)).trans
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans_eq c.plan.key_count)

variable {α : Type} {π : α → Point}

structure Training (π : α → Point) (c : Job b) (U : Targets) (q : Query) : Prop where
  unit : ∀ k x y, U k x y → ∀ i, |φ c.features x y i| ≤ 1
  required : ∀ {s}, GoodBank c U s → ∀ k : Key, k.1 ≤ c.m → ∀ v,
    meaning (π v) (need q (c.data s 0) k) → U k (π v 0) (π v (slot k))

theorem advance_at (ok : AnswersAt π o) (m : Training π c U q) (g : GoodBank c U s)
    (found : find c q o s = some k) :
    let t := replace s k (sample c q o s k)
    GoodBank c U t ∧ c.spent t = c.spent s + 1 := by
  have mem : k ∈ c.plan.keys := List.mem_of_find?_eq_some found
  have le : k.1 ≤ c.m := (key_iff ..).mp mem
  have bit := List.find?_some found
  have sat : SatAt π (gap q (c.data s 0) k) := (ok _).mp bit
  let p := fun i => pair 0 (slot k) (c.features i)
  have eq (v : Point) (i) : val v (p i) = φ c.features (v 0) (v (slot k)) i := pair_eq ..
  have unit (v) (h : meaning (π v) (gap q (c.data s 0) k)) : ∀ i, |val (π v) (p i)| ≤ 1 := by
    intro i
    rw [eq]
    exact m.unit _ _ _ (m.required g k le v h.1) i
  obtain ⟨⟨v,hv⟩,small,rest⟩ := locate_at ok p (precision b c.height) (List.finRange b) _ sat unit
  obtain ⟨⟨req,no⟩,close⟩ := rest v hv
  let r := sample c q o s k
  have near : ∀ i, |φ c.features (π v 0) (π v (slot k)) i - BlockLearn.realRow r i| ≤
      BlockLearn.ulp (precision b c.height) := by
    intro i
    rw [← eq]
    exact close i (by simp)
  rw [neg_iff,table_iff,c.entry _ _ _ le] at no
  obtain ⟨j,piv⟩ := pivot_exists (g k) near no
  change GoodBank c U (replace s k r) ∧ c.spent (replace s k r) = _
  simp only [replace,piv]
  constructor
  · intro l
    by_cases e : l = k
    · subst l
      rw [Function.update_self]
      exact (g k).insert (m.required g k le v req) small near piv
    · rw [Function.update_of_ne e]
      exact g l
  · have inc (l : Key) :
        (Function.update s k ((s k).replace r j none) l).used =
          (s l).used + if l = k then 1 else 0 := by
      by_cases e : l = k
      · subst l; simp [BlockLearn.Table.replace]
      · simp [e]
    simp only [Job.spent,inc,Finset.sum_add_distrib,Finset.sum_ite_eq',
      List.mem_toFinset,mem,↓reduceIte]

theorem finish_at (ok : AnswersAt π o) (m : Training π c U q) (g : GoodBank c U s)
    (n : ℕ) (enough : c.limit < c.spent s + n) :
    let t := loop c q o n s
    GoodBank c U t ∧ ∀ k : Key, k.1 ≤ top (c.data t 0) → ¬ SatAt π (gap q (c.data t 0) k) := by
  induction n generalizing s with
  | zero => exact (enough.not_ge g.limit).elim
  | succ n ih =>
    rw [loop]
    cases h : find c q o s with
    | none =>
      refine ⟨g,fun k le sat => ?_⟩
      rw [Job.depth] at le
      exact List.find?_eq_none.mp h k ((key_iff ..).mpr le) ((ok _).mpr sat)
    | some k =>
      obtain ⟨good,inc⟩ := advance_at ok m g h
      exact ih good (by rw [inc]; omega)

theorem Margin.training (m : Margin c U q z) : Training id c U q :=
  ⟨m.unit,fun g => m.required g⟩

theorem advance (ok : Answers o) (m : Margin c U q z) (g : GoodBank c U s)
    (found : find c q o s = some k) :
    let t := replace s k (sample c q o s k)
    GoodBank c U t ∧ c.spent t = c.spent s + 1 :=
  advance_at ok m.training g found

theorem finish (ok : Answers o) (m : Margin c U q z) (g : GoodBank c U s)
    (n : ℕ) (enough : c.limit < c.spent s + n) :
    let t := loop c q o n s
    GoodBank c U t ∧ Closed q (c.data t 0) :=
  finish_at ok m.training g n enough

theorem generated (ok : Answers o) (m : Margin c U q z) :
    Pass q (c.data (train c q o) z) := by
  obtain ⟨g,cl⟩ := finish ok m (s := fun _ => BlockLearn.Table.initial c.height none)
    (fun _ => start) (c.limit+1) (by omega)
  exact m.pass g cl

theorem success (ok : Answers o) (m : Margin c U q z) {h : ℕ}
    (small : ∀ i, BlockLearn.Bits h (z i)) :
    run c q o h = some (proposal c q o h) ∧ Pass q (proposal c q o h) ∧
      Correct q.input q.T q.p (fun i => ((proposal c q o h).answer i:ℝ)) := by
  have pass : Pass q (proposal c q o h) := select_ok ok (generated ok m) small
  refine ⟨?_,pass,pass.certified.sound⟩
  exact ite_eq_right (fun bit => (violation_iff ..).mp ((ok _).mp bit) pass)

theorem sound (ok : Answers o) {d : Data} {h : ℕ} (hit : run c q o h = some d) :
    Pass q d ∧ Correct q.input q.T q.p (fun i => (d.answer i:ℝ)) := by
  simp only [run] at hit
  split at hit
  · contradiction
  rename_i no
  obtain rfl := Option.some.inj hit
  have pass : Pass q (proposal c q o h) := by
    by_contra bad
    exact no ((ok _).mpr ((violation_iff ..).mpr bad))
  exact ⟨pass,pass.certified.sound⟩

end ThreeBody.EndpointDiscovery.Hull
