module
public import ThreeBody.EndpointCompileRun
public import ThreeBody.EndpointGuardRun
public import ThreeBody.EndpointRace

/-! TB-119. Decode the cap and the three plan fields from one index.
The guard is tested only on the branch that passed the size check. -/
@[expose] public section
namespace ThreeBody.EndpointTensor.Machine
open BlockArc BlockLearn BlockLearn.Binary Wire BlockCheck EndpointSquare

def task (x : Job) := plan x.1.unpair.1 x.2.p
def price (q : Query) (a : Plan) := meter (scale q.m (a.h q)) a.d a.exponent a.n
def Ready (x : Job) := |(task x).h x.2| ≤ 1 ∧ price x.2 (task x) ≤ x.1.unpair.2
instance (x : Job) : Decidable (Ready x) := by unfold Ready; infer_instance

def fallback (q : Query) (i : ℕ) :=
  if Ready (i,q) then EndpointTensor.trial q i.unpair.1 else none

variable {ι : Type} (x : ι → Job)
theorem fields :
    let s := jobs x
    s.Has query (fun i => (x i).2) ∧
    s.Has unary (fun i => (x i).1.unpair.2) ∧
    s.Has unary (fun i => (task (x i)).box) ∧
    s.Has unary (fun i => (task (x i)).n) ∧
    s.Has unary (fun i => (task (x i)).d) ∧
    s.Has unary (fun i => (task (x i)).exponent) ∧
    s.Has rat (fun i => (task (x i)).h (x i).2) := by
  let s := jobs x
  have q := s.start.tail Scan.unary (v := query)
  have a := (s.start.head Scan.unary Scan.query).map Budget.unpair
  have b := (a.head Scan.unary Scan.unary).map Budget.unpair
  have c := (b.tail Scan.unary).map Budget.unpair
  have n := c.head Scan.unary Scan.unary
  exact ⟨q,a.tail Scan.unary,b.head Scan.unary Scan.unary,n,
    (c.tail Scan.unary).add (q.map Input.precision),(s.constant unary 2).mul (n.map Fast.succ),
    (q.map Input.date).qdiv (n.map Fast.powTwo)⟩

theorem ready_run : (jobs x).Checks (fun i => Ready (x i)) := by
  obtain ⟨a,b,_,n,d,e,h⟩ := fields x
  exact Scope.Checks.and ((h.map Fraction.absolute).apply₂ ((jobs x).constant rat 1) Fraction.le)
    (cap_run (scale_run a h) d e n b)

theorem evaluated (good : ∀ i, Ready (x i)) :
    (jobs x).Checks (fun i => (task (x i)).Test (x i).2) ∧
    (jobs x).Has answers (fun i => (task (x i)).result (x i).2) := by
  obtain ⟨a,b,box,n,d,e,h⟩ := fields x
  let A := fun i => task (x i)
  let q := fun i => (x i).2
  have tab := compile_run a h d e n (fun i => (good i).1) b (fun i => (good i).2)
  unfold level at tab
  obtain ⟨degree,table⟩ := unpack tab
  have start := d.apply₂ a Input.launch_fast
  have val : (jobs x).Has row (fun i => evaluate (A i) (q i)) :=
    read_run (D := fun i => order (A i).d (A i).exponent (A i).n)
      (t := fun i => compile (q i).m ((A i).h (q i)) (A i).d (A i).exponent (A i).n)
      degree table start
  have cnt := count_run n b fun i => (covers ..).2.2.trans (good i).2
  simp_rw [evaluate_eq] at val
  refine ⟨test_run (a := A) a box h d e cnt (val.tail state_scan),?_⟩
  exact Scope.Has.index physicalIndex fun j => (val.head state_scan state_scan).coord (.inl j)

theorem ready_packet (good : ∀ i, Ready (x i)) :
    Pass (jobs x).word (fun i => packet fallback (x i)) := by
  obtain ⟨ok,out⟩ := evaluated x good
  refine choose ok ?_ (flag false (Pass.refl _)) ?_
  · refine (flag true (Pass.pull out Subtype.val)).congr (fun _ => rfl) ?_
    intro i
    have pass := i.property
    unfold task at pass
    have unit := (good i.val).1
    unfold task at unit
    simp only [packet,fallback,good,↓reduceIte,EndpointTensor.trial_eq,task,
      unit,pass,and_self,Option.map_some,Link.packet]
  · intro i no
    unfold task at no
    simp only [packet,fallback,good,↓reduceIte,EndpointTensor.trial_eq,no,and_false,
      Option.map_none,Link.packet]
    rfl

theorem fallback_run : Pass Trial.request.put (packet fallback) := by
  refine choose (v := packet fallback) (ready_run (id : Job → Job))
    (ready_packet Subtype.val (fun i => i.property)) (flag false (Pass.refl _)) ?_
  rintro ⟨i,q⟩ no
  change ¬Ready (i,q) at no
  simp only [packet,fallback,no,↓reduceIte,Option.map_none,Link.packet]
  rfl

theorem implementation : ∃ (e : Engine) (P : Polynomial ℕ), BodyRuns (race fallback) e P :=
  link (race_run fallback_run)

end ThreeBody.EndpointTensor.Machine
