module
public import ThreeBody.EndpointScheduler

/-! TB-119. A successful block attempt returns only its 18 rational
coordinates. On rejection run a second bounded program at this index. -/
@[expose] public section
namespace ThreeBody.EndpointTensor.Machine
open BlockArc BlockLearn BlockLearn.Binary Wire BlockCheck Polynomial Code

abbrev Job := ℕ × Query
def jobs {ι : Type} (x : ι → Job) : Scope ι :=
  ⟨_,Trial.request,Scan.unary.pair Scan.query,x⟩

variable {ι : Type} {x : ι → Job} {v u : ι → Tape}
theorem flag (b : Bool) (h : Pass u v) : Pass u (fun i => b::v i) := by
  obtain ⟨a,p,r⟩ := h
  refine ⟨a.seq (push .src b),p+1,fun i => ?_⟩
  rw [eval_add,eval_one,List.length_cons]
  exact ⟨Nat.succ_le_succ (r i).1,(r i).2.seq (fun _ _ _ => write .src b _)⟩

theorem choose {P : ι → Prop} [DecidablePred P] (test : (jobs x).Checks P)
    (yes : Pass (fun i : Subtype P => (jobs x).word i.val) (fun i => v i.val))
    (no : Pass (jobs x).word u) (miss : ∀ i, ¬P i → u i = v i) :
    Pass (jobs x).word v := by
  have input := Scope.Has.pair test (jobs x).start
  obtain ⟨a,p,h⟩ := yes
  obtain ⟨b,q,k⟩ := no
  refine Pass.seq input ⟨pop .src (fun r => if r then a else b),1+p+q,fun i => ?_⟩
  change _ ≤ (1+p+q).eval (bit.put (decide (P i)) ++ (jobs x).word i).length ∧
    Acts _ (bit.put (decide (P i)) ++ (jobs x).word i) _
      ((1+p+q).eval (bit.put (decide (P i)) ++ (jobs x).word i).length)
  rw [eval_add,eval_add,eval_one,List.length_append]
  have le := Nat.le_add_left ((jobs x).word i).length (bit.put (decide (P i))).length
  have l := Engine.monotone p le
  have m := Engine.monotone q le
  by_cases e : P i
  · have z := h ⟨i,e⟩
    dsimp only at z
    refine ⟨z.1.trans (by omega),fun s y n => ?_⟩
    rw [decide_eq_true e]
    exact Runs.mono (Code.read (b := true) (x' := (jobs x).word i ++ y) rfl
      (z.2 s y n)) (by rw [decide_eq_true e] at l; omega)
  · rw [← miss i e]
    refine ⟨(k i).1.trans (by omega),fun s y n => ?_⟩
    rw [decide_eq_false e]
    exact Runs.mono (Code.read (b := false) (x' := (jobs x).word i ++ y) rfl
      ((k i).2 s y n)) (by rw [decide_eq_false e] at m; omega)

theorem payload : Fast Trial.data answers (fun x => (Trial.build x).answer) := by
  have hdr := (Trial.writes Trial.header).append (Trial.from_traces Trial.traces)
  have inp := Trial.writes (Fast.snd (Budget.setup_scan.pair Scan.unary) query)
  obtain ⟨a,p,t⟩ := Trial.roundedReadout
  obtain ⟨b,r,k⟩ := (inp.append hdr).thenRun (p := p) t
  obtain ⟨Q,h⟩ := Trial.size
  refine Fast.ofActs (a := b) (Q+r) ?_ ?_
  · intro x
    rw [eval_add]
    apply le_trans _ ((h x).trans (Nat.le_add_right ..))
    rw [len,len,Trial.split,List.length_append,List.length_append]
    exact (Nat.le_add_left ..).trans (Nat.le_add_left ..)
  · intro x; rw [eval_add]; exact (k x).mono (Nat.le_add_left ..)

def race (g : AttemptFn) (q : Query) (i : ℕ) :=
  if Trial.accepted (i,q) then some (Search.trial q i).answer else g q i

theorem race_run {g : AttemptFn} (fallback : Pass Trial.request.put (packet g)) :
    Pass Trial.request.put (packet (race g)) := by
  have ok := Trial.decide_fast (Trial.constructor (Trial.from_traces Trial.traces)
    Trial.roundedReadout) Trial.checked_program
  have v : Fast Trial.request answers (fun x => (Search.trial x.2 x.1).answer) :=
    (payload.comp Budget.input).congr fun x => congrArg Candidate.answer (Trial.agrees x)
  have test : (jobs (id : Job → Job)).Checks (fun x => Trial.accepted x = true) :=
    Scope.Checks.ofBool ((jobs id).start.map ok)
  refine choose (v := packet (race g)) test ?_ fallback ?_
  · refine (flag true (Pass.fast v Subtype.val)).congr (fun _ => rfl) ?_
    intro i
    simp only [packet,race,i.property,↓reduceIte,Option.map_some,Link.packet]
  · rintro ⟨j,q⟩ no
    simp [packet,race,no]

end ThreeBody.EndpointTensor.Machine
