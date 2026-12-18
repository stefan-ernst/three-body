module
public import ThreeBody.BlockSnapshot

/-! TB-70. Run the scalar gates and compare their conjunction with the
actual TB-69 check. No assumption of a successful or physical trial. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Report
open Wire BlockArc BlockCheck

abbrev allowed (x : Report) : Prop :=
  let q := x.1.1
  let H := (2:ℚ)^x.1.2.1.1 / 2^x.1.2.1.2
  let (r,δ,M,ε,B) := x.2.1.1
  |q.T| ≤ H ∧ 0 < r ∧ r ≤ q.tolerance ∧
    0 ≤ δ ∧ 0 ≤ M ∧ 0 ≤ ε ∧ 0 ≤ B ∧ 2*(M*δ+H*(ε*r+M*B)) < r

abbrev initial (x : Report) : Prop :=
  let q := x.1.1
  let y := x.1.2.2.1
  let δ := x.2.1.1.2.1
  ((∀ i, 0 < q.m i) ∧ (∀ i j, i ≠ j → 0 < q.square i j)) ∧
    (∀ i, |physical q.x q.v i - y (.inl i)| ≤ δ) ∧
    (∀ e, bracket (q.square (left e) (right e)) (y (.inr e)) δ)

abbrev accurate (x : Report) : Prop :=
  ∀ i, |x.1.2.2.2 (.inl i) - x.2.1.2 i| ≤ x.1.1.tolerance

def accept (x : Report) : Bool :=
  decide (allowed x ∧ initial x ∧ accurate x ∧ x.2.2 = true)

theorem agrees (q : Query) (a : Candidate) :
    accept (ofCandidate q a) = (check q a).isSome := by
  apply Bool.eq_iff_iff.mpr
  simp only [accept,decide_eq_true_eq,check,Option.isSome_iff_exists]
  split
  · rename_i h
    obtain ⟨b,⟨m,d,p,r⟩,t,c⟩ := h
    exact iff_of_true ⟨b,⟨⟨m,d⟩,p,r⟩,t,decide_eq_true c⟩ ⟨_,rfl⟩
  · rename_i h
    refine iff_of_false ?_ (by simp)
    rintro ⟨b,⟨⟨m,d⟩,p,r⟩,t,c⟩
    exact h ⟨b,⟨m,d,p,r⟩,t,of_decide_eq_true c⟩

theorem zero : Fast report rat (fun _ => 0) := Fast.const scan rat 0
theorem tolerance : Fast report rat (fun x => x.1.1.tolerance) := Input.tolerance.comp input

theorem cost : Fast report bit (fun x => decide (allowed x)) := by
  have h := Snapshot.horizon.comp snap
  have t := Fraction.absolute.comp (Input.date.comp input)
  have u := (epsilon.qmul radius scan).qadd (bound.qmul defect scan) scan
  have z := (bound.qmul delta scan).qadd (h.qmul u scan) scan
  have e := ((Fast.const scan rat 2).qmul z scan).qlt radius scan
  exact Fast.both (t.qle h scan) (Fast.both (zero.qlt radius scan)
    (Fast.both (radius.qle tolerance scan) (Fast.both (zero.qle delta scan)
      (Fast.both (zero.qle bound scan) (Fast.both (zero.qle epsilon scan)
        (Fast.both (zero.qle defect scan) e scan) scan) scan) scan) scan) scan) scan

theorem edge (e : Body) : Fast report bit (fun x =>
    decide (bracket (x.1.1.square (left e) (right e)) (x.1.2.2.1 (.inr e)) x.2.1.1.2.1)) := by
  have d := (Input.square (left e) (right e)).comp input
  have w := (Snapshot.start (.inr e)).comp snap
  have hi := w.qadd delta scan
  have lo := zero.qmax (w.qsub delta scan) scan
  have one := Fast.const scan rat 1
  have l := ((Fraction.square.comp lo).qmul d scan).qle one scan
  have r := one.qle ((Fraction.square.comp hi).qmul d scan) scan
  unfold bracket
  exact Fast.both (zero.qle hi scan) (Fast.both l r scan) scan

theorem launch : Fast report bit (fun x => decide (initial x)) := by
  dsimp only [initial]
  refine Fast.both (Input.ordinary.comp input) (Fast.both ?_ ?_ scan) scan
  · apply Fast.all scan
    intro i
    have d := ((Input.phys i).comp input).qsub ((Snapshot.start (.inl i)).comp snap) scan
    exact (Fraction.absolute.comp d).qle delta scan
  · exact Fast.all scan edge

theorem rounded : Fast report bit (fun x => decide (accurate x)) := by
  apply Fast.all scan
  intro i
  have d := ((Snapshot.stop (.inl i)).comp snap).qsub (output i) scan
  exact (Fraction.absolute.comp d).qle tolerance scan

theorem gates : Fast report bit accept := by
  have pass : Fast report bit (fun x => decide (x.2.2 = true)) :=
    flag.congr fun x => by simp
  exact Fast.both cost (Fast.both launch (Fast.both rounded pass scan) scan) scan

end ThreeBody.BlockLearn.Binary.Report
