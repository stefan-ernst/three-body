module
public import ThreeBody.BlockStencil

/-! TB-70. Fixed-size data at the interface to column sampling.
The two evaluations are made by the machine, not supplied at launch. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary
open Wire BlockArc BlockCheck

abbrev Snapshot := Query × (ℕ × ℕ) × Start × Start
def snapshot : Wire Snapshot :=
  query.pair (Budget.two.pair (state.pair state))
def answers := rat.indexed physicalIndex

namespace Snapshot

def ofCandidate (q : Query) (a : Candidate) : Snapshot :=
  (q,(a.n,a.d),a.sample 0,a.sample |q.T|)

theorem two : Scan Budget.two := Scan.unary.pair Scan.unary
theorem scan : Scan snapshot :=
  Scan.query.pair (two.pair (state_scan.pair state_scan))
theorem input : Fast snapshot query Prod.fst :=
  Fast.fst Scan.query (two.pair (state_scan.pair state_scan))
theorem header : Fast snapshot Budget.two (fun x => x.2.1) :=
  (Fast.fst two (state_scan.pair state_scan)).comp
    (Fast.snd Scan.query (Budget.two.pair (state.pair state)))
theorem samples : Fast snapshot (state.pair state) (fun x => x.2.2) :=
  (Fast.snd two (state.pair state)).comp
    (Fast.snd Scan.query (Budget.two.pair (state.pair state)))
theorem start (i : Coord) : Fast snapshot rat (fun x => x.2.2.1 i) :=
  (Fast.atIndex Scan.rat number i).comp ((Fast.fst state_scan state_scan).comp samples)
theorem stop (i : Coord) : Fast snapshot rat (fun x => x.2.2.2 i) :=
  (Fast.atIndex Scan.rat number i).comp ((Fast.snd state_scan state).comp samples)

theorem horizon : Fast snapshot rat (fun x => 2^x.2.1.1 / 2^x.2.1.2) := by
  have n := (Fast.fst Scan.unary Scan.unary).comp header
  have d := (Fast.snd Scan.unary unary).comp header
  exact (Fast.powTwo.comp n).qdiv (Fast.powTwo.comp d) scan

def rounded (x : Snapshot) : Answer := fun i => chop (x.1.p+4) (x.2.2.2 (.inl i))

theorem read : Fast snapshot answers rounded := by
  have p := Input.precision.comp input
  have t := Fast.succ.comp (Fast.succ.comp (Fast.succ.comp (Fast.succ.comp p)))
  apply Fast.tabIndex scan physicalIndex
  intro i
  exact (Fraction.chopped.comp (t.pair (stop (.inl i)) scan)).congr fun _ => rfl

end Snapshot

abbrev Info := (ℚ × ℚ × ℚ × ℚ × ℚ) × Answer
abbrev Report := Snapshot × Info × Bool
def info : Wire Info := Budget.scalars.pair answers
def report : Wire Report := snapshot.pair (info.pair bit)

namespace Report
def ofCandidate (q : Query) (a : Candidate) : Report :=
  (Snapshot.ofCandidate q a,((a.r,a.δ,a.M,a.ε,a.B),a.answer),
    decide (a.cores.passes q.m q.σ a.rate a.r a.M a.ε a.B))

theorem scalarScan : Scan Budget.scalars :=
  Scan.rat.pair (Scan.rat.pair (Scan.rat.pair Fraction.scan))
theorem answerScan : Scan answers := Fast.indexed_scan Scan.rat physicalIndex
theorem infoScan : Scan info := scalarScan.pair answerScan
theorem scan : Scan report := Snapshot.scan.pair (infoScan.pair Scan.bit)
theorem snap : Fast report snapshot Prod.fst :=
  Fast.fst Snapshot.scan (infoScan.pair Scan.bit)
theorem input : Fast report query (fun x => x.1.1) := Snapshot.input.comp snap
theorem rest : Fast report (info.pair bit) Prod.snd :=
  Fast.snd Snapshot.scan (info.pair bit)
theorem data : Fast report info (fun x => x.2.1) := (Fast.fst infoScan Scan.bit).comp rest
theorem flag : Fast report bit (fun x => x.2.2) := (Fast.snd infoScan bit).comp rest
theorem output (i : Physical) : Fast report rat (fun x => x.2.1.2 i) :=
  (Fast.atIndex Scan.rat physicalIndex i).comp ((Fast.snd scalarScan answers).comp data)
theorem scalars : Fast report Budget.scalars (fun x => x.2.1.1) :=
  (Fast.fst scalarScan answerScan).comp data
theorem radius : Fast report rat (fun x => x.2.1.1.1) :=
  (Fast.fst Scan.rat (Scan.rat.pair (Scan.rat.pair Fraction.scan))).comp scalars
theorem remaining : Fast report (rat.pair (rat.pair Fraction.qq)) (fun x => x.2.1.1.2) :=
  (Fast.snd Scan.rat (rat.pair (rat.pair Fraction.qq))).comp scalars
theorem delta : Fast report rat (fun x => x.2.1.1.2.1) :=
  (Fast.fst Scan.rat (Scan.rat.pair Fraction.scan)).comp remaining
theorem last : Fast report (rat.pair Fraction.qq) (fun x => x.2.1.1.2.2) :=
  (Fast.snd Scan.rat (rat.pair Fraction.qq)).comp remaining
theorem bound : Fast report rat (fun x => x.2.1.1.2.2.1) :=
  (Fast.fst Scan.rat Fraction.scan).comp last
theorem epsilon : Fast report rat (fun x => x.2.1.1.2.2.2.1) :=
  Fraction.x.comp ((Fast.snd Scan.rat Fraction.qq).comp last)
theorem defect : Fast report rat (fun x => x.2.1.1.2.2.2.2) :=
  Fraction.y.comp ((Fast.snd Scan.rat Fraction.qq).comp last)

end Report
end ThreeBody.BlockLearn.Binary
