module
public import ThreeBody.BlockQuery
public import ThreeBody.BlockPack

/-! TB-70. Prepare exactly the 22 starts of `Setup.batch` from the
decoded trial. The dyadic perturbations are made after rounding. -/
@[expose] public section
namespace ThreeBody.BlockLearn.Binary.Trial
open Wire BlockArc BlockCheck

theorem input : Fast data query Prod.snd :=
  Fast.snd (Budget.setup_scan.pair Scan.unary) query

theorem setup : Fast data Budget.setup (fun x => x.1.1) :=
  (Fast.fst Budget.setup_scan Scan.unary).comp parameters

theorem pairFields : Fast data Budget.four
    (fun x => ((x.1.1.n,x.1.1.u),(x.1.1.depth,x.1.1.box))) := by
  have s := Scan.unary.pair Scan.unary
  have t := s.pair s
  have fields : Fast Budget.setup Budget.four
      (fun c => ((c.n,c.u),(c.depth,c.box))) := by
    obtain ⟨a,p,k⟩ := Fast.fst t t
    exact ⟨a,p,fun c => k (((c.n,c.u),(c.depth,c.box)),((c.d,c.A),(c.l,c.B)))⟩
  exact fields.comp setup

theorem precision : Fast data unary (fun x => x.1.1.u) := by
  have s := Scan.unary.pair Scan.unary
  exact (Fast.snd Scan.unary unary).comp ((Fast.fst s s).comp pairFields)

theorem degree : Fast data unary (fun x => x.1.1.D) :=
  ((Fast.mulConst 16).comp precision).congr fun _ => mul_comm ..

theorem increment : Fast data rat (fun x => x.1.1.increment) := by
  have e := Fast.succ.comp ((Fast.mulConst 6).comp precision)
  refine ((Fast.invShift (m := 1) (by decide)).comp e).congr ?_
  intro x; simp [Setup.increment,mul_comm]

theorem step : Fast data rat (fun x => x.1.1.step x.2) := by
  have d := (Fast.snd Scan.unary unary).comp header
  exact (Input.direction.comp input).qdiv (Fast.powTwo.comp d) scan

theorem center : Fast data state (fun x => BlockLearn.launch x.2 x.1.1.D) :=
  (Input.launch_fast.comp (degree.pair input scan)).congr fun _ => rfl

theorem shifted (j : Coord) : Fast data state (fun x => x.1.1.bump x.2 j) := by
  apply Fast.tabIndex scan number
  intro i
  have v := (Fast.atIndex Scan.rat number i).comp center
  have d : Fast data rat (fun x => (Pi.single j x.1.1.increment : Start) i) := by
    by_cases e : i = j
    · exact increment.congr fun x => by simp [e]
    · exact (Fast.const scan rat 0).congr fun x => by simp [e]
  exact v.qadd d scan

theorem stencil : Fast data (state.pair (state.indexed number))
    (fun x => (BlockLearn.launch x.2 x.1.1.D,x.1.1.bump x.2)) :=
  center.pair (Fast.tabIndex scan number shifted) scan

theorem clip : Fast (data.pair state) state (fun x => x.1.1.1.clip x.2) := by
  have s := scan.pair state_scan
  have box := (Fast.snd Scan.unary unary).comp
    ((Fast.snd (Scan.unary.pair Scan.unary) Budget.two).comp pairFields)
  have hi := Fast.powTwo.comp (box.comp (Fast.fst scan state_scan))
  have lo := Fraction.neg.comp hi
  apply Fast.tabIndex s number
  intro i
  have v := (Fast.atIndex Scan.rat number i).comp (Fast.snd scan state)
  refine (lo.qmax (hi.qmin v s) s).congr ?_
  intro x; rw [Setup.clip,BlockTrain.Net.tabulate_eq]

end ThreeBody.BlockLearn.Binary.Trial
