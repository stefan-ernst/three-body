import WholeArc

/-! Run with `lake env lean --run CheckArc.lean launch h bits trial`.
The launch, signed horizon, and width are supplied independently of the trial. -/
open ThreeBody.Space ThreeBody.Foundation.WholeArc

private def tokens (s : String) := (s.splitToList Char.isWhitespace).filter (· != "")

private def fraction (s : String) : Option ℚ := do
  match s.splitOn "/" with
  | [n] => return (← n.toInt? : Int)
  | [n,d] =>
    let k ← d.toNat?
    guard (k > 0)
    return Rat.divInt (← n.toInt?) k
  | _ => none

private def request (input h bits : String) : Option Request := do
  let den :: _radius :: fields ← (tokens input).mapM String.toInt? | none
  guard (den > 0)
  let [a,b,c,x,y,z,i,j,k,l,m,n,v,w,u,r,s,t,f,g,o] :=
    fields.map (fun t => Rat.divInt t den) | none
  return ⟨⟨a,b,c⟩,(![x,y,z],![i,j,k],![l,m,n]),(![v,w,u],![r,s,t],![f,g,o]),
    ← fraction h,← bits.toNat?⟩

private def curves (rows : List (List String)) : Option (Newton.Lines × Newton.Vec) := do
  let [x,y,z,i,j,k,l,m,o,p,q,r] ← rows.mapM (fun row => row.mapM String.toInt?) | none
  return (((x,y,z),(i,j,k),(l,m,o)),(p,q,r))

private def trial (data : List (List String)) : Option Trial := do
  let [scale,n,δ,ab,bc,ac] :: rows := data | none
  let (pos,poles) ← curves rows
  return ⟨← scale.toNat?,pos,poles,
    ← fraction ab,← fraction bc,← fraction ac,← fraction δ,← n.toNat?⟩

private def panel (data : List (List String)) : Option Newton.Panel := do
  let [scale,h,gap,dq,dv] :: rows := data | none
  let (pos,poles) ← curves rows
  return ⟨← scale.toNat?,← fraction h,← fraction gap,← fraction dq,← fraction dv,pos,poles⟩

private def verify (r : Request) (data : List (List String)) (walk : Bool) : Option Newton.Box := do
  if walk then
    guard (0 < r.law.a ∧ 0 < r.law.b ∧ 0 < r.law.c)
    guard (r.q.1 ≠ r.q.2.1 ∧ r.q.2.1 ≠ r.q.2.2 ∧ r.q.1 ≠ r.q.2.2)
    let steps ← (data.toChunks 13).mapM panel
    let out ← Newton.walk r.law ⟨0,r.q,r.v,0,0⟩ steps
    guard (out.time = r.h ∧ 2*out.eq ≤ 1/2^r.bits ∧ 2*out.ev ≤ 1/2^r.bits)
    return out
  else
    let b ← trial data
    guard (accept r b)
    return b.output r

private def display (q : Search.Positions) : String :=
  String.intercalate " " ([q.1,q.2.1,q.2.2].flatMap fun p =>
    [toString (p 0),toString (p 1),toString (p 2)])

def main (args : List String) : IO UInt32 := do
  let input :: h :: bits :: file :: mode := args |
    throw (IO.userError "usage: CheckArc launch h bits trial [walk]")
  unless mode == [] || mode == ["walk"] do throw (IO.userError "unknown mode")
  let start ← IO.monoNanosNow
  let some r := request (← IO.FS.readFile input) h bits | throw (IO.userError "invalid request")
  let data := (((← IO.FS.readFile file).splitOn "\n").map tokens).filter (!·.isEmpty)
  let some out := verify r data (!mode.isEmpty) | do
    IO.eprintln "rejected"
    return 1
  IO.println s!"position {out.eq} {display out.q}"
  IO.println s!"velocity {out.ev} {display out.v}"
  IO.eprintln s!"check_ns={(← IO.monoNanosNow)-start}"
  return 0
