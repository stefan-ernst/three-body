import ThreeBody.PowerCheck
open ThreeBody.Escape.Power

private def row (h : IO.FS.Handle) : IO (List Int) := do
  let line ← h.getLine
  let some r := (line.trimAscii.toString.splitOn " ").mapM String.toInt?
    | throw (IO.userError "expected decimal integers")
  return r

private def table (h : IO.FS.Handle) : IO Table := do
  let [n] ← row h | throw (IO.userError "expected row count")
  unless n > 0 && n ≤ 161 do throw (IO.userError "bad row count")
  let mut p := []
  for _ in [:n.toNat] do
    let a ← row h
    unless a.length ≤ 161 do throw (IO.userError "row too long")
    p := a::p
  return p.reverse

def main (args : List String) : IO Unit := do
  let timed := args.head? == some "--timing"
  let usage := IO.userError "usage: checkPower [--timing] CERT [--speeds] [TIME BITS ...]"
  let file::rest := (if timed then args.tail else args) | throw usage
  let speeds := rest.head? == some "--speeds"
  let some inputs := (if speeds then rest.tail else rest).mapM String.toNat? | throw usage
  unless (speeds || inputs.length > 0) && inputs.length % 2 == 0 do throw usage
  let inputs := inputs.toArray
  let mut queries := #[]
  for i in [:inputs.size/2] do
    let p := inputs[2*i+1]!
    unless p ≤ 4096 do throw (IO.userError "too many bits")
    queries := queries.push (inputs[2*i]!,p)
  let start ← IO.monoNanosNow
  IO.FS.withFile file .read fun h => do
    let [Q] ← row h | throw (IO.userError "expected denominator")
    let q : Proposal := ⟨Q,← table h,← table h,← table h⟩
    unless (← h.getLine).isEmpty do throw (IO.userError "trailing data")
    let some d := q.inspect | throw (IO.userError "invalid proposal")
    if timed then IO.eprintln s!"inspect_ns={(← IO.monoNanosNow)-start} defect={d}/{Q}"
    if speeds then
      let (x,y) := q.speeds d
      IO.println s!"horizontal=[{x.mid-x.rad}, {x.mid+x.rad}]"
      IO.println s!"vertical=[{y.mid-y.rad}, {y.mid+y.rad}]"
    for (t,p) in queries do
      let before ← IO.monoNanosNow
      -- Proposal.horizon: no choice of logarithm precision can pass
      -- this query when the residual alone exceeds the width budget.
      if 33554432*(t:Int)*d*2^p > Q then
        throw (IO.userError s!"insufficient precision at T={t}, bits={p}: residual exceeds budget")
      let some a := q.query d t (p+32) p
        | throw (IO.userError s!"insufficient precision at T={t}, bits={p}")
      if timed then IO.eprintln s!"query_ns={(← IO.monoNanosNow)-before}"
      IO.println s!"accepted unit launch: T={t} width ≤ 2^(-{p})"
      IO.println s!"[{a.mid-a.rad}, {a.mid+a.rad}]"
