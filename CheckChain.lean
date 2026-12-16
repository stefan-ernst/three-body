import ThreeBody.ChainCheck
import ThreeBody.SpatialIO
open ThreeBody.Spatial.Cert ThreeBody.Spatial.Cert.Files ThreeBody.Spatial.Cert.Chain

private def step (h : IO.FS.Handle) : IO Step := do
  let [s] ← row h | throw (IO.userError "expected step span")
  let y ← read3 (read3 (row h))
  let v ← read3 (read3 (row h))
  let b ← row h
  let c ← row h
  let d ← row h
  return ⟨s,y,v,three (three [] b c) (three b [] d) (three c d [])⟩

def main (args : List String) : IO Unit := do
  let usage := IO.userError "usage: checkChain LAUNCH CERT BITS TIME [TIME ...] (increasing)"
  let file::cert::bits::rest := args | throw usage
  let some times := rest.mapM String.toNat? | throw usage
  let some p := bits.toNat? | throw usage
  unless p ≤ 4096 && !times.isEmpty do throw usage
  let a ← IO.FS.withFile file .read launch
  IO.FS.withFile cert .read fun h => do
    let [g,n] ← row h | throw usage
    let c : Config := ⟨a,g,n⟩
    unless c.ok do throw (IO.userError "invalid scales")
    let mut node := c.start
    let mut elapsed := 0
    let mut count := 0
    for t in times do
      while node.tick < 40*(t:Int) do
        let b ← step h
        let start ← IO.monoNanosNow
        let some dest := walk c node [b]
          | throw (IO.userError s!"invalid step at tick {node.tick}")
        node := dest
        elapsed := elapsed + ((← IO.monoNanosNow)-start)
        count := count+1
      let start ← IO.monoNanosNow
      let some y := node.query c t p | throw (IO.userError s!"bad endpoint or width T={t}")
      IO.eprintln s!"query_ns={(← IO.monoNanosNow)-start}"
      IO.println s!"accepted pair=0,1 T={t} width ≤ 2^(-{p})"
      IO.println s!"[{y.mid-y.rad}, {y.mid+y.rad}]"
    unless (← h.getLine).isEmpty do throw (IO.userError "trailing data")
    IO.eprintln s!"inspect_ns={elapsed} steps={count}"
