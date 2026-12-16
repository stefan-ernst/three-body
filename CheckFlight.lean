import ThreeBody.FlightCheck

/- Replay a text certificate from cmd/flight with the exact Boolean function
proved sound in ThreeBody.FlightCertificate. Report the parsed query as well
as the answer: the header itself is supplied by the producer. -/
open ThreeBody.Escape.Cells

private def row (h : IO.FS.Handle) : IO (List Int) := do
  let line ← h.getLine
  let some row := (line.trimAscii.toString.splitOn " ").mapM String.toInt?
    | throw (IO.userError "expected a line of decimal integers")
  return row

private def segment (h : IO.FS.Handle) (n : Nat) : IO (List Cell) := do
  let mut cells := []
  for _ in [:16*n] do
    let [s,p,w,v,d] ← row h | throw (IO.userError "bad cell header")
    let c : Cell := ⟨s,p,w,v,d,← row h,← row h,← row h⟩
    cells := c :: cells
  return cells.reverse

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "usage: checkFlight CERTIFICATE")
  IO.FS.withFile file .read fun h => do
    let [j,k,p,b,l,u] ← row h | throw (IO.userError "bad query header")
    unless j ≥ 1 && k ≥ 0 && p ≥ 0 && b ≥ 4 && [j,k,p,b].all (· ≤ 10000) do
      throw (IO.userError "invalid exponents")
    let q : Request := ⟨j.toNat,k.toNat,p.toNat,2^(b.toNat-4),l,u⟩
    let xs ← segment h q.j
    let ys ← segment h q.k
    let zs ← segment h q.k
    unless (← h.getLine).isEmpty do throw (IO.userError "trailing data")
    unless q.check xs ys zs do throw (IO.userError "certificate rejected")
    IO.println s!"accepted unit launch: first={j} stride={k} T=2^{q.target}-1 width ≤ 2^(-{p})"
    IO.println s!"[{l}/{q.Q}, {u}/{q.Q}]"
