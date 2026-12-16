import ThreeBody.SpatialCheck
open ThreeBody.Spatial.Cert ThreeBody.Escape.Power

private def row (h : IO.FS.Handle) : IO (List Int) := do
  let line ← h.getLine
  let some xs := (line.trimAscii.toString.splitOn " ").mapM String.toInt?
    | throw (IO.userError "expected decimal integers")
  return xs

private def table (h : IO.FS.Handle) : IO Table := do
  let [n] ← row h | throw (IO.userError "expected table height")
  unless 0 < n && n ≤ 161 do throw (IO.userError "invalid height")
  let mut a := []
  for _ in [:n.toNat] do
    let r ← row h
    unless r.length ≤ 161 do throw (IO.userError "row too long")
    a := r :: a
  return a.reverse

private def three (a b c : α) (i : Ix) : α :=
  if i = 0 then a else if i = 1 then b else c

private def read3 (read : IO α) : IO (Ix → α) := do
  return three (← read) (← read) (← read)

private def launch (h : IO.FS.Handle) : IO Data := do
  let [d,r] ← row h | throw (IO.userError "expected denominator and radius")
  let vec : IO (Ix → Int) := do
    let [x,y,z] ← row h | throw (IO.userError "expected three components")
    return three x y z
  let a : Data := ⟨d,r,← vec,← read3 vec,← read3 vec⟩
  unless (← h.getLine).isEmpty && a.ok do throw (IO.userError "invalid launch")
  return a

private def proposal (a : Data) (h : IO.FS.Handle) : IO Plan := do
  let [g,n] ← row h | throw (IO.userError "expected scale and residual denominator")
  let x ← read3 (read3 (table h))
  let b ← table h
  let c ← table h
  let d ← table h
  unless (← h.getLine).isEmpty do throw (IO.userError "trailing data")
  return ⟨a,g,n,x,three (three [] b c) (three b [] d) (three c d [])⟩

def main (args : List String) : IO Unit := do
  let usage := IO.userError "usage: checkSpatial LAUNCH CERT I J TIME BITS [I J TIME BITS ...]"
  let file::cert::rest := args | throw usage
  let some xs := rest.mapM String.toNat? | throw usage
  unless xs.length > 0 && xs.length % 4 == 0 do throw usage
  let a ← IO.FS.withFile file .read launch
  let q ← IO.FS.withFile cert .read (proposal a)
  unless q.inspect do throw (IO.userError "invalid spatial proposal")
  let v := xs.toArray
  for k in [:v.size/4] do
    let i := v[4*k]!
    let j := v[4*k+1]!
    let t := v[4*k+2]!
    let p := v[4*k+3]!
    if hi : i < 3 then
      if hj : j < 3 then
        unless i != j && p ≤ 4096 do throw usage
        let some y := q.query t (p+32) p ⟨i,hi⟩ ⟨j,hj⟩
          | throw (IO.userError s!"insufficient precision at T={t}, bits={p}")
        IO.println s!"accepted pair={i},{j} T={t} width ≤ 2^(-{p})"
        IO.println s!"[{y.mid-y.rad}, {y.mid+y.rad}]"
      else throw usage
    else throw usage
