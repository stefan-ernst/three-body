module
public import ThreeBody.SpatialCheck
@[expose] public section
namespace ThreeBody.Spatial.Cert.Files

def row (h : IO.FS.Handle) : IO (List Int) := do
  let line ← h.getLine
  let some xs := (line.trimAscii.toString.splitOn " ").mapM String.toInt?
    | throw (IO.userError "expected decimal integers")
  return xs

def three (a b c : α) (i : Ix) : α :=
  if i = 0 then a else if i = 1 then b else c

def read3 (read : IO α) : IO (Ix → α) := do
  return three (← read) (← read) (← read)

def launch (h : IO.FS.Handle) : IO Data := do
  let [d,r] ← row h | throw (IO.userError "expected denominator and radius")
  let vec : IO (Ix → Int) := do
    let [x,y,z] ← row h | throw (IO.userError "expected three components")
    return three x y z
  let a : Data := ⟨d,r,← vec,← read3 vec,← read3 vec⟩
  unless (← h.getLine).isEmpty && a.ok do throw (IO.userError "invalid launch")
  return a

end ThreeBody.Spatial.Cert.Files
