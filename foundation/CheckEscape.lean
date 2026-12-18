import WindowReturn
import WindowLocal.BlockFile

/-! Replay a portable R18 window with the TB-85 binary decoder. -/
open ThreeBody ThreeBody.Local BlockCheck BlockArc Window BlockFile

def main (args : List String) : IO UInt32 := do
  try
    let [launch,radius,window,forecast,settings] := args
      | throw (IO.userError "expected launch, radius, window, state and header")
    let "TB1W"::"R18.1"::r::"0"::early::lower::"1"::"32"::rest := window.splitOn " "
      | throw (IO.userError "window version")
    unless String.intercalate " " rest == launch && r == radius do
      throw (IO.userError "window binding")
    let (q,expected) ← BlockFile.query launch forecast
    unless q.T == 1 && q.p == 32 do throw (IO.userError "upper probe")
    let h ← header settings
    let data ← coefficients h
    let answer : Answer := fun i => data[h.count-18+index i]!
    unless ∀ i, answer i = expected i do throw (IO.userError "answer binding")
    let a : Launch := ⟨q.m,q.x,q.v,← fraction r⟩
    let e ← fraction early
    let l ← fraction lower
    let c := arrays h data
    unless Window.verify a e l 1 32 c h.d h.r h.δ h.M h.ε h.B answer do
      throw (IO.userError "state or window check failed")
    IO.println "accepted"
    return 0
  catch err =>
    IO.eprintln err
    return 1
