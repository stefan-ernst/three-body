import ThreeBody.BlockReplay

/-! Data-only replay. The Go envelope reader checks the digest and passes
the exact three text records as arguments and the binary body on stdin. -/
open ThreeBody ThreeBody.BlockCheck ThreeBody.BlockArc ThreeBody.BlockColumns

namespace BlockFile

private def reject (msg : String) : IO α := throw (IO.userError s!"rejected: {msg}")

def natural (s : String) (cap : Nat) : IO Nat := do
  let some n := s.toNat? | reject "natural"
  unless toString n == s do reject "noncanonical natural"
  if n > cap then throw (IO.userError "inconclusive: numeric limit")
  return n

def fraction (s : String) : IO Rat := do
  unless s.length ≤ 160 do throw (IO.userError "inconclusive: fraction limit")
  let (a,b) ← match s.splitOn "/" with
    | [a] => pure (a,"1")
    | [a,b] => pure (a,b)
    | _ => reject "fraction"
  let some n := a.toInt? | reject "numerator"
  let some d := b.toNat? | reject "denominator"
  if d == 0 then reject "zero denominator"
  let q := Rat.divInt n d
  unless toString q == s do reject "noncanonical fraction"
  return q

def index : Physical → Nat
  | .inl (i,j) => 3*i.val+j.val
  | .inr (i,j) => 9+3*i.val+j.val

def slot : Coord → Nat
  | .inl i => index i
  | .inr e => 18+e.val

def input (launch time prec : String) : IO Query := do
  if launch.utf8ByteSize > 4096 then throw (IO.userError "inconclusive: launch limit")
  let "TB1L"::"G1"::"0"::fields := launch.splitOn " " | reject "launch version"
  unless fields.length == 21 do reject "launch length"
  let x := (← fields.mapM fraction).toArray
  return ⟨fun i => x[i.val]!, fun i j => x[3+3*i.val+j.val]!,
    fun i j => x[12+3*i.val+j.val]!, ← fraction time, ← natural prec 256⟩

def query (launch forecast : String) : IO (Query × Answer) := do
  let "TB1S"::"R16.1"::time::prec::rest := forecast.splitOn " " | reject "forecast version"
  unless String.intercalate " " (rest.drop 18) == launch do reject "launch binding"
  let y := (← (rest.take 18).mapM fraction).toArray
  unless y.size == 18 do reject "forecast length"
  return (← input launch time prec,fun i => y[index i]!)

structure Header where
  d : Nat
  y : Nat
  a : Nat
  k : Nat
  bits : Nat
  r : Rat
  δ : Rat
  M : Rat
  ε : Rat
  B : Rat

def header (s : String) : IO Header := do
  let ["TB1C","R16.1",d,y,a,k,bits,r,δ,m,ε,b] := s.splitOn " " | reject "header"
  let h : Header := ⟨← natural d 256, ← natural y 97, ← natural a 49,
    ← natural k 36, ← natural bits 126, ← fraction r, ← fraction δ,
    ← fraction m, ← fraction ε, ← fraction b⟩
  if h.y == 0 then reject "empty state"
  return h

def Header.base (h : Header) := 21*h.y+441*h.a
def Header.count (h : Header) := h.base+441*((h.k+1)*(h.k+2)/2)+18

def coefficients (h : Header) : IO (Array Rat) := do
  let input ← IO.getStdin
  let n := 16*h.count
  let mut data := ByteArray.emptyWithCapacity n
  while data.size < n do
    let chunk ← input.read (min 65536 (n-data.size)).toUSize
    if chunk.size == 0 then reject "short payload"
    data := data ++ chunk
  unless (← input.read 1).size == 0 do reject "trailing payload"
  let den : Int := 2^h.bits
  let mut result := Array.emptyWithCapacity h.count
  for i in [:h.count] do
    let mut z : Int := if data[16*i]! ≥ 128 then -1 else 0
    for j in [:16] do
      z := 256*z + data[16*i+j]!.toNat
    result := result.push (Rat.divInt z den)
  return result

def scalar (v : Rat) : Column 0 := ⟨1,fun _ => v,Fin.elim0,fun _ => 1⟩

def arrays (h : Header) (data : Array Rat) : Arrays 0 where
  Y l := (List.range h.y).map fun j => (j,scalar data[slot l*h.y+j]!)
  A l b := (List.range h.a).map fun j =>
    (j,scalar data[21*h.y+(21*slot l+slot b)*h.a+j]!)
  K l b := (List.range (h.k+1)).flatMap fun i =>
    let width := h.k+1-i
    let offset := (h.k+1)*(h.k+2)/2 - width*(width+1)/2
    let base := h.base + 21*((h.k+1)*(h.k+2)/2*slot l+offset) + slot b*width
    (List.range width).map fun j => (i,j,scalar data[base+j]!)

def retargetAll (base : Query) (c : Candidate) : List String → IO (List String)
  | [] => pure []
  | launch::time::prec::delta::rest => do
    let q ← input launch time prec
    let some y := reuse base c q (← fraction delta) | reject "outside reuse conditions"
    let row (f : Body × Body → Physical) :=
      (List.finRange 3).flatMap fun i => (List.finRange 3).map fun j => toString (y (f (i,j)))
    let values := row Sum.inl ++ row Sum.inr
    let s := s!"TB1S R16.1 {time} {prec} {String.intercalate " " values} {launch}"
    if s.utf8ByteSize > 8192 then throw (IO.userError "inconclusive: forecast limit")
    let (_,readBack) ← query launch s
    unless ∀ i, y i = readBack i do reject "retarget answer"
    return s :: (← retargetAll base c rest)
  | _ => reject "incomplete reuse request"

def run (launch forecast settings : String) (extra : List String) : IO Unit := do
  if launch.utf8ByteSize > 4096 || forecast.utf8ByteSize > 8192 || settings.utf8ByteSize > 1024 then
    throw (IO.userError "inconclusive: text limit")
  let (q,expected) ← query launch forecast
  let h ← header settings
  let data ← coefficients h
  let answer : Answer := fun i => data[h.count-18+index i]!
  unless ∀ i, answer i = expected i do reject "answer binding"
  let a := arrays h data
  let some result := Collect.replay a q h.d h.r h.δ h.M h.ε h.B answer
    | reject "BlockCheck.check"
  unless ∀ i, result i = expected i do reject "returned answer"
  let rows ← retargetAll q ⟨0,h.d,a,h.r,h.δ,h.M,h.ε,h.B,answer⟩ extra
  IO.println "accepted"
  for s in rows do IO.println s

end BlockFile

def main (args : List String) : IO UInt32 := do
  try
    let launch::forecast::settings::extra := args
      | throw (IO.userError "usage: checkBlock LAUNCH FORECAST HEADER < PAYLOAD")
    if extra.length > 64 then throw (IO.userError "inconclusive: batch limit")
    BlockFile.run launch forecast settings extra
    return 0
  catch e =>
    IO.eprintln e
    return if e.toString.startsWith "rejected:" then 1 else 2
