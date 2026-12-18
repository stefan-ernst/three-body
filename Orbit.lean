/- A numerical experiment, separate from the exact proofs in ThreeBody.lean.
   G = 1. Change `initial` to try your own masses, positions and velocities. -/

structure Vec where
  x : Float
  y : Float
  z : Float

instance : Add Vec := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩⟩
instance : Sub Vec := ⟨fun a b => ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩⟩
def Vec.scale (v : Vec) (s : Float) : Vec := ⟨v.x * s, v.y * s, v.z * s⟩
def Vec.normSq (v : Vec) := v.x*v.x + v.y*v.y + v.z*v.z
instance : ToString Vec := ⟨fun v => s!"({v.x}, {v.y}, {v.z})"⟩

structure Body where
  mass : Float
  pos : Vec
  vel : Vec

-- Equal masses, side length 1. At kick = 0 this is Lagrange's circular orbit.
-- The vertical kicks sum to zero so the center of mass stays at rest.
def initial (kick : Float) : List Body :=
  let r := 1 / Float.sqrt 3
  let s := Float.sqrt 3 / 2
  [⟨1, ⟨r, 0, 0⟩, ⟨0, 1, kick⟩⟩,
   ⟨1, ⟨-r/2, 0.5, 0⟩, ⟨-s, -0.5, -kick⟩⟩,
   ⟨1, ⟨-r/2, -0.5, 0⟩, ⟨s, -0.5, 0⟩⟩]

-- Apply the same pair force with opposite signs to the two bodies.
def halfKick (dt : Float) (bs : List Body) : IO (List Body) :=
  bs.zipIdx.mapM fun (a, i) => do
    let mut v := a.vel
    for (b, j) in bs.zipIdx do
      if i != j then
        let d := b.pos - a.pos
        let r := d.normSq.sqrt
        if r == 0 then throw (IO.userError "Collision: gravity is undefined at zero distance.")
        v := v + d.scale (dt * b.mass / (2*r*r*r))
    return { a with vel := v }

-- Velocity Verlet: half a velocity update, move, then recompute gravity.
def step (dt : Float) (bs : List Body) : IO (List Body) := do
  let mid ← halfKick dt bs
  halfKick dt (mid.map fun b => { b with pos := b.pos + b.vel.scale dt })

def simulate (kick : Float) : IO Unit := do
  let dt := 0.001
  let mut bs := initial kick
  IO.println s!"\nvertical kick = {kick}   (time, then three xyz positions)"
  for i in [0:2001] do
    if i % 250 == 0 then
      let positions := String.intercalate "  " (bs.map fun b => toString b.pos)
      IO.println s!"{i.toFloat * dt}  {positions}"
    if i < 2000 then bs ← step dt bs

-- The two states from ThreeBody/Examples/Collinear.lean. Only the transverse velocities differ.
def compareAligned : IO Unit := do
  IO.println "time       distance(0,1) left    distance(0,1) right"
  let line (a b c : Float) : List Body :=
    [⟨1, ⟨-1,0,0⟩, ⟨0,0,a⟩⟩, ⟨1, ⟨0,0,0⟩, ⟨0,0,b⟩⟩, ⟨1, ⟨1,0,0⟩, ⟨0,0,c⟩⟩]
  let mut left := line 0 (-2) 2
  let mut right := line (-2) 2 0
  for i in [0:201] do
    if i % 40 == 0 then
      match left, right with
      | a :: b :: _, c :: d :: _ =>
        let l := (a.pos - b.pos).normSq.sqrt
        let r := (c.pos - d.pos).normSq.sqrt
        IO.println s!"{i.toFloat * 0.001}   {l}              {r}"
      | _, _ => throw (IO.userError "Expected three bodies")
    if i < 200 then
      left ← step 0.001 left
      right ← step 0.001 right

-- Increase the circular speed to make the triangle expand and contract.
-- r(0) = 1, r'(0) = 0, total mass = 3, squared specific angular momentum = 4.
-- Compare the 3D integrator with 1/r = (3 + cos(2τ))/4 using a trapezoidal clock.
def breathing (stepsPerUnit : Nat) : IO Unit := do
  let dt := 1 / stepsPerUnit.toFloat
  let mut bs := (initial 0).map fun b => { b with vel := b.vel.scale (2 / Float.sqrt 3) }
  let mut clock := 0.0
  let mut lastRate := 1.0
  let mut maxError := 0.0
  IO.println s!"dt = {dt}\ntime       clock      3D radius  formula"
  for i in [0:7*stepsPerUnit+1] do
    let [a, b, _] := bs | throw (IO.userError "Expected three bodies")
    let r2 := (a.pos - b.pos).normSq
    if i > 0 then clock := clock + dt * (lastRate + 1/r2) / 2
    lastRate := 1/r2
    let predicted := 4 / (3 + Float.cos (2*clock))
    maxError := max maxError (r2.sqrt - predicted).abs
    if i % stepsPerUnit == 0 then
      IO.println s!"{i.toFloat * dt}   {clock}   {r2.sqrt}   {predicted}"
    if i < 7*stepsPerUnit then bs ← step dt bs
  IO.println s!"max absolute difference × 10⁶: {maxError * 1000000}\n"

def main (args : List String) : IO Unit := do
  if args == ["aligned"] then compareAligned
  else if args == ["breathing"] then
    breathing 500
    breathing 1000
  else
    simulate 0
    simulate 0.3
