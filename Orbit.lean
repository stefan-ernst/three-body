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

-- The two states from ThreeBody/Collinear.lean. Only the transverse velocities differ.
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
    left ← step 0.001 left
    right ← step 0.001 right

def main (args : List String) : IO Unit := do
  if args == ["aligned"] then compareAligned
  else
    simulate 0
    simulate 0.3
