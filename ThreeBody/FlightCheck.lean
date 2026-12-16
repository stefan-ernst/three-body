module

/-! Computational part of `FlightCertificate`. No analysis dependencies
are needed to compile the exact integer checker. -/
@[expose] public section
namespace ThreeBody.Escape.Cells

abbrev Poly := List Int

def plus : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::plus p q

def mulC (a : Int) (p : Poly) := p.map (a * ·)

def times : Poly → Poly → Poly
  | [], _ => []
  | a::p, q => plus (mulC a q) (0::times p q)

def derivFrom (n : Int) : Poly → Poly
  | [] => []
  | a::p => (n*a)::derivFrom (n+1) p

def diff (p : Poly) := derivFrom 1 p.tail
def size : Poly → Int
  | [] => 0
  | a::p => (a.natAbs : Int) + size p

def first (p : Poly) := p.headD 0
def lower (p : Poly) := first p + min 0 (first p.tail - size p.tail.tail)

structure Cell where
  S : Int
  p : Int
  w : Int
  V : Int
  d : Int
  x : Poly
  y : Poly
  b : Poly

-- t = tick/16, position in units 1/Q, velocity in units 16/Q.
structure Node where
  tick : Int
  x : Int
  y : Int
  u : Int
  v : Int
  pos : Int
  vel : Int

def initial (m : Int) : Node := ⟨0,16*m,16*m,3*m,7*m,0,0⟩

def Cell.defect (Q : Int) (c : Cell) : Bool :=
  let x2 := times c.x c.x
  let y2 := times c.y c.y
  let b2 := times c.b c.b
  let b3 := times b2 c.b
  let R := plus (times b2 (plus x2 y2)) [-(Q^4)]
  let F := plus (mulC 4 (times x2 (plus (mulC (256*c.S*Q^3) (diff (diff c.x)))
    (times c.x b3)))) [Q^6]
  let G := plus (mulC (256*c.S*Q^3) (diff (diff c.y))) (mulC 3 (times c.y b3))
  decide (size R ≤ c.d*Q^3 ∧ size F ≤ c.d*Q^5 ∧ size G ≤ c.d*Q^3)

def Cell.links (c : Cell) (Q : Int) (n : Node) : Bool :=
  decide (1 ≤ c.S ∧ 16*c.S ≤ 16+n.tick ∧
    Q ≤ lower c.x ∧ size c.x ≤ 16*Q ∧ Q ≤ lower c.y ∧ size c.y ≤ 16*Q ∧
    0 ≤ lower c.b ∧ size c.b ≤ 2*Q ∧
    n.pos + (n.x - c.S*first c.x).natAbs ≤ c.S*c.p ∧
    n.pos + (n.y - c.S*first c.y).natAbs ≤ c.S*c.p ∧
    n.vel + (n.u - first (diff c.x)).natAbs ≤ c.w ∧
    n.vel + (n.v - first (diff c.y)).natAbs ≤ c.w ∧
    256*c.S*c.w + 32*(c.p+c.V) + 512*c.d ≤ 256*c.S*c.V)

def Cell.check (c : Cell) (Q : Int) (n : Node) : Bool :=
  c.links Q n && c.defect Q

def Cell.next (c : Cell) (n : Node) : Node :=
  ⟨n.tick+c.S, c.S*c.x.sum, c.S*c.y.sum, (diff c.x).sum, (diff c.y).sum,
    c.S*(c.p+c.V), c.V⟩

-- Only the residual convolutions are independent. Consume them in order,
-- checking every link to the previous enclosure, including the first.
def collect (Q : Int) (n : Node) : List (Cell × Task Bool) → Option Node
  | [] => some n
  | (c,d)::cs => if c.links Q n && d.get then collect Q (c.next n) cs else none

def walk (Q : Int) (n : Node) (cs : List Cell) : Option Node :=
  collect Q n (cs.map fun c => (c, Task.spawn fun _ => c.defect Q))

theorem walk_nil (Q : Int) (n : Node) : walk Q n [] = some n := rfl

theorem walk_cons (Q : Int) (n : Node) (c : Cell) (cs : List Cell) :
    walk Q n (c::cs) = if c.check Q n then walk Q (c.next n) cs else none := rfl

structure Request where
  j : Nat
  k : Nat
  p : Nat
  m : Int
  lo : Int
  hi : Int

namespace Request
variable (q : Request)

def Q := 16*q.m
def r : Int := 2^q.k
def target := q.j+3*q.k
def tick (i : Nat) : Int := 16*(2^i-1)

def fits (a b c : Node) : Bool :=
  let center := if q.k = 0 then 2*a.x else
    (q.r+2)*(2*c.x) - (2*q.r+1)*(2*b.x) + q.r*(2*a.x)
  let err := if q.k = 0 then 2*a.pos else
    (4*q.r+3)*(2*max a.pos (max b.pos c.pos))
  let tail := if q.k = 0 then 0 else (4*q.r+4)*96*(2+(q.j:Int))*q.Q
  decide (a.tick = tick q.j ∧ b.tick = tick (q.j+q.k) ∧ c.tick = tick (q.j+2*q.k) ∧
    tail ≤ (center-q.lo-err)*2^q.j ∧ tail ≤ (q.hi-center-err)*2^q.j ∧
    (q.hi-q.lo)*2^q.p ≤ q.Q)

def check (xs ys zs : List Cell) : Bool :=
  decide (0 < q.Q) &&
  match walk q.Q (initial q.m) xs with
  | none => false
  | some a => match walk q.Q a ys with
    | none => false
    | some b => match walk q.Q b zs with
      | none => false
      | some c => q.fits a b c

end Request
end ThreeBody.Escape.Cells
