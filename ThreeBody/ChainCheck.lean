module

public import ThreeBody.SpatialCheck

/-! Growing physical-time steps. The independently supplied launch fixes
the lattice origin. The unknowns are normalized positions and velocities. -/
@[expose] public section
namespace ThreeBody.Spatial.Cert.Chain
open Escape.Cells

structure Config where
  data : Data
  g : Int
  N : Int

def Config.Q (c : Config) := c.g*c.data.den
def Config.ok (c : Config) := c.data.ok && decide (0 < c.g ∧ 0 < c.N)

structure Node where
  tick : Int
  y : Grid Int
  v : Grid Int

def Config.start (c : Config) : Node :=
  ⟨0,fun i k => c.g*c.data.p i k,fun i k => c.g*c.data.v i k⟩

structure Step where
  span : Int
  y : Grid Poly
  v : Grid Poly
  w : Grid Poly

namespace Step
variable (b : Step)
def next (n : Node) : Node :=
  ⟨n.tick+b.span,fun i k => (b.y i k).sum,fun i k => (b.v i k).sum⟩

def edge (i j k : Ix) := plus (b.y j k) (mulC (-1) (b.y i k))
def sum3 (f : Ix → Poly) := plus (plus (f 0) (f 1)) (f 2)
def square (i j : Ix) := sum3 fun k => let e := b.edge i j k; times e e
def pair (c : Config) (i j : Ix) :=
  let s := b.square i j
  let w := b.w i j
  plus (times (times s (times s s)) (times w w)) [-(c.Q^8)]

def force (c : Config) (i k : Ix) := sum3 fun j => if i = j then [0] else
  mulC (c.g*c.data.m j) (times (b.edge i j k) (b.w i j))

-- z ∈ [0,1], t=(tick+span*z)/40, B=40 U.
def B (n : Node) : Poly := [40+5*n.tick,5*b.span]
def drift (n : Node) (i k : Ix) :=
  plus (times (b.B n) (diff (b.y i k)))
    (mulC b.span (plus (mulC 5 (b.y i k)) (mulC (-1) (b.v i k))))
def kick (c : Config) (n : Node) (i k : Ix) :=
  plus (mulC (c.Q^2) (times (times (b.B n) (b.B n)) (diff (b.v i k))))
    (mulC (-(40*b.span)) (b.force c i k))

def check (c : Config) (n : Node) : Bool :=
  decide (0 < b.span ∧
    (∀ i k, first (b.y i k) = n.y i k ∧ first (b.v i k) = n.v i k ∧
      80*size (plus (b.y i k) [-(c.g*c.data.p i k)]) ≤ c.g*c.data.radius ∧
      c.N*size (b.drift n i k) ≤ b.span*c.Q ∧
      c.N*size (b.kick c n i k) ≤ 40*b.span*c.Q^3) ∧
    ∀ i j, i ≠ j → 0 ≤ lower (b.w i j) ∧ c.N*size (b.pair c i j) ≤ c.Q^8)
end Step

def walk (c : Config) : Node → List Step → Option Node
  | n, [] => some n
  | n, b::bs => if b.check c n then walk c (b.next n) bs else none

def Node.query (n : Node) (c : Config) (t bits : Nat) : Option Escape.Power.Answer :=
  let u : Rat := Escape.Power.argument t
  let s := Plan.normSq (fun i k => u*n.y i k/c.Q) 0 1
  let y : Rat := (s*c.Q^2).floor.toNat.sqrt / (c.Q:Rat)
  let r : Rat := 16*t*((1+(c.data.radius:Rat)/c.data.den)/c.N) + 1/c.Q
  if n.tick = 40*(t:Int) ∧ 0 ≤ y ∧ y^2 ≤ s ∧ s ≤ (y+1/c.Q)^2 ∧ 2*r*2^bits ≤ 1
    then some ⟨y,r⟩ else none

end ThreeBody.Spatial.Cert.Chain
