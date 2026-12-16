module

public import ThreeBody.PowerCheck

/-! Executable spatial tests. A launch has a common denominator independent
of the certificate. All polynomial products here are full integer products. -/
@[expose] public section
namespace ThreeBody.Spatial.Cert
open Escape.Power

abbrev Ix := Fin 3
abbrev Grid (α : Type) := Ix → Ix → α

structure Data where
  den : Int
  radius : Int
  m : Ix → Int
  p : Grid Int
  v : Grid Int

def Data.ok (a : Data) : Bool :=
  decide (0 < a.den ∧ 0 < a.radius ∧ (∀ i, 0 < a.m i) ∧
    64*(a.m 0+a.m 1+a.m 2)*a.den^2 < a.radius^3 ∧
    (∀ i j, i ≠ j → ∃ k, a.radius < (a.p j k-a.p i k).natAbs) ∧
    ∀ i k, 100*((a.v i k-5*a.p i k).natAbs:Int) < a.radius)

structure Plan where
  data : Data
  g : Int
  N : Int
  tail : Grid Table
  weight : Grid Table

namespace Plan
variable (q : Plan)

def Q := 10*q.g*q.data.den
def start (i k : Ix) := 10*q.g*q.data.p i k
def body (i k : Ix) : Curve :=
  let p := q.tail i k
  let a := 5*q.g*q.data.p i k - init p
  let b := q.g*q.data.v i k - a - init (D p)
  let w := add (C b) (D p)
  ⟨add [[2*a,b]] (liftH p), add (C (2*a)) (liftH w), scale 50 (add (D w) (scale (-1) w))⟩

def diff (i j k : Ix) := add (q.body j k).pos (scale (-1) (q.body i k).pos)
def sum3 (f : Ix → Table) := add (add (f 0) (f 1)) (f 2)
def square (i j : Ix) := sum3 fun k => let e := q.diff i j k; mul e e

-- If W ≥ 0, |W² S³ - 1| bounds the relative inverse-cube error.
def pair (i j : Ix) :=
  let s := q.square i j
  let w := q.weight i j
  add (mul (mul s (mul s s)) (mul w w)) (C (-(q.Q^8)))

def force (i k : Ix) := sum3 fun j => if i = j then C 0 else
  scale (10*q.g*q.data.m j) (mul (q.diff i j k) (q.weight i j))

def defect (i k : Ix) :=
  add (scale (q.Q^2) (q.body i k).acc) (scale (-1) (q.force i k))

def inspect : Bool :=
  q.data.ok && decide (0 < q.g ∧ 0 < q.N ∧
    (∀ i k, 80*mass (add (q.body i k).pos (C (-q.start i k))) ≤ 10*q.g*q.data.radius) ∧
    (∀ i j, i ≠ j → 0 ≤ low (q.weight i j) ∧ q.N*mass (q.pair i j) ≤ q.Q^8) ∧
    ∀ i k, q.N*mass (q.defect i k) ≤ q.Q^3)

def point (t n : Nat) := roundDown q.Q (logPoint t n)
def coord (t n : Nat) (i k : Ix) : Rat :=
  let u : Rat := argument t
  roundDown q.Q (u*value (2/u-1) (q.point t n) (q.body i k).pos/q.Q)

def sumRat (f : Ix → Rat) := f 0 + f 1 + f 2
def normSq (z : Grid Rat) (i j : Ix) := sumRat fun k => (z j k-z i k)^2

def error (t n : Nat) : Rat :=
  let u : Rat := argument t
  let J := sumRat fun i => sumRat fun k => mass ((q.body i k).pos.map Escape.Cells.diff)
  let e := 2/u*((shift t+1 : Rat)/2^n)+1/q.Q
  let r := (q.data.radius:Rat)/q.data.den
  t*((1+r)/q.N) + u*J*e/q.Q + 1/q.Q

def query (t n bits : Nat) (i j : Ix) : Option Answer :=
  let l := q.point t n
  let s := normSq (q.coord t n) i j
  let y : Rat := (s*q.Q^2).floor.toNat.sqrt / (q.Q:Rat)
  let r := 4*q.error t n + 1/q.Q
  if 0 ≤ l ∧ l ≤ 1 ∧ 0 ≤ y ∧ y^2 ≤ s ∧ s ≤ (y+1/q.Q)^2 ∧ 2*r*2^bits ≤ 1
    then some ⟨y,r⟩ else none

end Plan
end ThreeBody.Spatial.Cert
