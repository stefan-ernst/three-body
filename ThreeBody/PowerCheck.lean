module

public import ThreeBody.FlightCheck
public import Std

/-! Integer polynomials in h=2/U-1 (outer) and l=2 log(U)/U (inner).
The checker gets only two displacement tables and a reciprocal length.
It reconstructs the launch constants and retains all residual terms. -/
@[expose] public section
namespace ThreeBody.Escape.Power
open Cells

abbrev Table := List Poly
def C (a : Int) : Table := [[a]]
def add : Table → Table → Table
  | [], q => q
  | p, [] => p
  | a::p, b::q => plus a b :: add p q

def scale (a : Int) (p : Table) := p.map (mulC a)
def rowMul (a : Poly) (p : Table) := p.map (times a)
def mul : Table → Table → Table
  | [], _ => []
  | a::p, q => add (rowMul a q) ([]::mul p q)

def mass : Table → Int
  | [] => 0
  | a::p => size a + mass p

def low (p : Table) := first (p.headD []) - size (p.headD []).tail - mass p.tail
def init (p : Table) := (p.map first).sum
def liftH (p : Table) := add p ([]::p)
def dhFrom (n : Int) : Table → Table
  | [] => []
  | a::p => mulC n a :: dhFrom (n+1) p

-- D = d/d log U
def D (p : Table) :=
  let l := p.map diff
  add (liftH (add l (scale (-1) (dhFrom 1 p.tail)))) (scale (-1) (rowMul [0,1] l))

structure Curve where
  pos : Table
  vel : Table
  acc : Table

-- pos = 2x/U, vel = 2x'/5, acc = U² x'' (all scaled by Q).
def curve (Q speed : Int) (p : Table) : Curve :=
  let a := 2*Q - 2*init p
  let b := Q/5*speed - a/2 - init (D p)
  let w := add (C b) (D p)
  ⟨add [[a,b]] (liftH p), add (C a) (liftH w), scale 25 (add (D w) (scale (-1) w))⟩

def safe (Q : Int) (x : Curve) : Bool :=
  decide (Q ≤ low x.pos ∧ mass x.pos ≤ 16*Q ∧ 4*Q ≤ 5*low x.vel)

structure Proposal where
  Q : Int
  x : Table
  y : Table
  b : Table

namespace Proposal
variable (q : Proposal)
def X := curve q.Q 3 q.x
def Y := curve q.Q 7 q.y

-- The normalized acceleration in Cells.residual is acc/(4Q).
def R := add (mul (mul q.b q.b) (add (mul q.X.pos q.X.pos) (mul q.Y.pos q.Y.pos)))
  (C (-(q.Q^4)))
def B3 := mul q.b (mul q.b q.b)
def F := add (mul (mul q.X.pos q.X.pos)
  (add (scale (q.Q^3) q.X.acc) (scale 4 (mul q.X.pos q.B3)))) (C (q.Q^6))
def G := add (scale (q.Q^3) q.Y.acc) (scale 12 (mul q.Y.pos q.B3))
def tests (r f g d : Int) : Bool :=
  decide (0 < q.Q ∧ q.Q / 5 * 5 = q.Q ∧ 0 ≤ d ∧ 0 ≤ low q.b ∧ mass q.b ≤ 2*q.Q ∧
    r ≤ d*q.Q^3 ∧ f ≤ d*q.Q^5 ∧ g ≤ d*q.Q^3) &&
    safe q.Q q.X && safe q.Q q.Y

def valid (d : Int) := q.tests (mass q.R) (mass q.F) (mass q.G) d

def inspect : Option Int :=
  let r := mass q.R
  let f := mass q.F
  let g := mass q.G
  let d := 1 + max (r / q.Q^3) (max (f / q.Q^5) (g / q.Q^3))
  if q.tests r f g d then some d else none

end Proposal

def series (x : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => series x n + x^(n+1)/(n+1 : Rat)

def argument (t : Nat) := 1+5*t
def shift (t : Nat) := (argument t).log2+1
def logPoint (t n : Nat) : Rat :=
  let u : Rat := argument t
  2/u * (shift t * series (1/2) n - series (1-u/2^shift t) n)

def horner (l : Rat) : Cells.Poly → Rat
  | [] => 0
  | a::p => a+l*horner l p

def value (h l : Rat) : Table → Rat
  | [] => 0
  | a::p => horner l a+h*value h l p

def roundDown (Q : Int) (x : Rat) : Rat := (x*Q).floor / (Q:Rat)

structure Answer where
  mid : Rat
  rad : Rat

-- The candidate velocity tends to 5*a/(2Q), with a reconstructed
-- from the displacement table. The defect is from inspect, not the fit.
def Proposal.speeds (q : Proposal) (d : Int) : Answer × Answer :=
  let one (p : Table) : Answer :=
    ⟨5*((q.Q - init p : Int) : Rat)/q.Q, 8388608*(d/q.Q : Rat)⟩
  (one q.x, one q.y)

def Proposal.answer (q : Proposal) (d : Int) (t n : Nat) : Answer :=
  let u : Rat := argument t
  let l := roundDown q.Q (logPoint t n)
  let e := 2/u*((shift t+1 : Rat)/2^n) + 1/q.Q
  let center := u*value (2/u-1) l q.X.pos/q.Q
  let rad := 16777216*t*(d/q.Q : Rat) + u*mass (q.X.pos.map Cells.diff)*e/q.Q
  ⟨roundDown q.Q center,rad + 1/q.Q⟩

-- Only reuse d from this same proposal's inspect, never from the file.
def Proposal.query (q : Proposal) (d : Int) (t n bits : Nat) : Option Answer :=
  let l := roundDown q.Q (logPoint t n)
  let a := q.answer d t n
  if 0 ≤ l ∧ l ≤ 1 ∧ 2*a.rad*2^bits ≤ 1 then some a else none

end ThreeBody.Escape.Power
