module

public import ThreeBody.FlightCheck

/-! Integer extraction from three checked adjacent doublings. -/
@[expose] public section
namespace ThreeBody.Escape.Cells

structure Ball where
  mid : Int
  rad : Int
  den : Int

def Ball.fits (b : Ball) (p : Nat) : Bool :=
  decide (2*b.rad*2^p ≤ b.den)

-- Cheap endpoint pass; only valid after checking the same three lists.
def endpoint (n : Node) (xs : List Cell) := xs.foldl (fun z c => c.next z) n

structure Fit where
  j : Nat
  Q : Int
  x : Int
  slope : Int
  delta : Int
  err : Int
  vertical : Ball

def Request.fit (q : Request) (xs ys zs : List Cell) : Fit :=
  let a := endpoint (initial q.m) xs
  let b := endpoint a ys
  let c := endpoint b zs
  let x := 2*a.x
  let y := 2*b.x
  let z := 2*c.x
  let s := 2^q.j
  let slope := z-2*y+x
  let unit := q.Q/s+1
  ⟨q.j,q.Q,x,slope,y-x-slope,
    2*max a.pos (max b.pos c.pos) + 96*(q.j+4 : Int)*unit,
    ⟨16*c.v,16*c.vel+3*unit,q.Q⟩⟩

namespace Fit
variable (g : Fit)

def S : Int := 2^g.j
def horizontal : Ball := ⟨g.slope,4*g.err,2*g.Q*g.S⟩
def logarithm : Ball := ⟨g.delta,6*g.err,g.Q⟩
def offset : Ball :=
  ⟨(g.x-g.j*g.delta)*g.S - (g.S-1)*g.slope,
    (5+6*(g.j:Int))*g.err*g.S, g.Q*g.S⟩

-- h additional doublings from the FIRST observation.
def forecast (h : Nat) : Ball :=
  ⟨g.x + (2^h-1)*g.slope + h*g.delta,
    (1+4*(2^h-1)+6*(h:Int))*g.err + 96*((g.j:Int)+h+2)*(g.Q/g.S+1),g.Q⟩

end Fit
end ThreeBody.Escape.Cells
