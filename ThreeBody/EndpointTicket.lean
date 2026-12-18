module

public import ThreeBody.EndpointReadout
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! TB-113. Finite data for the mixed readout theorem. The acceptance
predicate uses real sign tests; it carries no analytic premise. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointTicket
open BlockArc BlockCheck EndpointDisk EndpointFlight EndpointReadout
open Chart (CZ)
open Metric Set

/-- Expressions for a *specified* chart, including the reciprocal lift. -/
inductive Expr
  | rat (q : ℚ)
  | s
  | t
  | add (x y : Expr)
  | mul (x y : Expr)
  | inv (x : Expr)
  | root (x : Expr)

def Expr.val : Expr → Plane → ℂ
  | .rat q, _ => q
  | .s, z => z.1
  | .t, z => z.2
  | .add x y, z => x.val z + y.val z
  | .mul x y, z => x.val z * y.val z
  | .inv x, z => (x.val z)⁻¹
  | .root x, z => Complex.sqrt (x.val z)

def Expr.safe : Expr → Plane → Prop
  | .rat _, _ | .s, _ | .t, _ => True
  | .add x y, z | .mul x y, z => x.safe z ∧ y.safe z
  | .inv x, z => x.safe z ∧ x.val z ≠ 0
  | .root x, z => x.safe z ∧ 0 < (x.val z).re

theorem Expr.hol {e : Expr} {z : Plane} (ok : e.safe z) : AnalyticAt ℂ e.val z := by
  induction e with
  | rat => exact analyticAt_const
  | s => exact analyticAt_fst
  | t => exact analyticAt_snd
  | add x y a b => exact (a ok.1).add (b ok.2)
  | mul x y a b => exact (a ok.1).mul (b ok.2)
  | inv x a => exact (a ok.1).inv ok.2
  | root x a =>
    exact (a ok.1).cpow (analyticAt_const (v := (2:ℂ)⁻¹))
      (Complex.mem_slitPlane_iff.mpr (.inl ok.2))

abbrev ChartData := Coord → Expr
def extend (k : ChartData) (z : Plane) : CZ := fun j => (k j).val z
def start (k : ChartData) (s t : ℝ) : Z := fun j => (extend k (point s t) j).re

structure Layer where
  outer : EndpointRelation.Form
  inner : EndpointRelation.Form
  link : EndpointRelation.Form
  radius : ℚ
  bound : ℚ

structure Data where
  n : ℕ
  layers : Fin (n+1) → Layer
  R : ℚ
  order : ℕ
  L : ℚ
  h : ℚ
  num : Coord → MvPolynomial Coord ℚ
  den : MvPolynomial Coord ℚ
  law : MvPolynomial Coord ℚ
  K : ℚ
  r : ℚ
  d : ℚ
  noise : ℚ
  answer : ℚ

variable (c : Data)

def layer (j : ℕ) := c.layers ⟨min j c.n,Nat.lt_succ_of_le (min_le_right ..)⟩
def radius (j : ℕ) : ℝ := (layer c j).radius
def bound (j : ℕ) : ℝ := (layer c j).bound

structure Budget : Prop where
  pos : 0 ≤ (c.L:ℝ)
  probe : ∀ j ≤ c.n, Fits (radius c j) (bound c j) c.h
  left : ∀ j < c.n, Fits (radius c j) (bound c j) (radius c (j+1))
  right : ∀ j < c.n, Fits (radius c j) (bound c j) (gain c.L * radius c (j+1))
  next : ∀ j < c.n, gain c.L * (gain c.L * radius c (j+1)) ≤ bound c (j+1)

def record (z : Z) (b : Budget c) : Record c.n where
  scales := ⟨c.L,c.h,radius c,bound c,b.pos,b.probe,b.left,b.right,b.next⟩
  R := c.R
  order := c.order
  outer j := {x | EndpointRelation.holds (layer c j).outer x z}
  inner j := {x | EndpointRelation.holds (layer c j).inner x z}
  link j := EndpointRelation.holds (layer c j).link
  num i := (c.num i).map (algebraMap ℚ ℝ)
  den := c.den.map (algebraMap ℚ ℝ)
  law := c.law.map (algebraMap ℚ ℝ)
  K := c.K

/-- The caller fixes the chart and the output coordinate, and the
zero-parameter launch is tied to the query. -/
structure Pass (q : Query) (k : ChartData) (i : Physical) : Prop where
  budget : Budget c
  pin : start k 0 0 = EndpointRelation.start q
  safe : ∀ z ∈ closedBall (0 : Plane) (4*(c.d:ℝ)), ∀ j, (k j).safe z
  tests : Tests (record c (EndpointRelation.start q) budget) q.m q.T
    (start k) (extend k) i c.r c.d c.noise c.answer q.p

variable {c} {q : Query} {k : ChartData} {i : Physical}

theorem sound (ok : Pass c q k i) :
    start k 0 0 = EndpointRelation.start q ∧ 0 < (c.r:ℝ) ∧ (c.r:ℝ) ≤ c.d ∧
    ∃ g : ℝ → ℝ → ℝ,
      (∀ s t, |s| ≤ (c.r:ℝ) → |t| ≤ (c.r:ℝ)^2 →
        ∃ x v, Spatial.Clip.Arc (input q.m (start k s t)) x v q.T ∧
          (∀ y u, Spatial.Clip.Arc (input q.m (start k s t)) y u q.T →
            ∀ τ ∈ uIcc 0 (q.T:ℝ), x τ = y τ ∧ v τ = u τ) ∧
          g s t = physical (x q.T) (v q.T) i) ∧
      Smooth g c.d ∧ |(c.answer:ℝ) - EndpointReadout.mixed g| ≤ 1/2^q.p :=
  ⟨ok.pin,ok.tests.pos,ok.tests.short,EndpointReadout.sound
    ⟨ok.tests,fun z hz => analyticAt_pi_iff.mpr fun j => Expr.hol (ok.safe z hz j)⟩⟩

end ThreeBody.EndpointTicket
