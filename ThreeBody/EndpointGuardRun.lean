module
public import ThreeBody.BlockComplete
public import ThreeBody.EndpointTableSearch
import Mathlib.Tactic.Ring

/-! TB-119. The rational budget tests and the final 18-coordinate
projection. The safety comparison uses the reconstructed charge. -/
@[expose] public section
namespace ThreeBody.EndpointTensor.Machine
open BlockArc BlockLearn BlockLearn.Binary Wire BlockCheck EndpointSquare

private theorem size_eq (m : Body → ℚ) :
    EndpointPolynomial.size m = 45 + 12*(|m 0|+|m 1|+|m 2|) := by
  open EndpointPolynomial in
    simp [EndpointPolynomial.size,Fintype.sum_sum_type,Fintype.sum_prod_type,
      Fin.sum_univ_three,Body,raw,pos,vel,sum3,sub,mul,power,num,var,EndpointPolynomial.weight]
  ring

variable {ι : Type} {s : Scope ι} {a : ι → Plan} {q : ι → Query}

theorem size_run (v : s.Has query q) :
    s.Has rat (fun i => EndpointPolynomial.size (q i).m) := by
  have m (j) := (v.map (Input.massAt j)).map Fraction.absolute
  exact ((s.constant rat 45).qadd ((s.constant rat 12).qmul
    (((m 0).qadd (m 1)).qadd (m 2)))).congr fun _ => (size_eq _).symm

theorem test_run (v : s.Has query q) (box : s.Has unary (fun i => (a i).box))
    (h : s.Has rat (fun i => (a i).h (q i))) (d : s.Has unary (fun i => (a i).d))
    (e : s.Has unary (fun i => (a i).exponent)) (n : s.Has unary (fun i => (a i).N))
    (g : s.Has state (fun i => (a i).guard (q i))) :
    s.Checks (fun i => (a i).Test (q i)) := by
  have B := box.map Fast.castUnary
  have R := (s.constant rat 4).qmul B
  have fit := (s.constant rat 1).apply₂ B Fraction.le
  have safe := (((s.constant rat 5).qmul ((h.map Fraction.absolute).qmul (size_run v))).qmul
    ((s.constant unary 5).apply₂ R Fraction.power)).apply₂ (s.constant rat (1/4)) Fraction.le
  have fine := ((n.apply₂ ((s.constant rat 11).qmul R) Fraction.power).qmul
    ((s.constant rat 1).qdiv (d.map Fast.powTwo))).apply₂ (v.map Input.tolerance) Fraction.le
  have high := e.apply₂ ((s.constant rat 2).qmul B) Fraction.power
  have ok : s.Checks (fun i => ∀ j, (a i).guard (q i) j ≤ (2*(a i).B)^(a i).exponent) :=
    Scope.Checks.all fun j => (g.coord j).apply₂ high Fraction.le
  have base := Scope.Checks.and (v.map Input.ordinary)
    (Scope.Checks.and fit (Scope.Checks.and safe (Scope.Checks.and fine ok)))
  exact Scope.Has.congr base fun i => decide_eq_decide.mpr (by
    simp only [Plan.Test,Plan.err,Plan.R,Plan.B,and_assoc])

end ThreeBody.EndpointTensor.Machine
