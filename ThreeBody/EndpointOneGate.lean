module

public import ThreeBody.EndpointOneRun
public import ThreeBody.EndpointGuardRun
public import ThreeBody.BlockEmit
import Mathlib.Tactic.Linarith

/-! TB-108. Charge the exact one-stage test, including the query
length and both branches of the fifth-power radius calculation. -/
@[expose] public section
namespace ThreeBody.EndpointDiscovery.OneStage.Clock
open BlockArc BlockCheck BlockLearn.Binary Wire

theorem query_length : Fast query unary query.len := by
  have r := Emit.plain (ι := Unit) Emit.rational
  have row := r.fixed Scan.rat 3
  have pts := row.fixed Input.rows 3
  have last := r.pair Scan.rat (Emit.plain (ι := Unit) Emit.header)
  obtain ⟨g,v,eq⟩ := row.pair Input.rows (pts.pair Input.pts (pts.pair Input.pts last))
  refine ((Fast.length Scan.bit).comp (v.comp Input.fields)).congr fun q => ?_
  exact congrArg List.length (eq () (q.m,q.x,q.v,q.T,q.p))

private theorem coord (i : Coord) : Fast query rat (fun q => coordSquare q i) := by
  cases i with
  | inl i => exact Fraction.square.comp (Input.phys i)
  | inr e => exact Fraction.inv.comp (Input.square (left e) (right e))

theorem norm_square : Fast query rat u := by
  have aux (l : Finset Coord) (h : l.Nonempty) :
      Fast query rat (fun q => l.sup' h (coordSquare q)) := by
    induction h using Finset.Nonempty.cons_induction with
    | singleton i => simpa using coord i
    | cons i l hi h ih =>
      exact ((coord i).qmax ih Scan.query).congr fun q => by rw [Finset.sup'_cons h]
  exact aux _ _

def charge (q : Query) := 20 * |q.T| * EndpointPolynomial.size q.m

variable {ι : Type} {s : Scope ι} {q : ι → Query}

private theorem scalars (x : s.Has query q) :
    s.Has rat (fun i => Fifth.a (charge (q i)) (u (q i))) ∧
    s.Has rat (fun i => Fifth.b (charge (q i)) (u (q i))) ∧
    s.Has rat (fun i => Fifth.gap (charge (q i)) (u (q i))) := by
  have a := ((s.constant rat 20).qmul ((x.map Input.date).map Fraction.absolute)).qmul
    (EndpointTensor.Machine.size_run x)
  have v := x.map norm_square
  have t := (s.constant rat 10).qmul v
  have z := v.map Fraction.square
  have c := s.constant rat 5
  have one := s.constant rat 1
  have l := one.qsub (a.qmul ((one.qadd t).qadd (c.qmul z)))
  have r := a.qmul ((c.qadd t).qadd z)
  exact ⟨l,r,(l.map Fraction.square).qsub ((r.map Fraction.square).qmul v)⟩

theorem test (x : s.Has query q) : s.Has bit (fun i => fits (q i)) := by
  obtain ⟨a,_,d⟩ := scalars x
  have z := s.constant rat 0
  have h := Scope.Checks.and (x.map Input.ordinary)
    (Scope.Checks.and (z.apply₂ a Fraction.le) (z.apply₂ d Fraction.le))
  refine Scope.Has.congr h fun i => ?_
  by_cases mass : ∀ j, 0 < (q i).m j
  · simp only [fits,charge,A,EndpointPolynomial.sharp mass,and_assoc]
  · simp [fits,mass]

theorem unit {r : Query} (yes : fits r = true) : |r.T| ≤ 1 := by
  obtain ⟨mass,_,safe⟩ := (fits_iff r).mp yes
  have le := (le_mul_of_one_le_right (nonneg r)
    (one_le_pow₀ (by simp : 1 ≤ 1+‖EndpointRelation.start r‖) (n := 5))).trans safe
  have c : 1 ≤ Signs.scale r.m := by
    rw [EndpointPolynomial.sharp mass,EndpointTensor.Machine.size_eq]
    linarith [abs_nonneg (r.m 0),abs_nonneg (r.m 1),abs_nonneg (r.m 2)]
  have b : A r ≤ 1 := by exact_mod_cast le
  unfold A at b
  linarith [le_mul_of_one_le_right (by positivity : 0 ≤ 20*|r.T|) c]

theorem orders (x : s.Has query q) : s.Has unary (fun i => Fifth.bits (height (q i))) ∧
    s.Has unary (fun i => order (q i)) := by
  have L := x.map query_length
  have h := (s.constant unary 3).mul
    ((((L.add L).map Fast.succ).mul (s.constant unary 2)).map Fast.succ)
  have k := ((s.constant unary 17).mul h).add (s.constant unary 51)
  have w := (((s.constant unary 4).mul k).add h).add (s.constant unary 2)
  exact ⟨k,(((x.map Input.precision).add (s.constant unary 5)).add w).add (s.constant unary 2)⟩

theorem radius_run (x : s.Has query q) (ok : ∀ i, fits (q i) = true) :
    s.Has rat (fun i => radius (q i)) := by
  obtain ⟨a,b,d⟩ := scalars x
  have k := (orders x).1
  have z := d.apply₂ (s.constant rat 0) Fraction.equal
  have root := k.apply₂ ((x.map norm_square).map Fraction.inv) Fraction.inverseRoot
  have one := s.constant rat 1
  have y := Scope.Has.ifThen Scan.rat z (a.qdiv b) (root.qadd (one.qdiv (k.map Fast.powTwo)))
  refine (one.qadd y).congr fun i => ?_
  rw [radius,Fifth.upper,A,EndpointPolynomial.sharp ((fits_iff _).mp (ok i)).1]
  rfl

end ThreeBody.EndpointDiscovery.OneStage.Clock
