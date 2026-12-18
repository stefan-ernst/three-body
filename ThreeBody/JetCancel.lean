module

public import ThreeBody.JetCell
public import ThreeBody.JetTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! TB-75. The actual reference factors agree with the formal identities
through order D. The residuals with a source derivative agree below D. -/
@[expose] public noncomputable section
namespace ThreeBody.BlockLearn.Reference
open BlockArc BlockCheck JetSeam JetTail Form MvPolynomial

theorem agreeMap (N : ℕ) : JetMap (Agree N) :=
  ⟨Agree.zero N, Agree.one N, Agree.add, Agree.sub, Agree.mul⟩

theorem clock (c : Setup) (q : Query) :
    (PowerSeries.C (rate c:ℝ) : S) * PowerSeries.C (c.step q:ℝ) = PowerSeries.C (q.σ:ℝ) := by
  rw [← map_mul]
  congr 1
  unfold rate Setup.step
  push_cast
  field_simp

variable {c : Setup} {q : Query} {mesh : ℕ → Z} {flow : ℕ → Z → Z}
  {R J : ℝ} {g m i : ℕ}

theorem path_eq (l : Coord) :
    path (Cell.data c q mesh flow R J g) i l =
      fun j => PowerSeries.coeff j.val (z c q mesh i l) := by
  funext j
  rw [z, Cell.coeff_poly]
  rfl

theorem tangent_eq (hi : i < 2^c.n) (l b : Coord) :
    tangent (Cell.slope (Cell.data c q mesh flow R J g)) i l b =
      fun j => PowerSeries.coeff j.val (U c q mesh flow i l b) := by
  funext j
  simp [tangent,Cell.slope,Setup.Data.label,Setup.extra,Setup.address_tick i hi,
    Setup.Data.shifted,Setup.Data.observe,Cell.data,U]

abbrev ref (c : Setup) (q : Query) (mesh : ℕ → Z) (flow : ℕ → Z → Z)
    (R J : ℝ) (g : ℕ) :=
  let F := Cell.data c q mesh flow R J g
  reference F (Cell.slope F)

variable (J : ℝ) (g : ℕ)

theorem state_match (l : Coord) :
    Agree (c.D+1) ((ref c q mesh flow R J g).z i l) (z c q mesh i l) := by
  simp only [ref,reference,path_eq]
  exact Agree.series ..

theorem tangent_match (hi : i < 2^c.n) (l b : Coord) :
    Agree (c.D+1) ((ref c q mesh flow R J g).U src i l b) (U c q mesh flow i l b) := by
  simp only [ref,reference,Matrix.of_apply,tangent_eq hi]
  exact Agree.series ..

theorem inverse_match (hi : i < 2^c.n) (l b : Coord) :
    Agree (c.D+1) ((ref c q mesh flow R J g).inverse i l b)
      (source (mesh 0) (z c q mesh i) (U c q mesh flow i) l b) :=
  (agreeMap _).inv (fun j => Agree.C _ (mesh 0 j)) (state_match J g)
    (tangent_match J g hi) l b

theorem ode_cancel (l : Coord) :
    let f := ref c q mesh flow R J g
    Agree c.D (rat q.σ * field (rat ∘ q.m) (f.z i) l - rat (rate c) * pderiv src (f.z i l)) 0 := by
  let f := ref c q mesh flow R J g
  have hs : ∀ k, Agree (c.D+1) (f.z i k) (z c q mesh i k) := state_match J g
  have rhs := (agreeMap _).rhs (fun j => Agree.C _ (q.m j:ℝ)) hs l
  have e := ((Agree.C _ (q.σ:ℝ)).mul (rhs.mono (Nat.le_succ _))).sub
    ((Agree.C _ (rate c:ℝ)).mul (hs l).deriv)
  rw [z,Cell.formal_ode,← mul_assoc,clock,sub_self] at e
  exact e

namespace Cells
variable (h : Cells c q mesh flow R m)
include h
theorem diagonal_cancel (hi : i < 2^c.n) (l b : Coord) :
    Agree c.D ((ref c q mesh flow R J g).diagonal i l b) 0 := by
  let f := ref c q mesh flow R J g
  have eu : ∀ l b, Agree (c.D+1) (f.U src i l b) (U c q mesh flow i l b) := tangent_match J g hi
  have ev : ∀ l b, Agree (c.D+1) (f.inverse i l b)
      (source (mesh 0) (z c q mesh i) (U c q mesh flow i) l b) := inverse_match J g hi
  have e := (agreeMap _).sum fun k => (eu l k).mul (ev k b)
  rw [← Matrix.mul_apply, ← Matrix.mul_apply, h.inverse hi, Matrix.one_apply] at e
  have one : Agree (c.D+1) (if l = b then 1 else 0) (if l = b then 1 else 0) := by
    split
    · exact Agree.one _
    · exact Agree.zero _
  have eq := one.sub e
  rw [sub_self] at eq
  exact eq.mono (Nat.le_succ _)

theorem transport_cancel (hi : i < 2^c.n) (l b : Coord) :
    Agree c.D ((ref c q mesh flow R J g).transportError q (rate c) i l b) 0 := by
  let f := ref c q mesh flow R J g
  let V := source (mesh 0) (z c q mesh i) (U c q mesh flow i)
  let A := fun k => Flat.directional (fun j => PowerSeries.C (q.m j:ℝ)) (z c q mesh i)
    (Pi.single b 1) k
  have ev : ∀ k, Agree (c.D+1) (f.inverse i l k) (V l k) := inverse_match J g hi l
  have es : ∀ k, Agree (c.D+1) (f.z i k) (z c q mesh i k) := state_match J g
  have ea (k) : Agree (c.D+1) (f.A q i k b) (PowerSeries.C (q.σ:ℝ) * A k) :=
    (Agree.C _ _).mul ((agreeMap _).direction (fun j => Agree.C _ (q.m j:ℝ)) es
      ((agreeMap _).basis b) k)
  have e := ((Agree.C _ (rate c:ℝ)).mul (ev b).deriv).add
    (((agreeMap _).sum fun k => (ev k).mul (ea k)).mono (Nat.le_succ _))
  have eq : PowerSeries.C (rate c:ℝ) * PowerSeries.derivative (V l b) +
      ∑ k, V l k * (PowerSeries.C (q.σ:ℝ) * A k) = 0 := by
    have back := congrArg (PowerSeries.C (rate c:ℝ) * ·) (h.backward hi l b)
    rw [mul_add,Finset.mul_sum,mul_zero] at back
    refine Eq.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => ?_)) back
    rw [mul_left_comm (PowerSeries.C (rate c:ℝ)), ← mul_assoc (PowerSeries.C (rate c:ℝ)),clock]
  rw [eq] at e
  exact e

end Cells
end ThreeBody.BlockLearn.Reference
