module

public import ThreeBody.PowerTable
public import ThreeBody.PowerStability
public import ThreeBody.EscapeNewton
public import ThreeBody.EscapeCertificate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace ThreeBody.Escape.Power
open Cells

namespace Curve
variable (c : Curve) (Q : ℤ)
def x (t : ℝ) := U t*run c.pos t/(2*Q)
def v (t : ℝ) := 5*run c.vel t/(2*Q)
def a (t : ℝ) := run c.acc t/Q/U t^2

structure Correct (speed : ℤ) : Prop where
  launch : c.x Q 0 = 1
  rate : c.v Q 0 = speed
  dx : ∀ t ≥ 0, HasDerivAt (c.x Q) (c.v Q t) t
  dv : ∀ t ≥ 0, HasDerivAt (c.v Q) (c.a Q t) t

theorem correct (s : ℤ) (p : Table) (hq : 0 < Q) (hd : Q / 5 * 5 = Q) :
    (curve Q s p).Correct Q s := by
  let A := 2*Q - 2*init p
  let B := Q/5*s - A/2 - init (D p)
  let w := add (C B) (D p)
  have pos : 0 < (Q:ℝ) := by exact_mod_cast hq
  have X (t : ℝ) (h : U t ≠ 0) : (curve Q s p).x Q t =
      (U t*A+2*Real.log (U t)*B+2*run p t)/(2*Q) := by
    change U t * run (add [[A,B]] (liftH p)) t / _ = _
    simp [run,eval,val,H,L]
    field_simp
  have V (t : ℝ) : (curve Q s p).v Q t = 5*(A+(1+H t)*run w t)/(2*Q) := by
    change 5*run (add (C A) (liftH w)) t / _ = _
    simp [run]
  have h0 (p : Table) : run p 0 = init p := by norm_num [run,H,L,U,ev_init]
  constructor
  · rw [X 0 (up le_rfl).ne',h0]
    apply (div_eq_iff (by positivity)).mpr
    simp [A,U]
  · rw [V,h0]
    have e : 5*(A+2*init w) = s*(2*Q) := by
      have i : init w = B + init (D p) := by
        apply Int.cast_injective (α:=ℝ)
        rw [← h0,Int.cast_add,← h0]
        simp [run,w]
      have j : A/2*2 = A := by unfold A; omega
      rw [i]
      unfold B
      linarith [congrArg (s * ·) hd]
    simp [H,U]
    apply (div_eq_iff (by positivity)).mpr
    exact_mod_cast e
  · intro t ht
    have u := up ht
    have eq : (curve Q s p).x Q =ᶠ[nhds t]
        fun r => (U r*A+2*Real.log (U r)*B+2*run p r)/(2*Q) :=
      (du.continuousAt.eventually_ne u.ne').mono X
    rw [V]
    apply HasDerivAt.congr_of_eventuallyEq _ eq
    apply (((du.mul_const (A:ℝ)).fun_add (((du.log u.ne').const_mul 2).mul_const (B:ℝ))
      |>.fun_add ((drun p ht).const_mul 2) |>.div_const (2*Q:ℝ))).congr_deriv
    simp only [w,run,ev_add,ev_C,H]
    field_simp
    ring
  · intro t ht
    have u := up ht
    rw [show (curve Q s p).v Q = _ from funext V]
    apply ((((((dH ht).const_add 1).fun_mul (drun w ht)).const_add (A:ℝ)).const_mul 5)
      |>.div_const (2*Q:ℝ)).congr_deriv
    change _ = run (scale 25 (add (D w) (scale (-1) w))) t / Q / U t^2
    simp only [run,ev_add,ev_scale,Int.cast_ofNat,Int.cast_neg,Int.cast_one,H]
    field_simp
    ring

theorem bounds {t : ℝ} (ht : 0 ≤ t) (hq : 0 < Q) (h : safe Q c)
    {s : ℤ} (hs : c.Correct Q s) :
    1 ≤ run c.pos t/Q ∧ run c.pos t/Q ≤ 16 ∧ S t ≤ c.x Q t := by
  have pos : 0 < (Q:ℝ) := by exact_mod_cast hq
  simp only [safe,decide_eq_true_eq] at h
  refine ⟨(one_le_div pos).mpr ((Int.cast_le.mpr h.1).trans
    (floor _ _ _ (box ht).1 (box ht).2)),(div_le_iff₀ pos).mpr
    ((le_abs_self _).trans ((bound _ _ _ (box ht).1 (box ht).2).trans
    (by exact_mod_cast h.2.1))),?_⟩
  apply compare (fun z _ => line_deriv 1 2 z) hs.dx (by simp [hs.launch]) _ ht
  intro z hz
  have e : 4*(Q:ℝ) ≤ 5*(low c.vel:ℝ) := by exact_mod_cast h.2.2
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2*Q)).mpr
  unfold run
  linarith [floor c.vel _ _ (box hz).1 (box hz).2]

end Curve

namespace Proposal
variable (q : Proposal) {d : ℤ}

private theorem defects (ok : q.valid d) {t : ℝ} (ht : 0 ≤ t) :
    S t ≤ q.X.x q.Q t ∧ S t ≤ q.Y.x q.Q t ∧
    |q.X.a q.Q t - fx 1 (q.X.x q.Q t) (q.Y.x q.Q t)| ≤ 2048*(d/q.Q:ℝ)/S t^2 ∧
    |q.Y.a q.Q t - fy 1 (q.X.x q.Q t) (q.Y.x q.Q t)| ≤ 2048*(d/q.Q:ℝ)/S t^2 := by
  simp only [valid,tests,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hq,h5,hd,bl,bm,r,f,g⟩,hx⟩,hy⟩ := ok
  have pos : 0 < (q.Q:ℝ) := by exact_mod_cast hq
  have u := up ht
  obtain ⟨xl,xm,xx⟩ := q.X.bounds _ ht hq hx (Curve.correct _ _ _ hq h5)
  obtain ⟨yl,ym,yy⟩ := q.Y.bounds _ ht hq hy (Curve.correct _ _ _ hq h5)
  have tr (p : Table) (k : ℕ) (h : mass p ≤ d*q.Q^k) :
      |run p t| ≤ (d:ℝ)*q.Q^k :=
    (bound _ _ _ (box ht).1 (box ht).2).trans (by exact_mod_cast h)
  have l : 0 ≤ run q.b t/q.Q := div_nonneg
    ((by exact_mod_cast bl : (0:ℝ) ≤ low q.b).trans (floor _ _ _ (box ht).1 (box ht).2)) pos.le
  have m : run q.b t/q.Q ≤ 2 := (div_le_iff₀ pos).mpr
    ((le_abs_self _).trans ((bound _ _ _ (box ht).1 (box ht).2).trans (by exact_mod_cast bm)))
  have e := residual xl yl xm ym l m (u:=run q.X.acc t/(4*q.Q)) (v:=run q.Y.acc t/(4*q.Q))
    (d:=d/q.Q) (by
      apply le_trans _ ((div_le_div_of_nonneg_right (tr _ 3 r)
        (by positivity : (0:ℝ) ≤ (q.Q:ℝ)^4)).trans_eq (by field_simp : (d:ℝ)*q.Q^3/q.Q^4=d/q.Q))
      rw [← abs_of_pos (by positivity : (0:ℝ)<(q.Q:ℝ)^4),← abs_div]
      simp only [R,run,ev_add,ev_mul,ev_C,Int.cast_neg,Int.cast_pow]
      apply le_of_eq; congr 1; field_simp; ring) (by
      apply le_trans _ ((div_le_div_of_nonneg_right (tr _ 5 f)
        (by positivity : (0:ℝ) ≤ (q.Q:ℝ)^6)).trans_eq (by field_simp : (d:ℝ)*q.Q^5/q.Q^6=d/q.Q))
      rw [← abs_of_pos (by positivity : (0:ℝ)<(q.Q:ℝ)^6),← abs_div]
      simp only [F,B3,run,ev_add,ev_mul,ev_C,ev_scale,Int.cast_ofNat,Int.cast_pow]
      apply le_of_eq; congr 1; field_simp) (by
      have h := tr _ 3 g
      apply le_trans _ ((div_le_div_of_nonneg_right (h.trans
        (show (d:ℝ)*q.Q^3 ≤ 4*((d:ℝ)*q.Q^3) by linarith [abs_nonneg (run q.G t)]))
        (by positivity : (0:ℝ) ≤ 4*(q.Q:ℝ)^4)).trans_eq
        (by field_simp : 4*((d:ℝ)*q.Q^3)/(4*q.Q^4)=d/q.Q))
      rw [← abs_of_pos (by positivity : (0:ℝ)<4*(q.Q:ℝ)^4),← abs_div]
      simp only [G,B3,run,ev_add,ev_mul,ev_scale,Int.cast_ofNat,Int.cast_pow]
      apply le_of_eq; congr 1; field_simp; ring)
  have sc := Cell.scaled_force (q.X.x q.Q t) (q.Y.x q.Q t) (show 0 < U t/2 by positivity)
  have z (c : Curve) : c.x q.Q t / (U t/2) = run c.pos t/q.Q := by
    unfold Curve.x; field_simp
  rw [z,z] at sc
  rw [← sc.1,← sc.2] at e
  have aux (c : Curve) (a : ℝ)
      (h : |run c.acc t/(4*q.Q) - a*(U t/2)^2| ≤ 512*(d/q.Q:ℝ)) :
      |c.a q.Q t-a| ≤ 2048*(d/q.Q:ℝ)/S t^2 := by
    have nd : (0:ℝ) ≤ d := by exact_mod_cast hd
    apply le_trans (b:=2048*(d/q.Q:ℝ)/U t^2)
    · unfold Curve.a
      rw [div_sub' (by positivity : (U t)^2 ≠ 0),abs_div,abs_of_pos (by positivity : 0 < U t^2)]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      rw [show run c.acc t/q.Q - U t^2*a = 4*(run c.acc t/(4*q.Q)-a*(U t/2)^2) by field_simp; ring,
        abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
      linarith
    · have := sp ht
      gcongr
      unfold S U; linarith
  exact ⟨xx,yy,aux _ _ e.1,aux _ _ e.2⟩

theorem trajectory (ok : q.valid d) (f : Flight 1) {T : ℝ} (ht : 0 ≤ T) :
    |f.x T - q.X.x q.Q T| ≤ T*(8388608*(d/q.Q:ℝ)) ∧
    |f.u T - q.X.v q.Q T| ≤ 8388608*(d/q.Q:ℝ) ∧
    |f.v T - q.Y.v q.Q T| ≤ 8388608*(d/q.Q:ℝ) := by
  have good := ok
  simp only [valid,tests,Bool.and_eq_true,decide_eq_true_eq] at good
  obtain ⟨⟨⟨hq,h5,hd,_⟩,_⟩,_⟩ := good
  have nd : (0:ℝ) ≤ d := by exact_mod_cast hd
  have pos : 0 < (q.Q:ℝ) := by exact_mod_cast hq
  have X : q.X.Correct q.Q 3 := Curve.correct _ _ _ hq h5
  have Y : q.Y.Correct q.Q 7 := Curve.correct _ _ _ hq h5
  let D := 2048*(d/q.Q:ℝ)
  have F (t : ℝ) (hs : 0 ≤ t) (r : ℝ)
      (ex : |f.x t - q.X.x q.Q t| ≤ t*r) (ey : |f.y t - q.Y.x q.Q t| ≤ t*r) (hr : 0 ≤ r) :
      |fx 1 (f.x t) (f.y t) - q.X.a q.Q t| ≤ (11*r+D)/S t^2 ∧
      |fy 1 (f.x t) (f.y t) - q.Y.a q.Q t| ≤ (11*r+D)/S t^2 := by
    obtain ⟨xx,yy,u,v⟩ := q.defects ok hs
    have s := sp hs
    have l : 1 ≤ f.x t/S t := (one_le_div s).mpr (flight_floor f hs)
    have m : 1 ≤ f.y t/S t := (one_le_div s).mpr (by unfold S; linarith [f.yb t hs])
    have n := (one_le_div s).mpr xx
    have o := (one_le_div s).mpr yy
    have diff (a b : ℝ) (e : |a-b| ≤ t*r) : |a/S t-b/S t| ≤ r/2 := by
      rw [← sub_div,abs_div,abs_of_pos s,div_le_iff₀ s]
      unfold S
      linarith
    have a := (force_changes one_pos l m n o (diff _ _ ex) (diff _ _ ey)).1
    have b := (force_changes one_pos m l o n (diff _ _ ey) (diff _ _ ex)).2
    obtain ⟨i,j⟩ := Cell.scaled_force (f.x t) (f.y t) s
    obtain ⟨k,w⟩ := Cell.scaled_force (q.X.x q.Q t) (q.Y.x q.Q t) s
    rw [← i,← k,← sub_mul,abs_mul,abs_of_pos (by positivity : 0 < S t^2)] at a
    rw [← j,← w,← sub_mul,abs_mul,abs_of_pos (by positivity : 0 < S t^2)] at b
    rw [abs_sub_comm] at u v
    rw [add_div]
    exact ⟨(abs_sub_le _ _ _).trans (add_le_add
      ((le_div_iff₀ (by positivity)).mpr (by linarith)) u),
      (abs_sub_le _ _ _).trans (add_le_add
      ((le_div_iff₀ (by positivity)).mpr (by linarith)) v)⟩
  have e := stable (d:=D) (by unfold D; positivity)
    (fun t hs => (f.dx t hs).fun_sub (X.dx t hs)) (fun t hs => (f.dy t hs).fun_sub (Y.dx t hs))
    (fun t hs => (f.du t hs).fun_sub (X.dv t hs)) (fun t hs => (f.dv t hs).fun_sub (Y.dv t hs))
    (by simp [f.x0,X.launch]) (by simp [f.y0,Y.launch])
    (by simp [f.u0,X.rate]) (by simp [f.v0,Y.rate]) F ht
  rwa [show D*4096 = 8388608*(d/q.Q:ℝ) by unfold D; ring] at e

theorem distance (ok : q.valid d) {T : ℝ} (ht : 0 ≤ T)
    {p v : Path 3} (h : Launch 1 (Set.Icc 0 T) p v) :
    |separation (p T 0) (p T 1) - U T*run q.X.pos T/q.Q| ≤
      16777216*T*(d/q.Q:ℝ) := by
  obtain ⟨f⟩ := exists_flight one_pos le_rfl
  have hf : Launch 1 (Set.Ici 0) f.position f.velocity :=
    ⟨f.solves one_pos,by simp [Flight.position,f.x0,f.y0],by simp [Flight.velocity,f.u0,f.v0]⟩
  have e := (q.trajectory ok f ht).1
  rw [base_unique h hf ht]
  change |f.base T - _| ≤ _
  rw [f.base_eq ht,show U T*run q.X.pos T/q.Q = 2*q.X.x q.Q T by unfold Curve.x; field_simp,
    ← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Proposal
end ThreeBody.Escape.Power
