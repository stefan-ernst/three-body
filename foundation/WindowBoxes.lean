module
public import WindowTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rational strict signs for a diameter and a tidal observation.
No division, root extraction or real comparisons in the tests. -/
@[expose] public section
namespace ThreeBody.Window
open Space Space.Burrau Space.Tidal Space.Tidal.Detection
open scoped RealInnerProductSpace

structure Ball where
  c : ℚ
  r : ℚ

namespace Ball

def fixed (q : ℚ) : Ball := ⟨q,0⟩
instance : Add Ball := ⟨fun a b => ⟨a.c+b.c,a.r+b.r⟩⟩
instance : Sub Ball := ⟨fun a b => ⟨a.c-b.c,a.r+b.r⟩⟩
instance : Mul Ball := ⟨fun a b => ⟨a.c*b.c,a.r*(|b.c|+b.r)+|a.c| * b.r⟩⟩
def power (a : Ball) : ℕ → Ball
  | 0 => fixed 1
  | n+1 => power a n * a
instance : Pow Ball ℕ := ⟨power⟩
def below (a b : Ball) := decide (a.c+a.r < b.c-b.r)
def Has (a : Ball) (x : ℝ) := |x-a.c| ≤ a.r

variable {a b : Ball} {x y : ℝ}

lemma exactBall (q : ℚ) : (fixed q).Has q := by simp [Has,fixed]

lemma Has.add (h : a.Has x) (k : b.Has y) : (a+b).Has (x+y) := by
  change |x+y-((a.c+b.c:ℚ):ℝ)| ≤ ((a.r+b.r:ℚ):ℝ)
  rw [Rat.cast_add,Rat.cast_add,add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add h k)

lemma Has.sub (h : a.Has x) (k : b.Has y) : (a-b).Has (x-y) := by
  change |x-y-((a.c-b.c:ℚ):ℝ)| ≤ ((a.r+b.r:ℚ):ℝ)
  rw [Rat.cast_sub,Rat.cast_add,sub_sub_sub_comm]
  exact (abs_sub ..).trans (add_le_add h k)

lemma Has.mul (h : a.Has x) (k : b.Has y) : (a*b).Has (x*y) := by
  change |x*y-((a.c*b.c:ℚ):ℝ)| ≤ ((a.r*(|b.c|+b.r)+|a.c| * b.r:ℚ):ℝ)
  push_cast
  have hy : |y| ≤ |(b.c:ℝ)|+b.r := by
    simpa using (abs_add_le (b.c:ℝ) (y-b.c)).trans (add_le_add le_rfl k)
  rw [show x*y-a.c*b.c = (x-a.c)*y+a.c*(y-b.c) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul h hy (abs_nonneg _) ((abs_nonneg _).trans h))
    (mul_le_mul_of_nonneg_left k (abs_nonneg _))

lemma Has.pow (h : a.Has x) (n : ℕ) : (a^n).Has (x^n) := by
  induction n with
  | zero =>
    change (fixed 1).Has (x^0)
    simpa only [pow_zero,Rat.cast_one] using exactBall 1
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma Has.lt (h : a.Has x) (k : b.Has y) (ok : below a b = true) : x < y := by
  have e : (a.c:ℝ)+a.r < b.c-b.r := by exact_mod_cast of_decide_eq_true ok
  linarith only [(abs_le.mp h).2,(abs_le.mp k).1,e]

abbrev Row := Body → Ball
abbrev Box := Body → Row
def Covers (u : Row) (v : E) := ∀ i, (u i).Has (v i)
def Contains (p : Box) (P : Triple3) :=
  Covers (p 0) P.1 ∧ Covers (p 1) P.2.1 ∧ Covers (p 2) P.2.2

def dot (u v : Row) := u 0*v 0 + u 1*v 1 + u 2*v 2
def scale (a : Ball) (u : Row) : Row := fun i => a * u i
variable {u v : Row} {A B : E} {P Z : Triple3} {p z : Box}

lemma Covers.sub (h : Covers u A) (k : Covers v B) : Covers (u-v) (A-B) :=
  fun i => (h i).sub (k i)

lemma Covers.scale (h : Covers u A) (k : a.Has x) : Covers (Ball.scale a u) (x • A) :=
  fun i => k.mul (h i)

lemma Covers.dot (h : Covers u A) (k : Covers v B) : (Ball.dot u v).Has ⟪A,B⟫ := by
  rw [Space.dot3]
  exact (((h 0).mul (k 0)).add ((h 1).mul (k 1))).add ((h 2).mul (k 2))

def inside (p : Box) (R : ℚ) : Bool :=
  let small := fun u => below (dot u u) (fixed R ^ 2)
  small (p 0-p 1) && small (p 0-p 2) && small (p 2-p 1)

theorem inside_sound {R : ℚ} (r : 0 < (R:ℝ)) (h : Contains p P)
    (ok : inside p R = true) : size P < R := by
  have small {w : Row} {C : E} (hw : Covers w C)
      (s : below (dot w w) (fixed R ^ 2) = true) : ‖C‖ < R := by
    have d := (hw.dot hw).lt ((exactBall R).pow 2) s
    rw [real_inner_self_eq_norm_sq] at d
    exact (sq_lt_sq₀ (norm_nonneg _) r.le).mp d
  simp only [inside,Bool.and_eq_true] at ok
  exact max_lt (small (h.1.sub h.2.1) ok.1.1)
    (max_lt (small (h.1.sub h.2.2) ok.1.2) (small (h.2.2.sub h.2.1) ok.2))

def six (p k g n h u V D J : Ball) : Bool :=
  below (fixed 0) h && below (fixed 0) D &&
  below (fixed 4*p^2*u) (V*h^2) &&
  below (fixed 256*n^2*p^6*V) (fixed 9*D^4) &&
  below (fixed 1024*g^4*p^12*u^3) (k^2*D^4*V^2*h^6) &&
  below (fixed 36*g^2*p^6*u^2) (J*D^2*V*h^4)

theorem six_sound {p k g n h u v d j : Ball} {P K G N H U V D J : ℝ}
    (hp : p.Has P) (hk : k.Has K) (hg : g.Has G) (hn : n.Has N)
    (hh : h.Has H) (hu : u.Has U) (hv : v.Has V) (hd : d.Has D) (hj : j.Has J)
    (ok : six p k g n h u v d j = true) : Six P K G N H U V D J := by
  simp only [six,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨s₁,s₂⟩,s₃⟩,s₄⟩,s₅⟩,s₆⟩ := ok
  constructor
  · simpa using (exactBall 0).lt hh s₁
  · simpa using (exactBall 0).lt hd s₂
  · simpa using (((exactBall 4).mul (hp.pow 2)).mul hu).lt (hv.mul (hh.pow 2)) s₃
  · simpa using ((((exactBall 256).mul (hn.pow 2)).mul (hp.pow 6)).mul hv).lt
      ((exactBall 9).mul (hd.pow 4)) s₄
  · simpa using ((((exactBall 1024).mul (hg.pow 4)).mul (hp.pow 12)).mul (hu.pow 3)).lt
      ((((hk.pow 2).mul (hd.pow 4)).mul (hv.pow 2)).mul (hh.pow 6)) s₅
  · simpa using ((((exactBall 36).mul (hg.pow 2)).mul (hp.pow 6)).mul (hu.pow 2)).lt
      (((hj.mul (hd.pow 2)).mul hv).mul (hh.pow 4)) s₆

def observe (m : Body → ℚ) (p : Box) : Row :=
  scale (fixed (m 1+m 2)) (p 0-p 1) - scale (fixed (m 2)) (p 2-p 1)

def outside (m : Body → ℚ) (p z : Box) (R : ℚ) : Bool :=
  let k := fixed (m 1+m 2)
  let X := p 2-p 1
  let W := z 2-z 1
  let Y := observe m p
  let V := dot Y Y
  let r := dot X X
  let w := dot W W
  below (k^2 * fixed R^2) V &&
    six k k (fixed (m 0)) (fixed (m 0+m 1+m 2)) (fixed 4*k^2-r*w^2)
      (fixed 256*k^4*r) V (dot Y (observe m z)) (r*w-(dot X W)^2)

variable {m : Body → ℚ} {R : ℚ}

noncomputable def law (m : Body → ℚ) (hm : ∀ i, 0 < (m i:ℝ)) : Masses :=
  ⟨m 0,m 1,m 2,1,hm 0,hm 1,hm 2,one_pos⟩

theorem outside_sound (hm : ∀ i, 0 < (m i:ℝ)) (r : 0 < (R:ℝ))
    (a : Contains p P) (b : Contains z Z) (ok : outside m p z R = true) :
    Detection.Test (law m hm) P Z ∧ R < outerRadius (law m hm) P := by
  let M := law m hm
  have k : (fixed (m 1+m 2)).Has (M.m₂+M.m₃) := by
    simpa only [M,law,Rat.cast_add] using exactBall (m 1+m 2)
  have obs {s : Box} {S : Triple3} (hs : Contains s S) :
      Covers (observe m s) (observer M S) :=
    ((hs.1.sub hs.2.1).scale k).sub ((hs.2.2.sub hs.2.1).scale (exactBall (m 2)))
  have v := (obs a).dot (obs a)
  have x := a.2.2.sub a.2.1
  have w := b.2.2.sub b.2.1
  have xx := x.dot x
  have ww := w.dot w
  obtain ⟨far,tests⟩ := Bool.and_eq_true_iff.mp ok
  constructor
  · have e := six_sound k k (exactBall (m 0)) (exactBall (m 0+m 1+m 2))
      (((exactBall 4).mul (k.pow 2)).sub (xx.mul (ww.pow 2)))
      (((exactBall 256).mul (k.pow 4)).mul xx) v ((obs a).dot (obs b))
      ((xx.mul ww).sub ((x.dot w).pow 2)) tests
    simpa only [Detection.Test,gm,attraction,Detection.gravity,Masses.total,M,law,
      Rat.cast_add,Rat.cast_ofNat,one_mul,Tidal.spin,real_inner_self_eq_norm_sq,moment_norm,pair] using e
  · have d := ((k.pow 2).mul ((exactBall R).pow 2)).lt v far
    rw [outer_square] at d
    exact (sq_lt_sq₀ r.le (norm_nonneg _)).mp
      ((mul_lt_mul_iff_right₀ (pow_pos (add_pos M.h₂ M.h₃) 2)).mp d)

end Ball
end ThreeBody.Window
