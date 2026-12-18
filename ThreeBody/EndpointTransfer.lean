module

public import ThreeBody.EndpointSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-114. Order-independent gain for the entire truncated sum.
Use the same transfer in both directions: the polynomial guard
gives room for a true cell; a given ordinary arc gives room for
the polynomial without assuming its guard. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointSquare
open BlockArc BlockLearn BlockCheck EndpointDomain
open EndpointRelation (start)
open MvPolynomial

private theorem gain {m : Body → ℚ} {h : ℚ} {R : ℝ} (safe : Cell.Safe m h R)
    {x y : Z} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (i : Coord) (d : ℕ) :
    |(∑ j ∈ Finset.range d, eval x (Cell.poly m h j i)) -
      (∑ j ∈ Finset.range d, eval y (Cell.poly m h j i))| ≤ 10*R*‖x-y‖ := by
  have hr := zero_le_one.trans safe.1
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ j ∈ Finset.range d, (5*R*‖x-y‖)*(1/2:ℝ)^j := by
      refine Finset.sum_le_sum fun j _ => ?_
      have deg : ((Cell.poly m h j i).totalDegree : ℝ) ≤ 5*((j:ℝ)+1) := by
        exact_mod_cast (safe.small.deg i j).trans (by omega : 5*j+1 ≤ 5*(j+1))
      have count : (j:ℝ)+1 ≤ 2^j := by exact_mod_cast Nat.lt_two_pow_self (n := j)
      apply (CellLie.eval_lip safe.1 hx hy _).trans
      apply (mul_le_mul_of_nonneg_right
        (mul_le_mul (safe.small.weighted i j) (deg.trans
          (mul_le_mul_of_nonneg_left count (by norm_num))) (by positivity) (by positivity))
        (norm_nonneg (x-y))).trans
      rw [show (1/2:ℝ) = 1/4*2 by norm_num,mul_pow]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (sum_geometric_two_le d)
        (by positivity : 0 ≤ 5*R*‖x-y‖)).trans_eq (by ring)

namespace Plan
variable {a : Plan} {q : Query}

structure Budget (a : Plan) (q : Query) : Prop where
  box : 1 ≤ a.B
  step : 5*(|a.h q| * EndpointPolynomial.size q.m)*a.R^5 ≤ 1/4
  fine : a.err a.N ≤ q.tolerance

namespace Budget
variable (g : a.Budget q)
include g

theorem big : 1 ≤ (a.B : ℝ) := by exact_mod_cast g.box

theorem radius : (a.R:ℝ) = 4*(a.B:ℝ) ∧ 1 ≤ (a.R:ℝ) := by
  rw [R,Rat.cast_mul,Rat.cast_ofNat]
  exact ⟨rfl,by linarith [g.big]⟩

theorem safe : Cell.Safe q.m (a.h q) a.R := by
  have step := (Rat.cast_le (K := ℝ)).mpr g.step
  push_cast at step
  refine ⟨g.radius.2,le_trans ?_ step⟩
  have rp := zero_le_one.trans g.radius.2
  gcongr
  exact EndpointPolynomial.scale_le _

theorem small {k : ℕ} (hk : k ≤ a.N) : (a.err k:ℝ) ≤ 1 := by
  have e : a.err k ≤ a.err a.N := by
    apply mul_le_mul_of_nonneg_right _ (by positivity : (0:ℚ) ≤ 1/2^a.d)
    exact pow_le_pow_right₀ (by rw [R]; linarith [g.box]) hk
  have tol : q.tolerance ≤ 1 := by
    unfold Query.tolerance
    exact one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 1)
      (by linarith [one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) (n := q.p)]) |>.trans (by norm_num)
  exact_mod_cast (e.trans g.fine).trans tol

theorem advance {k : ℕ} {x y : Z} (arc : Cell.Arc q.m (a.h q) a.R x y)
    (room : ‖a.point q k‖ ≤ (a.R:ℝ)) (near : ‖a.point q k-x‖ ≤ (a.err k:ℝ)) :
    ‖a.point q (k+1)-y‖ ≤ (a.err (k+1):ℝ) := by
  have hx : ‖x‖ ≤ (a.R:ℝ) := by
    obtain ⟨w,rfl,_,hw⟩ := arc
    exact (hw 0 ⟨le_rfl,zero_le_one⟩).1
  have hr := zero_le_one.trans g.radius.2
  have e : ulp a.d ≤ (a.err k:ℝ) := by
    simp only [err,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]
    exact le_mul_of_one_le_left (ulp_pos a.d).le (one_le_pow₀ (by linarith [g.radius.2]))
  have nextErr : (a.err (k+1):ℝ) = 11*(a.R:ℝ)*(a.err k:ℝ) := by
    simp only [err,pow_succ,Rat.cast_mul,Rat.cast_ofNat]; ring
  rw [nextErr]
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg (by positivity) ((ulp_pos _).le.trans e))).mpr
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs,a.next]
  have tail := (g.safe.expansion arc).tail i a.d
  simp only [Cell.coeff_poly] at tail
  apply (abs_sub_le _ (∑ j ∈ Finset.range (a.d+1), eval x (Cell.poly q.m (a.h q) j i)) _).trans
  have first := (gain g.safe room hx i (a.d+1)).trans
    (mul_le_mul_of_nonneg_left near (by positivity))
  linarith [mul_le_mul_of_nonneg_left e hr]

end Budget

def record (a : Plan) (q : Query) : Data :=
  ⟨a.R,a.d,List.replicate (a.n+1) ([],[]),a.result q⟩

def close (a : Plan) (q : Query) (k : ℕ) (x : Z) :=
  ‖a.point q k - x‖ ≤ (a.err k:ℝ)

def admits (a : Plan) (q : Query) (j : ℕ) (x : Z) :=
  valid x ∧ ∃ k, k + 2^j ≤ a.N ∧ a.close q k x

def transports (a : Plan) (q : Query) (j : ℕ) (x y : Z) :=
  valid y ∧ ∀ k, k + 2^j ≤ a.N → a.close q k x → a.close q (k + 2^j) y

theorem sound (test : a.Test q) :
    Correct q.input q.T q.p (fun i => (a.result q i : ℝ)) := by
  have guard {k : ℕ} := a.guarded q test (k := k)
  obtain ⟨mass,apart,box,stepSize,fine,_⟩ := test
  have g : a.Budget q := ⟨box,stepSize,fine⟩
  have depth : top (a.record q) = a.n := by simp [top,record]
  have hs : step q (a.record q) = a.h q := by rw [step,depth,h]
  have init := a.initial q apart
  have pos {j k : ℕ} (hk : k + 2^j ≤ a.N) : k < a.N :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (by positivity)) hk
  have half (j : ℕ) : (2:ℕ)^(j+1) = 2^j + 2^j := by ring
  suffices c : Certified q (a.record q) (a.admits q) (a.transports q) from c.sound
  refine {
    mass := mass, apart := apart, launch := ?_, small := ?_,
    room := ?_, nest := ?_, middle := ?_, double := ?_, last := ?_,
    initial := fun _ hx => hx.1, base := ?_ }
  · rw [depth]
    refine ⟨⟨?_,rfl⟩,0,by simp [N],init⟩
    intro i j ne
    change 0 < separation (q.input.p i) (q.input.p j)
    rw [square_eq]
    exact Real.sqrt_pos.mpr (by exact_mod_cast apart i j ne)
  · rw [hs]
    exact g.safe
  · rintro x ⟨_,k,hk,near⟩
    change ‖x‖+1 ≤ (a.R:ℝ)
    unfold close at near
    rw [norm_sub_rev] at near
    linarith [norm_le_norm_sub_add x (a.point q k),guard (pos hk),
      g.small (pos hk).le,g.radius.1,g.big]
  · rintro j _ x ⟨vx,k,hk,near⟩
    rw [half,← add_assoc] at hk
    exact ⟨vx,k,(Nat.le_add_right ..).trans hk,near⟩
  · rintro j _ x y ⟨_,k,hk,near⟩ ⟨vy,left⟩
    rw [half,← add_assoc] at hk
    exact ⟨vy,k+2^j,hk,left k ((Nat.le_add_right ..).trans hk) near⟩
  · rintro j _ x y z _ ⟨_,left⟩ ⟨vz,right⟩
    refine ⟨vz,fun k hk near => ?_⟩
    rw [half,← add_assoc] at hk ⊢
    exact right _ hk (left _ ((Nat.le_add_right ..).trans hk) near)
  · rw [depth]
    intro y hy i
    have near := hy.2 0 (by simp [N]) init
    rw [zero_add,close] at near
    change |y (.inl i) - (a.result q i : ℝ)| ≤ _
    rw [result_eq,abs_sub_comm]
    have b : (a.err a.N : ℝ) ≤ 1/(10*2^q.p) := by
      simpa [Query.tolerance] using (Rat.cast_le (K := ℝ)).mpr fine
    exact (norm_le_pi_norm (a.point q a.N-y) (.inl i)).trans (near.trans b)
  · intro x y _ vy arc _
    rw [hs] at arc
    refine ⟨vy,fun k hk near => ?_⟩
    rw [pow_zero]
    exact g.advance arc ((guard (pos hk)).trans
      (by linarith [g.radius.1,g.big])) near

end Plan
end ThreeBody.EndpointSquare
