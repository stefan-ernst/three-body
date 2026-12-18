module

public import ThreeBody.ReturnRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-98. Keep a fixed sliding radius, paying only for the transverse
displacement. No lower bound on how often the mesh visits a patch. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRows
open PredictionTarget Metric Set

variable {s m : ℕ} {f : Box s m → Box s m} {R l p A : ℝ} {x : Box s m}

structure Fits (R l p : ℝ) (x : Box s m) : Prop where
  top : ‖x‖ ≤ R/2 + p
  middle : ‖x.2‖ ≤ l*p
  last : ‖x.2.2‖ ≤ l^3/2

theorem Fits.small (hx : Fits R l p x) (hp : p ≤ l) (room : l ≤ R/2) : ‖x‖ ≤ R := by
  linarith [hx.top]

theorem Rows.advance (r : Rows f R) (hl : 0 < l) (small : l ≤ 1) (room : l ≤ R/2)
    (cost : R⁻¹ + 2*R⁻¹^2 ≤ A) (hp : p ≤ l) (hx : Fits R l p x) :
    Fits R l (p+A*l^2) (f x) := by
  have hr := r.pos
  have ha := (norm_fst_le x).trans (hx.small hp room)
  have hy : ‖x.2‖ ≤ l^2 :=
    hx.middle.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left hp hl.le)
  let z := slide s m x.1
  let D := fderiv ℂ f z
  let w : Box s m := (0,x.2)
  let e := f x - f z - D w
  have sub : closedBall z R ⊆ closedBall 0 (2*R) :=
    closedBall_subset_closedBall' (by simp [z,two_mul,ha])
  have lin (v : Box s m) : ‖D v‖ ≤ R⁻¹ * ‖v‖ := by
    have bd := Chart.derivative_bound zero_le_one hr 1 (by simp : (1:ℕ)*R ≤ R)
      (r.hol.mono sub) (fun y h => r.cap _ (sub h))
    rw [norm_iteratedFDeriv_one,pow_one,one_mul] at bd
    exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_right bd (norm_nonneg _))
  have low : l^2 ≤ l := pow_le_of_le_one hl.le small (by decide)
  have tail : ‖e‖ ≤ 2*R⁻¹^2*l^4 := by
    have est := quadratic_tail hr zero_le_one (r.hol.mono sub) (fun y h => r.cap _ (sub h))
      (v := w) (div_pos (sq_pos_of_pos hl) hr) ((div_le_iff₀ hr).mpr (by linarith))
      (by simpa [w,div_mul_cancel₀ _ hr.ne'] using hy)
    have eq : z+w = x := by change (x.1,(0:Row m × Row 3)) + (0,x.2) = x; simp
    rw [eq,div_eq_mul_inv] at est
    exact est.trans_eq (by ring)
  have zero : (f z).2 = 0 := (r.flat _ ha).2
  have eq : f x = f z + D w + e := by simp [e,sub_sub]
  have budget (j : ℕ) (hj : j ≤ 4) :
      R⁻¹*l^j + ‖e‖ ≤ A*l^j := by
    have rem := tail.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hl.le small hj) (by positivity))
    linarith [mul_le_mul_of_nonneg_right cost (pow_nonneg hl.le j)]
  have frozen := r.frozen x (hx.small hp room)
  have pa : 0 ≤ A := le_trans (by positivity) cost
  refine ⟨?_,?_,by rw [frozen]; exact hx.last⟩
  · have dw : ‖D w‖ ≤ R⁻¹*l^2 :=
      (lin w).trans (mul_le_mul_of_nonneg_left (by simpa [w] using hy) (by positivity))
    rw [eq]
    apply (norm_add_le _ _).trans
    have start : ‖f z‖ ≤ R/2+p := (r.flat _ ha).1.trans ((norm_fst_le _).trans hx.top)
    linarith [norm_add_le (f z) (D w),budget 2 (by decide)]
  · rw [Prod.norm_def]
    apply max_le
    · let v : Box s m := (0,0,x.2.2)
      let b : Box s m := (0,x.2.1,0)
      have split : D w = D b + D v := by rw [← map_add]; simp [w,b,v]
      have mid : ‖(D b).2.1‖ ≤ l*p :=
        (r.middle _ ha _).trans ((norm_fst_le _).trans hx.middle)
      have off : ‖D v‖ ≤ R⁻¹*l^3 :=
        (lin v).trans (mul_le_mul_of_nonneg_left
          (by simp [v]; linarith [hx.last,norm_nonneg x.2.2]) (by positivity))
      rw [eq,split]
      simp only [Prod.snd_add,Prod.fst_add,zero,zero_add]
      apply (norm_add_le _ _).trans
      linarith [norm_add_le (D b).2.1 (D v).2.1,norm_fst_le (D v).2,norm_snd_le (D v),
        norm_fst_le e.2,norm_snd_le e,budget 3 (by decide)]
    · rw [frozen]
      exact ((norm_snd_le _).trans hx.middle).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hl.le)

theorem control {u : ℕ → Box s m} {F : ℕ → Box s m → Box s m} {i : ℕ}
    (steps : ∀ j, u (j+1) = F j (u j)) (rows : ∀ j, Rows (F j) R)
    (hl : 0 < l) (small : l ≤ 1) (room : l ≤ R/2) (cost : R⁻¹ + 2*R⁻¹^2 ≤ A)
    (time : i*(A*l^2) ≤ l/2) (init : Fits R l (l/2) (u 0)) : ‖u i‖ ≤ R := by
  have hr := (rows 0).pos
  have ha : 0 ≤ A := le_trans (by positivity) cost
  have cap (j : ℕ) (hj : j ≤ i) : l/2+j*(A*l^2) ≤ l :=
    by linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity : 0 ≤ A*l^2)]
  have all (j : ℕ) (hj : j ≤ i) : Fits R l (l/2+j*(A*l^2)) (u j) := by
    induction j with
    | zero => simpa using init
    | succ j ih =>
      rw [steps,Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact (rows j).advance hl small room cost (cap j (by omega)) (ih (by omega))
  exact (all i le_rfl).small (cap _ le_rfl) room

end ThreeBody.ReturnRows
