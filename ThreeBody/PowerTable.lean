module

public import ThreeBody.PowerCheck
public import ThreeBody.CellCheck
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace ThreeBody.Escape.Power
open Cells

def eval : Table → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | p::ps, h, l => val p l + h*eval ps h l

variable (p q : Table) (h l : ℝ)

@[simp] theorem ev_add : eval (add p q) h l = eval p h l + eval q h l := by
  induction p generalizing q with
  | nil => simp [add,eval]
  | cons a p ih => cases q <;> simp [add,eval,ih]; ring

@[simp] theorem ev_scale (n : ℤ) : eval (scale n p) h l = n*eval p h l := by
  induction p <;> simp_all [scale,eval]; ring

@[simp] theorem ev_row (a : Poly) : eval (rowMul a p) h l = val a l * eval p h l := by
  induction p <;> simp_all [rowMul,eval]; ring

@[simp] theorem ev_mul : eval (mul p q) h l = eval p h l * eval q h l := by
  induction p with
  | nil => simp [mul,eval]
  | cons a p ih => rw [mul,ev_add,ev_row,eval,ih,eval,val]; ring

@[simp] theorem ev_C (n : ℤ) : eval (C n) h l = n := by simp [C,eval]
@[simp] theorem ev_lift : eval (liftH p) h l = (1+h)*eval p h l := by
  rw [liftH,ev_add,eval,val]; ring

theorem ev_init : eval p 1 0 = init p := by
  induction p <;> simp_all [eval,init,val_zero]

theorem bound (hh : |h| ≤ 1) (hl : l ∈ I) : |eval p h l| ≤ (mass p : ℝ) := by
  induction p with
  | nil => simp [eval,mass]
  | cons a p ih =>
    rw [eval,mass,Int.cast_add]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (val_bound _ _ hl) ((mul_le_of_le_one_left (abs_nonneg _) hh).trans ih)

theorem floor (hh : |h| ≤ 1) (hl : l ∈ I) : (low p : ℝ) ≤ eval p h l := by
  cases p with
  | nil => simp [low,eval,first,size,mass]
  | cons a p =>
    have split : val a l = first a+l*val a.tail l := by cases a <;> simp [val,first]
    have A := (mul_le_of_le_one_left (abs_nonneg (eval p h l)) hh).trans (bound p h l hh hl)
    have B := (mul_le_of_le_one_left (abs_nonneg (val a.tail l)) hl.2).trans (val_bound _ _ hl)
    rw [← abs_of_nonneg hl.1,← abs_mul,abs_of_nonneg hl.1] at B
    rw [← abs_mul] at A
    simp only [low,List.headD_cons,List.tail_cons,Int.cast_sub,eval,split]
    linarith [abs_le.mp A,abs_le.mp B]

def U (t : ℝ) := 1+5*t
def H (t : ℝ) := 2/U t-1
def L (t : ℝ) := 2*Real.log (U t)/U t
def run (p : Table) (t : ℝ) := eval p (H t) (L t)

variable {t : ℝ}
theorem up (ht : 0 ≤ t) : 0 < U t := by unfold U; positivity
theorem box (ht : 0 ≤ t) : |H t| ≤ 1 ∧ L t ∈ I := by
  have hu := up ht
  have u : 1 ≤ U t := by unfold U; linarith
  have b := Real.log_le_sub_one_of_pos (show 0 < U t/2 by positivity)
  rw [Real.log_div hu.ne' (by norm_num)] at b
  exact ⟨abs_le.mpr ⟨by unfold H; linarith [show 0 < 2/U t by positivity],
    by unfold H; rw [sub_le_iff_le_add,div_le_iff₀ hu]; linarith⟩,
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg u)) hu.le,
    (div_le_iff₀ hu).mpr (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])⟩

theorem du : HasDerivAt U 5 t := line_deriv _ _ _
theorem dH (ht : 0 ≤ t) : HasDerivAt H (-(1+H t)*(5/U t)) t := by
  apply (((hasDerivAt_const t (2:ℝ)).fun_div du (up ht).ne').sub_const 1).congr_deriv
  unfold H
  ring
theorem dL (ht : 0 ≤ t) : HasDerivAt L ((1+H t-L t)*(5/U t)) t := by
  have u := up ht
  apply ((((du.log u.ne').const_mul 2).fun_div du u.ne')).congr_deriv
  unfold L H
  field_simp
  ring

private theorem dh_shift (n : ℤ) :
    eval (dhFrom (n+1) p) h l = eval (dhFrom n p) h l + eval p h l := by
  induction p generalizing n with
  | nil => simp [dhFrom,eval]
  | cons a p ih =>
    rw [dhFrom,dhFrom,eval,eval,eval,ih (n+1),val_mulC,val_mulC,Int.cast_add,Int.cast_one]
    ring

theorem chain {f g : ℝ → ℝ} {a b : ℝ} (df : HasDerivAt f a t) (dg : HasDerivAt g b t) :
    HasDerivAt (fun s => eval p (f s) (g s))
      (eval (dhFrom 1 p.tail) (f t) (g t)*a + eval (p.map diff) (f t) (g t)*b) t := by
  have sh (r : Table) : eval (dhFrom 0 r) (f t) (g t) =
      f t*eval (dhFrom 1 r.tail) (f t) (g t) := by
    cases r <;> simp [dhFrom,eval]
  induction p with
  | nil => simpa [eval,dhFrom] using hasDerivAt_const t (0:ℝ)
  | cons c p ih =>
    apply (((val_deriv c _).comp t dg).add (df.fun_mul ih)).congr_deriv
    simp only [List.tail_cons,List.map_cons,eval]
    rw [show (1:ℤ) = 0+1 by decide,dh_shift p,sh,zero_add]
    ring

theorem drun (ht : 0 ≤ t) : HasDerivAt (run p) (run (D p) t*(5/U t)) t := by
  apply (chain p (dH ht) (dL ht)).congr_deriv
  simp only [run,D,ev_add,ev_lift,ev_scale,ev_row,Int.cast_neg,Int.cast_one]
  simp [val]
  ring

end ThreeBody.Escape.Power
