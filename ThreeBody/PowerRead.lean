module

public import ThreeBody.PowerTable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact rational readout, including the error from a range-reduced
logarithm and two roundings onto the certificate lattice. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape.Power
open Cells

private theorem sum_cast (x : ℚ) (n : ℕ) :
    (series x n:ℝ) = ∑ i ∈ Finset.range n, (x:ℝ)^(i+1)/(i+1:ℝ) := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [series,Finset.sum_range_succ,Rat.cast_add,ih]
    push_cast
    rfl

private theorem approx (x : ℚ) (hx : 0 ≤ (x:ℝ)) (hy : (x:ℝ) ≤ 1/2) (n : ℕ) :
    |(series x n:ℝ)+Real.log (1-x)| ≤ 1/2^n := by
  rw [sum_cast]
  have h : |(x:ℝ)| ≤ 1/2 := by rwa [abs_of_nonneg hx]
  apply (Real.abs_log_sub_add_sum_range_le (by linarith : |(x:ℝ)| < 1) n).trans
  apply le_trans (b:=(1/2:ℝ)^(n+1)/(1-1/2))
  · gcongr
  · rw [div_pow,one_pow,pow_succ]
    field_simp
    linarith

theorem arg (t : ℕ) : (argument t:ℝ) = U t := by simp [argument,U]

theorem log_bound (t n : ℕ) :
    |L t - (logPoint t n:ℝ)| ≤ 2/U t*((shift t+1:ℝ)/2^n) := by
  let m := shift t
  let x : ℚ := 1-(argument t:ℚ)/2^m
  have e : (x:ℝ) = 1-U t/2^m := by simp [x,arg]
  have h : U t ≤ 2^m := by
    rw [← arg]
    exact_mod_cast (Nat.lt_log2_self (n:=argument t)).le
  have j : 2^m ≤ 2*U t := by
    rw [← arg]
    have r := Nat.log2_self_le (n:=argument t) (by unfold argument; omega)
    unfold m shift
    rw [pow_succ,mul_comm]
    gcongr
    exact_mod_cast r
  have u := up (t:=(t:ℝ)) (by positivity)
  have a := approx x (by rw [e,sub_nonneg,div_le_one (by positivity)]; exact h)
    (by rw [e]; have : (1:ℝ)/2 ≤ U t/2^m :=
          (le_div_iff₀ (by positivity)).mpr (by linarith)
        linarith) n
  rw [e,sub_sub_cancel,Real.log_div u.ne' (by positivity),Real.log_pow] at a
  have b := approx (1/2) (by norm_num) (by norm_num) n
  norm_num at b
  have l : Real.log (1/2) = -Real.log 2 := by rw [one_div,Real.log_inv]
  rw [l] at b
  unfold logPoint L
  push_cast
  rw [arg,show 2*Real.log (U t)/U t = 2/U t * Real.log (U t) by ring,← mul_sub,
    abs_mul,abs_of_pos (by positivity : 0 < 2/U t)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change |Real.log (U t) - ((m:ℝ)*series (1/2) n - series x n)| ≤ (m+1:ℝ)/2^n
  have d := abs_le.mp a
  have f := abs_le.mp b
  rw [add_div,div_eq_mul_inv (m:ℝ) (2^n),one_div (2^n:ℝ)]
  rw [one_div] at d
  exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_left f.2 (Nat.cast_nonneg (α:=ℝ) m)],
    by linarith [mul_le_mul_of_nonneg_left f.1 (Nat.cast_nonneg (α:=ℝ) m)]⟩

theorem rounded {Q : ℤ} (hq : 0 < Q) (x : ℚ) :
    |(x:ℝ)-(roundDown Q x:ℝ)| ≤ 1/Q := by
  have p : (0:ℝ) < Q := by exact_mod_cast hq
  have a := Rat.cast_le (K:=ℝ) |>.mpr (Rat.floor_le (x*Q))
  have b := Rat.cast_le (K:=ℝ) |>.mpr (Rat.lt_floor_add_one (x*Q)).le
  unfold roundDown
  push_cast at a b ⊢
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem eval_cast (p : Table) (h l : ℚ) : (value h l p : ℝ) = eval p h l := by
  have r (v : Poly) : (horner l v:ℝ) = val v l := by
    induction v <;> simp_all [horner,val]
  induction p <;> simp_all [value,eval]

theorem vary (p : Table) {h a b : ℝ} (hh : |h| ≤ 1) (ha : a ∈ I) (hb : b ∈ I) :
    |eval p h a-eval p h b| ≤ (mass (p.map diff):ℝ)*|a-b| := by
  have deriv (s : ℝ) : HasDerivAt (eval p h) (eval (p.map diff) h s) s := by
    simpa using chain p (hasDerivAt_const s h) (hasDerivAt_id' s)
  simpa using (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (deriv s).hasDerivWithinAt)
    (fun s hs => by rw [Real.norm_eq_abs]; exact bound _ _ _ hh hs) hb ha

end ThreeBody.Escape.Power
