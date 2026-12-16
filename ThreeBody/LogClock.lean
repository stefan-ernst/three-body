module

public import ThreeBody.EscapeNewton
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The bounded polynomial IVP for the unit-mass escape. This supplies
the hypotheses for the published complexity estimate; it is not a
formalization of the external Turing-machine theorem. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape.LogClock

abbrev Phase := Fin 7 → ℝ

def field (p : Phase) : Phase :=
  let x := p 0
  let y := p 1
  let u := p 2
  let v := p 3
  let z := p 4
  let a := p 5
  let b := p 6
  ![u-x, v-y, -z*(a^2/4+x*b^3), -3*z*y*b^3, -z, -a^2*(u-x),
    -b^3*(x*(u-x)+y*(v-y))]

def start : Phase := ![1,1,3,7,1,1,(Real.sqrt 2)⁻¹]
def time (s : ℝ) := Real.exp s - 1
def state (f : Flight 1) (s : ℝ) : Phase :=
  let t := time s
  let x := f.x t / Real.exp s
  let y := f.y t / Real.exp s
  ![x, y, f.u t, f.v t, (Real.exp s)⁻¹, x⁻¹, (leg x y)⁻¹]

variable (f : Flight 1) {s t : ℝ}

theorem initial : state f 0 = start := by
  norm_num [state, start, time, f.x0, f.y0, f.u0, f.v0, leg]

private theorem future (hs : 0 ≤ s) : 0 ≤ time s :=
  sub_nonneg.mpr (Real.one_le_exp_iff.mpr hs)

theorem box (hs : 0 ≤ s) (i : Fin 7) : state f s i ∈ Set.Icc (0 : ℝ) 7 := by
  have ht := future hs
  have ep := Real.exp_pos s
  have h (t : ℝ) (ht : 0 ≤ t) := force_bounds one_pos (by positivity : 0 < 1+t)
    (f.xb t ht).1 (by linarith [f.yb t ht] : 1+t ≤ f.y t)
  have uv (t : ℝ) (ht : 0 ≤ t) : 1 ≤ f.u t ∧ f.u t ≤ 3 := by
    have hi := compare f.du (fun s _ => hasDerivAt_const s 3) f.u0.le (fun r hr =>
      (h r hr).1.2.trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))) ht
    exact ⟨f.ub t ht, hi⟩
  have vv (t : ℝ) (ht : 0 ≤ t) : 4 ≤ f.v t ∧ f.v t ≤ 7 := by
    have hv := velocity_bounds (b := 3) (by norm_num) f.dv
      (fun r hr => by simpa using (h r hr).2) ht
    rw [f.v0] at hv
    exact ⟨by linarith, hv.2⟩
  have hy := compare f.dy (fun r _ => line_deriv 1 7 r) (by simp [f.y0])
    (fun r hr => (vv r hr).2) ht
  have hx := f.xb _ ht
  have lo := f.yb _ ht
  have e : Real.exp s = 1 + time s := by unfold time; ring
  have X : 1 ≤ f.x (time s) / Real.exp s := (le_div_iff₀ ep).mpr (by linarith)
  have Y : 1 ≤ f.y (time s) / Real.exp s := (le_div_iff₀ ep).mpr (by linarith)
  have L : 1 ≤ leg (f.x (time s) / Real.exp s) (f.y (time s) / Real.exp s) :=
    X.trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))
  have inv {a : ℝ} (ha : 1 ≤ a) : 0 ≤ a⁻¹ ∧ a⁻¹ ≤ 7 :=
    ⟨inv_nonneg.mpr (by linarith), (inv_le_one_of_one_le₀ ha).trans (by norm_num)⟩
  fin_cases i <;> simp only [state, Set.mem_Icc, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one]
  · exact ⟨zero_le_one.trans X, (div_le_iff₀ ep).mpr (by linarith)⟩
  · exact ⟨zero_le_one.trans Y, (div_le_iff₀ ep).mpr (by linarith)⟩
  · exact ⟨zero_le_one.trans (uv _ ht).1, (uv _ ht).2.trans (by norm_num)⟩
  · exact ⟨(by norm_num : (0 : ℝ) ≤ 4).trans (vv _ ht).1, (vv _ ht).2⟩
  · exact inv (Real.one_le_exp_iff.mpr hs)
  · exact inv X
  · exact inv L

theorem equation (hs : 0 ≤ s) (i : Fin 7) :
    HasDerivAt (fun r => state f r i) (field (state f s) i) s := by
  have ht := future hs
  have ep := Real.exp_pos s
  have dt : HasDerivAt time (Real.exp s) s := (Real.hasDerivAt_exp s).sub_const 1
  let x (r : ℝ) := f.x (time r) / Real.exp r
  let y (r : ℝ) := f.y (time r) / Real.exp r
  have scale {a : ℝ → ℝ} {v : ℝ} (da : HasDerivAt a v (time s)) :
      HasDerivAt (fun r => a (time r) / Real.exp r) (v - a (time s) / Real.exp s) s := by
    apply ((da.comp s dt).fun_div (Real.hasDerivAt_exp s) ep.ne').congr_deriv
    simp only [Function.comp_apply]
    field_simp
  have dx : HasDerivAt x (f.u (time s) - x s) s := scale (f.dx _ ht)
  have dy : HasDerivAt y (f.v (time s) - y s) s := scale (f.dy _ ht)
  have px := f.x_pos ht
  have pl : 0 < leg (f.x (time s)) (f.y (time s)) := by unfold leg; positivity
  have xl : 0 < x s := div_pos px ep
  have ll : 0 < leg (x s) (y s) := by unfold leg; positivity
  have ls : leg (x s) (y s) = leg (f.x (time s)) (f.y (time s)) / Real.exp s := by
    unfold leg x y
    rw [div_pow, div_pow, ← add_div, Real.sqrt_div (by positivity), Real.sqrt_sq ep.le]
  fin_cases i
  · exact dx
  · exact dy
  · apply ((f.du _ ht).comp s dt).congr_deriv
    change _ = -(Real.exp s)⁻¹ * ((x s)⁻¹^2/4 + x s*((leg (x s) (y s))⁻¹)^3)
    rw [ls]
    unfold fx x
    field_simp
    ring
  · apply ((f.dv _ ht).comp s dt).congr_deriv
    change _ = -3*(Real.exp s)⁻¹*y s*((leg (x s) (y s))⁻¹)^3
    rw [ls]
    unfold fy y
    field_simp
  · apply ((Real.hasDerivAt_exp s).fun_inv ep.ne').congr_deriv
    change _ = -(Real.exp s)⁻¹
    field_simp
  · apply (dx.fun_inv xl.ne').congr_deriv
    change _ = -(x s)⁻¹^2*(f.u (time s)-x s)
    field_simp
  · have dl := ((dx.fun_pow 2).fun_add (dy.fun_pow 2)).sqrt (by positivity)
    apply (dl.fun_inv ll.ne').congr_deriv
    change _ = -((leg (x s) (y s))⁻¹)^3 *
      (x s*(f.u (time s)-x s)+y s*(f.v (time s)-y s))
    unfold leg at ll ⊢
    push_cast
    field_simp

theorem readout (ht : 0 ≤ t) :
    f.base t = 2*(1+t)*state f (Real.log (1+t)) 0 := by
  change f.base t = 2*(1+t)*(f.x (time (Real.log (1+t))) / Real.exp (Real.log (1+t)))
  rw [f.base_eq ht, time, Real.exp_log (by positivity), add_sub_cancel_left]
  field_simp

theorem readout_error (ht : 0 ≤ t) {a ε : ℝ}
    (ha : |a - state f (Real.log (1+t)) 0| ≤ ε) :
    |2*(1+t)*a - f.base t| ≤ 2*(1+t)*ε := by
  rw [readout f ht, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2*(1+t))]
  exact mul_le_mul_of_nonneg_left ha (by positivity)

end ThreeBody.Escape.LogClock
