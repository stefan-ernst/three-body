module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-56. Contracting before expansion and testing a cluster without
resolving its frequencies. The interpolation polynomial is a proof
witness only. The algorithm uses two bounded lists fitting the moments. -/
@[expose] public section
noncomputable section
namespace ThreeBody.ClusterWindow
open Finset

/-- For the Hamiltonian derivation, the hypothesis is Jacobi.
This moves a bracket inside the Lie series at every order. -/
theorem contract {A : Type*} [AddCommGroup A] (D : A →+ A) (B : A → A → A)
    (rule : ∀ x y, D (B x y) = B (D x) y + B x (D y)) (x y : A) (n : ℕ) :
    D^[n] (B x y) =
      ∑ k ∈ range (n+1), n.choose k • B (D^[k] x) (D^[n-k] y) := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, rule, iterate_map_add, ih, ih]
    let f := fun k => B (D^[k] x) (D^[n+1-k] y)
    have h (k : ℕ) (hk : k ∈ range (n+1)) :
        B (D^[k] x) (D^[n-k] (D y)) = f k := by
      have : n+1-k = n-k+1 := by simp at hk; omega
      simp [f, this, Function.iterate_succ_apply]
    have u (k : ℕ) : B (D^[k] (D x)) (D^[n-k] y) = f (k+1) := by
      simp [f, Function.iterate_succ_apply]
    simp_rw [u]
    rw [sum_congr (s₁ := range (n+1)) (s₂ := range (n+1)) (f := fun k =>
      n.choose k • B (D^[k] x) (D^[n-k] (D y))) rfl
      (fun k hk => congrArg (fun a => n.choose k • a) (h k hk))]
    change _ = ∑ k ∈ range (n+2), (n+1).choose k • f k
    rw [sum_range_succ, sum_range_succ' (f := fun k => n.choose k • f k),
      sum_range_succ (n := n+1), sum_range_succ' (f := fun k => (n+1).choose k • f k)]
    simp only [Nat.choose_succ_succ, add_smul, sum_add_distrib, Nat.choose_zero_right,
      Nat.choose_self, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), add_zero]
    abel

def node (x : ℝ) : ℂ := (1 - Complex.I * x)⁻¹

theorem node_eq (x : ℝ) : (1 - Complex.I * x) * node x = 1 := by
  apply mul_inv_cancel₀
  intro h
  have := congrArg Complex.re h
  simp at this

/-- Off-window frequencies have exponentially small response. -/
theorem outside {x : ℝ} (hx : 4 ≤ |x|) (q : ℕ) : ‖node x ^ q‖ ≤ (1/4 : ℝ)^q := by
  have h := Complex.abs_im_le_norm (1 - Complex.I * x)
  simp at h
  rw [norm_pow, node, norm_inv]
  apply pow_le_pow_left₀ (by positivity)
  rw [one_div]
  exact inv_anti₀ (by norm_num) (hx.trans h)

/-- One Newton factor reduces to two consecutive moments. -/
theorem shift (x y : ℝ) : (x-y : ℂ) * node x =
    (-Complex.I - y) * node x + Complex.I := by
  linear_combination Complex.I * (node_eq x) + (x * node x) * Complex.I_sq

variable {ι : Type*} (s : Finset ι) (x : ι → ℝ)

def moment (w : ι → ℂ) (k : ℕ) := ∑ i ∈ s, w i * node (x i)^k

def step (w : ι → ℂ) (y : ℝ) (i : ι) := w i * (x i-y : ℂ) * node (x i)

theorem step_moment (w : ι → ℂ) (y : ℝ) (k : ℕ) :
    moment s x (step x w y) k =
      (-Complex.I - y) * moment s x w (k+1) + Complex.I * moment s x w k := by
  unfold moment step
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc (w i), shift, pow_succ]
  ring

/-- Newton form on the support. Coefficients can be bounded by smooth
divided differences, independently of distances between nodes. -/
inductive Fit (C : ℝ) : ℕ → (ι → ℂ) → Prop where
  | const (c : ℂ) (hc : ‖c‖ ≤ C) (f : ι → ℂ) (h : ∀ i ∈ s, f i = c) :
      Fit C 0 f
  | next {d : ℕ} {g : ι → ℂ} (hg : Fit C d g) (y : ℝ) (hy : |y| ≤ 4)
      (c : ℂ) (hc : ‖c‖ ≤ C) (f : ι → ℂ)
      (h : ∀ i ∈ s, f i = c + (x i-y : ℂ) * g i) : Fit C (d+1) f

/-- A smooth test on two local lists is stable even at coincident
nodes. The weights here already absorb the common window power. -/
theorem test {w : ι → ℂ} {C ε : ℝ} {d : ℕ} {f : ι → ℂ}
    (fit : Fit s x C d f) (hc : 0 ≤ C) (he : 0 ≤ ε)
    (small : ∀ j ≤ d, ‖moment s x w j‖ ≤ ε) :
    ‖∑ i ∈ s, w i * node (x i)^d * f i‖ ≤ 7^d * C * ε := by
  induction fit generalizing w ε with
  | const c h f eq =>
    rw [sum_congr rfl (fun i hi => congrArg (fun a => w i * node (x i)^0 * a) (eq i hi)),
      ← sum_mul, norm_mul, pow_zero, one_mul, mul_comm C]
    exact mul_le_mul (small 0 le_rfl) h (norm_nonneg _) he
  | @next d g _ y hy c h f eq ih =>
    have small' (j : ℕ) (hj : j ≤ d) : ‖moment s x (step x w y) j‖ ≤ 6*ε := by
      rw [step_moment]
      have hy' : ‖-Complex.I - y‖ ≤ 5 := by
        apply (norm_sub_le _ _).trans
        simp only [norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
        linarith
      apply (norm_add_le _ _).trans
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
      linarith [mul_le_mul hy' (small (j+1) (by omega)) (norm_nonneg _) (by norm_num),
        small j (by omega)]
    have split : (∑ i ∈ s, w i * node (x i)^(d+1) * f i) =
        moment s x w (d+1)*c + ∑ i ∈ s, step x w y i * node (x i)^d * g i := by
      unfold moment step
      rw [sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [eq i hi, pow_succ]
      ring
    rw [split]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    refine (add_le_add (mul_le_mul (small _ le_rfl) h (norm_nonneg _) he)
      (ih (by positivity) small')).trans ?_
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right
      (one_le_pow₀ (show (1:ℝ) ≤ 7 by norm_num) (n := d)) (show 0 ≤ C*ε by positivity)]

end ThreeBody.ClusterWindow
