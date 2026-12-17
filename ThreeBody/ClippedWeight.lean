module
public import ThreeBody.FlybyPrediction
public import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A polynomial inverse cube defined even when a trial edge vanishes.
Only the true orbit must stay above the clipping radius. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Clip
open Finset Polynomial
open scoped unitInterval

def cap (H x : ℝ) := max (1/H) x
def kernel (H x : ℝ) := 1 / cap H x ^ 3

variable {H B x y : ℝ}

private theorem cap_pos (h : 0 < H) (x : ℝ) : 0 < cap H x :=
  (one_div_pos.mpr h).trans_le (le_max_left _ _)

theorem cap_diff (H x y : ℝ) : |cap H x-cap H y| ≤ |x-y| := by
  have := abs_le.mp (le_refl |x-y|)
  unfold cap
  rw [abs_le]
  constructor <;> rw [max_def,max_def] <;> split_ifs <;> linarith

theorem kernel_bound (h : 0 < H) (x : ℝ) : |kernel H x| ≤ H^3 := by
  have p := cap_pos h x
  rw [kernel,abs_of_pos (by positivity),div_le_iff₀ (by positivity),← mul_pow]
  exact one_le_pow₀ (by rw [mul_comm]; exact (div_le_iff₀ h).mp (le_max_left _ _))

theorem kernel_lip (h : 0 < H) (x y : ℝ) :
    |kernel H x-kernel H y| ≤ 3*H^4*|cap H x-cap H y| := by
  let u := 1/cap H x
  let v := 1/cap H y
  have px := cap_pos h x
  have py := cap_pos h y
  have a : 0 ≤ u := by unfold u; positivity
  have b : 0 ≤ v := by unfold v; positivity
  have c : u ≤ H := by
    rw [show u = 1/cap H x from rfl,div_le_iff₀ px,mul_comm]
    exact (div_le_iff₀ h).mp (le_max_left _ _)
  have d : v ≤ H := by
    rw [show v = 1/cap H y from rfl,div_le_iff₀ py,mul_comm]
    exact (div_le_iff₀ h).mp (le_max_left _ _)
  have eq : kernel H x-kernel H y =
      (cap H y-cap H x)*(u*v)*(u^2+u*v+v^2) := by
    rw [show (cap H y-cap H x)*(u*v) = u-v by unfold u v; field_simp]
    simp only [kernel,u,v]; ring
  have uv := mul_le_mul c d b h.le
  rw [eq,abs_mul,abs_mul,abs_of_nonneg (mul_nonneg a b),
    abs_of_nonneg (by positivity : 0 ≤ u^2+u*v+v^2),abs_sub_comm]
  have s : u^2+u*v+v^2 ≤ 3*H^2 := by
    nlinarith [pow_le_pow_left₀ a c 2,pow_le_pow_left₀ b d 2]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left uv (abs_nonneg _)) s
    (by positivity) (by positivity)).trans_eq (by ring)

private theorem capped_root (h : 0 < H) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |cap H x-cap H y| ≤ H*|x^2-y^2| := by
  by_cases e : x+y < 1/H
  · simp only [cap,max_eq_left (by linarith : x ≤ 1/H),max_eq_left (by linarith : y ≤ 1/H),
      sub_self,abs_zero]
    positivity
  apply (cap_diff _ _ _).trans
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hx hy),← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _) (by
    rw [mul_comm]; exact (div_le_iff₀ h).mp (le_of_not_gt e))

def weights (H B : ℝ) (d : ℕ) : Polynomial ℝ :=
  ∑ k : Fin (d+1), C (kernel H (Real.sqrt (B^2*(bernstein.z k:ℝ)))) *
    (bernsteinPolynomial ℝ d k).comp (X * C (B^2)⁻¹)

private theorem average {d : ℕ} (hd : d ≠ 0) (s : I) :
    (∑ k : Fin (d+1), |(s:ℝ)-(bernstein.z k:ℝ)| * bernstein d k s)^2 ≤ 1/(d:ℝ) := by
  have e := sum_mul_sq_le_sq_mul_sq univ
    (fun k : Fin (d+1) => |(s:ℝ)-(bernstein.z k:ℝ)| * Real.sqrt (bernstein d k s))
    (fun k => Real.sqrt (bernstein d k s))
  simp only [mul_assoc,← sq,mul_pow,sq_abs,Real.sq_sqrt bernstein_nonneg,
    bernstein.probability,mul_one,bernstein.variance hd s] at e
  apply e.trans
  exact div_le_div_of_nonneg_right (by nlinarith [s.2.1,s.2.2]) (by positivity)

def Fine (H B : ℝ) (d n : ℕ) :=
  d ≠ 0 ∧ (3*H^5*B^2*2^n)^2 ≤ (d:ℝ)

theorem approx {d n : ℕ} (h : 0 < H) (b : 0 < B) (fine : Fine H B d n)
    (hx : 0 ≤ x) (xb : x ≤ B) :
    |(weights H B d).eval (x^2)-kernel H x| ≤ 1/2^n := by
  let s : I := ⟨x^2/B^2,div_nonneg (sq_nonneg _) (sq_nonneg _),
    (div_le_one (by positivity)).mpr (pow_le_pow_left₀ hx xb _)⟩
  let f := fun k : Fin (d+1) => Real.sqrt (B^2*(bernstein.z k:ℝ))
  have e : (weights H B d).eval (x^2)-kernel H x =
      ∑ k : Fin (d+1), (kernel H (f k)-kernel H x)*bernstein d k s := by
    simp only [weights,eval_finsetSum,eval_mul,eval_C,eval_comp,eval_X,sub_mul,sum_sub_distrib,
      ← mul_sum,bernstein.probability,mul_one]
    simp [f,s,bernstein,div_eq_mul_inv]
  rw [e]
  apply (abs_sum_le_sum_abs _ _).trans
  let D := 3*H^5*B^2
  apply le_trans (b:=D*∑ k : Fin (d+1), |(s:ℝ)-(bernstein.z k:ℝ)| * bernstein d k s)
  · rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [abs_mul,abs_of_nonneg bernstein_nonneg,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ bernstein_nonneg
    have z := (bernstein.z k).2.1
    have eq : f k^2-x^2 = B^2*((bernstein.z k:ℝ)-(s:ℝ)) := by
      unfold f
      rw [Real.sq_sqrt (by positivity)]
      change _ = B^2*(_-x^2/B^2)
      field_simp
    apply (kernel_lip h _ _).trans
    apply (mul_le_mul_of_nonneg_left (capped_root h (Real.sqrt_nonneg _) hx) (by positivity)).trans_eq
    rw [eq,abs_mul,abs_of_nonneg (sq_nonneg _),abs_sub_comm]
    unfold D; ring
  · have hd : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero fine.1
    rw [le_div_iff₀ (by positivity),mul_right_comm]
    apply (sq_le_sq₀ (by unfold D; positivity) (by norm_num)).mp
    rw [mul_pow,one_pow]
    apply (mul_le_mul_of_nonneg_left (average fine.1 s) (sq_nonneg _)).trans
    rw [mul_one_div,div_le_one hd]
    exact fine.2

end ThreeBody.Spatial.Clip
