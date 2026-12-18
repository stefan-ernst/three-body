module
public import ThreeBody.ReturnArc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! TB-58. The single-matrix replacement cannot be justified by
vanishing total phase drift and real polynomial growth alone. This
example is an abstract analytic cocycle, not a Newtonian orbit. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnShear
open BlockArc ReturnTower List Real

def e (i : Body) : Z := Pi.single (.inr i) 1
def N : Op := (ContinuousLinearMap.proj (.inr 1 : Coord) : Z →L[ℝ] ℝ).smulRight (e 0)
def shear (t : ℝ) : Op := 1 + t • N
def A (x : ℝ) : Op := shear (sin (2*π*x))

theorem analytic (x : ℝ) : AnalyticAt ℝ A x := by
  have arg : AnalyticAt ℝ (fun y : ℝ => 2*π*y) x := analyticAt_const.mul analyticAt_id
  have f : AnalyticAt ℝ (fun y : ℝ => sin (2*π*y)) x := analyticAt_sin.comp arg
  exact analyticAt_const.add (f.smul analyticAt_const)

theorem periodic : Function.Periodic A 1 := by
  intro x
  simp [A,mul_add,sin_add_two_pi]

theorem norm_N : ‖N‖ = 1 := by
  have unit (i) : ‖e i‖ = 1 := by simp [e,Pi.norm_single]
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖x (.inr 1) • e 0‖ ≤ _
    rw [norm_smul,unit,mul_one,one_mul]
    exact norm_le_pi_norm _ _
  · have eq : N (e 1) = e 0 := by simp [N,e]
    simpa [eq,unit] using N.le_opNorm (e 1)

theorem shear_mul (x y : ℝ) : shear x * shear y = shear (x+y) := by
  have nil : N*N = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    rw [mul_apply_eq_comp]
    simp [N,e]
  rw [shear,shear,shear,add_mul,one_mul,mul_add,mul_one,smul_mul_assoc,
    mul_smul_comm,nil,smul_zero,smul_zero,add_smul]
  abel

private theorem any (l : List Op) (mem : ∀ a ∈ l, ∃ t : ℝ, |t| ≤ 1 ∧ a = shear t) :
    ∃ t : ℝ, |t| ≤ l.length ∧ l.prod = shear t := by
  induction l with
  | nil => exact ⟨0,by simp,by simp [shear]⟩
  | cons x l ih =>
    obtain ⟨u,hu,rfl⟩ := mem x (by simp)
    obtain ⟨t,ht,eq⟩ := ih (fun a ha => mem a (mem_cons_of_mem _ ha))
    refine ⟨u+t,(abs_add_le ..).trans ?_,by rw [prod_cons,eq,shear_mul]⟩
    simp only [length_cons,Nat.cast_add,Nat.cast_one]
    linarith

theorem growth (β x : ℝ) (n : ℕ) (l : List Op) (part : l <:+: word A β x n) :
    ‖l.prod‖ ≤ 1 + (l.length:ℝ) := by
  have mem (a) (ha : a ∈ l) : ∃ t : ℝ, |t| ≤ 1 ∧ a = shear t := by
    obtain ⟨k,_,rfl⟩ := mem_map.mp (part.subset ha)
    exact ⟨_,abs_sin_le_one _,rfl⟩
  obtain ⟨t,ht,eq⟩ := any l mem
  rw [eq,shear]
  exact (norm_add_le ..).trans (by simpa [norm_smul,norm_N,Real.norm_eq_abs] using ht)

theorem product (β x : ℝ) (n : ℕ) :
    (word A β x n).prod = shear (∑ j ∈ Finset.range n, sin (2*π*(x+j*β))) := by
  induction n with
  | zero => simp [word,shear]
  | succ n ih =>
    rw [word_add,prod_append,ih,Finset.sum_range_succ]
    simp [word,A,shear_mul,add_comm]

private theorem slope {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (small : u+v ≤ 1/6) :
    2*v ≤ sin (2*π*(v+u)) - sin (2*π*(0+u)) := by
  rw [sin_sub_sin,show (2*π*(v+u)-2*π*(0+u))/2 = π*v by ring,
    show (2*π*(v+u)+2*π*(0+u))/2 = π*(v+2*u) by ring]
  have hp := pi_pos
  have lo : 2*v ≤ sin (π*v) := by
    refine le_trans ?_ (mul_le_sin (by positivity) (by nlinarith))
    field_simp
    exact le_rfl
  have hi : 1/2 ≤ cos (π*(v+2*u)) := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by nlinarith)
  nlinarith [mul_le_mul lo hi (by norm_num) (by linarith)]

/-- Total drift is at most 4/d. Yet the two adjacent length-d
products differ by at least two in operator norm. -/
theorem separated (d : ℕ) (hd : 24 ≤ d) (β : ℝ)
    (lo : 1 ≤ d^2*β) (hi : d^2*β ≤ 2) :
    (2*d:ℝ)*|β| ≤ 4/d ∧
    2 ≤ ‖(word A β (d*β) d).prod - (word A β 0 d).prod‖ := by
  have hd' : (24:ℝ) ≤ d := by exact_mod_cast hd
  have dp : 0 < (d:ℝ) := by linarith
  have bp : 0 ≤ β := by
    by_contra! neg
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (d:ℝ)) neg.le]
  have le : 2*(d:ℝ)*β ≤ 1/6 := by
    apply le_of_mul_le_mul_left _ dp
    linarith
  refine ⟨?_,?_⟩
  · rw [abs_of_nonneg bp,le_div_iff₀ dp]
    linarith
  rw [product,product,shear,shear,add_sub_add_left_eq_sub,← sub_smul (R := ℝ) _ _ N,
    norm_smul,norm_N,mul_one,Real.norm_eq_abs,← Finset.sum_sub_distrib]
  refine le_trans ?_ (le_abs_self _)
  have each (j : ℕ) (hj : j ∈ Finset.range d) :
      2*(d*β) ≤ sin (2*π*(d*β+j*β)) - sin (2*π*(0+j*β)) := by
    apply slope (by positivity) (by positivity)
    have t : (j:ℝ) ≤ d := by exact_mod_cast (Finset.mem_range.mp hj).le
    linarith [mul_le_mul_of_nonneg_right t bp]
  refine le_trans ?_ (Finset.sum_le_sum each)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  linarith

/-- This rules out *any* common length-only answer, including any
choice of a constant step raised to the requested length. -/
theorem obstruction (d : ℕ) (hd : 24 ≤ d) (β : ℝ)
    (lo : 1 ≤ d^2*β) (hi : d^2*β ≤ 2) (answer : Op) :
    ∃ u, u <:+: word A β 0 (d+d) ∧ u.length = d ∧ 1 ≤ ‖u.prod - answer‖ := by
  have gap := (separated d hd β lo hi).2
  rw [word_add,zero_add]
  by_cases h : 1 ≤ ‖(word A β (d*β) d).prod - answer‖
  · exact ⟨_,infix_append_left,length_word ..,h⟩
  refine ⟨_,infix_append_right,length_word ..,?_⟩
  have triangle := norm_sub_le_norm_sub_add_norm_sub (word A β (d*β) d).prod answer
    (word A β 0 d).prod
  rw [norm_sub_rev answer] at triangle
  linarith

/-- Even the stability-only smallness gate for transferring from
a single constant matrix fails, for every proposed constant. -/
theorem gate_fails (d : ℕ) (hd : 24 ≤ d) (β : ℝ)
    (lo : 1 ≤ d^2*β) (hi : d^2*β ≤ 2) (C : Op) (M ε : ℝ) (hm : 1 ≤ M)
    (close : ∀ z ∈ word A β 0 (d+d), ‖C-z‖ ≤ ε) :
    4 ≤ 2*((d:ℝ)+d)*M*ε := by
  have dp : (24:ℝ) ≤ d := by exact_mod_cast hd
  have bp : 0 ≤ β := by
    by_contra! neg
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (d:ℝ)) neg.le]
  have small : 0+d*β ≤ 1/6 := by
    apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < d)
    linarith
  have sep : 2*(d*β) ≤ ‖A (d*β) - A 0‖ := by
    rw [A,A,shear,shear,add_sub_add_left_eq_sub,← sub_smul (R := ℝ) _ _ N,
      norm_smul,norm_N,mul_one,Real.norm_eq_abs]
    apply le_trans _ (le_abs_self _)
    simpa using slope (by norm_num) (mul_nonneg (Nat.cast_nonneg d) bp) small
  have at_step (j : ℕ) (hj : j < d+d) : ‖C - A (j*β)‖ ≤ ε :=
    close _ (mem_map.mpr ⟨j,by simpa using hj,by simp⟩)
  have first : ‖C - A 0‖ ≤ ε := by simpa using at_step 0 (by omega)
  have other := at_step d (by omega)
  rw [norm_sub_rev] at other
  have near : d*β ≤ ε := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (A (d*β)) C (A 0)]
  have charge : 1 ≤ (d:ℝ)*ε := by
    linarith [mul_le_mul_of_nonneg_left near (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  linarith [one_le_mul_of_one_le_of_one_le hm charge]

end ThreeBody.ReturnShear
