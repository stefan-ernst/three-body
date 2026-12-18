module
public import ThreeBody.BlockSubstitute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-70. A coefficient norm that pays for one source derivative.
It is submultiplicative with no dependence on degree. -/
@[expose] public section
noncomputable section
namespace ThreeBody.BlockLearn.Form
open BlockArc BlockColumns Chart MvPolynomial

def jet (p : P) := mass p + mass (pderiv src p)

theorem value_le (p : P) : mass p ≤ jet p := le_add_of_nonneg_right (mass_nonneg _)
theorem slope_le (p : P) : mass (pderiv src p) ≤ jet p := le_add_of_nonneg_left (mass_nonneg _)
theorem nn (p : P) : 0 ≤ jet p := (mass_nonneg _).trans (value_le _)
@[simp] theorem jet_zero : jet 0 = 0 := by simp [jet]
@[simp] theorem jet_one : jet 1 = 1 := by simp [jet]
@[simp] theorem jet_C (x : ℝ) : jet (C x) = |x| := by simp [jet]
@[simp] theorem jet_rat (x : ℚ) : jet (rat x) = |(x:ℝ)| := jet_C _
theorem jet_add (p q : P) : jet (p+q) ≤ jet p + jet q := by
  simp only [jet,map_add]
  rw [add_add_add_comm (mass p)]
  exact add_le_add (mass_add _ _) (mass_add _ _)
theorem jet_sub (p q : P) : jet (p-q) ≤ jet p + jet q := by
  simp only [jet,map_sub]
  rw [add_add_add_comm (mass p)]
  exact add_le_add (mass_sub _ _) (mass_sub _ _)
theorem jet_mul (p q : P) : jet (p*q) ≤ jet p * jet q := by
  simp only [jet,pderiv_mul]
  refine le_trans (add_le_add (mass_mul _ _) ((mass_add _ _).trans (add_le_add
    (mass_mul _ _) (mass_mul _ _)))) ?_
  nlinarith [mul_nonneg (mass_nonneg (pderiv src p)) (mass_nonneg (pderiv src q))]

theorem jet_sum {ι : Type} (s : Finset ι) (f : ι → P) :
    jet (∑ i ∈ s, f i) ≤ ∑ i ∈ s, jet (f i) := by
  simp only [jet,map_sum,Finset.sum_add_distrib]
  exact add_le_add (mass_sum _ _) (mass_sum _ _)

theorem jet_term (t : Axis) (x : ℝ) (j : ℕ) :
    jet (C x * X t^j) ≤ |x| * (1+j) := by
  rw [jet,C_mul_X_pow_eq_monomial,pderiv_monomial,mass_monomial,mass_monomial,
    abs_mul,abs_of_nonneg (show (0:ℝ) ≤ ↑((Finsupp.single t j) src) from Nat.cast_nonneg _),
    mul_add,mul_one]
  have h : (Finsupp.single t j) src ≤ j := by
    by_cases e : t = src
    · simp [e]
    · rw [Finsupp.single_eq_of_ne (Ne.symm e)]; exact Nat.zero_le _
  gcongr

def series {d : ℕ} (t : Axis) (v : Fin d → ℝ) : P := ∑ i, C (v i) * X t^i.val

theorem series_error {d : ℕ} (t : Axis) (v w : Fin d → ℝ) {E : ℝ}
    (hE : 0 ≤ E) (h : ∀ i, |v i - w i| ≤ E) :
    jet (series t v - series t w) ≤ d*(E*(1+d)) := by
  rw [series,series,← Finset.sum_sub_distrib]
  refine (jet_sum _ _).trans ((Finset.sum_le_card_nsmul _ _ (E*(1+d)) ?_).trans (by simp))
  intro i _
  rw [← sub_mul,← map_sub]
  exact (jet_term _ _ _).trans (mul_le_mul (h i)
    (by gcongr; exact i.isLt.le) (by positivity) hE)

variable {n d : ℕ}

theorem raw (t : Axis) (j : ℕ) (s : Fin d → Column n) :
    atCell t j (Flat.series s) = series t (fun i => Flat.val (s i) 0 j) := by
  have gen (l : Line n) : atCell t j l =
      (l.map fun a => rat (Flat.val a.2 0 j) * X t ^ a.1).sum := by
    induction l <;> simp_all [atCell]
  rw [gen,Flat.series,List.map_ofFn,List.sum_ofFn]
  rfl

theorem repair_error (t : Axis) (j : ℕ) (l : Line n) :
    jet (atCell t j (Flat.repair l) - atCell t j l) ≤
      3*|(Flat.val (Flat.correction l) 0 j:ℝ)| := by
  simp only [Flat.repair,atCell,Flat.val_scale,← add_assoc,add_sub_cancel_right]
  refine (jet_add _ _).trans ?_
  change jet (C _ * _) + jet (C _ * _) ≤ _
  refine (add_le_add (jet_term _ _ _) (jet_term _ _ _)).trans ?_
  push_cast
  rw [neg_one_mul,map_neg,abs_neg]
  change |(Flat.val (Flat.correction l) 0 j:ℝ)| * (1+0) +
    |(Flat.val (Flat.correction l) 0 j:ℝ)| * (1+1) ≤ _
  linarith

def ends {d : ℕ} (v : Fin (d+1) → ℝ) (t : ℝ) := ∑ i, v i * t^i.val

theorem endpoint {s : Fin (d+1) → Column n} (j : ℕ) (w : Fin (d+1) → ℝ)
    {E : ℝ} (h : ∀ i, |(Flat.val (s i) 0 j:ℝ) - w i| ≤ E) (t : ℚ) (ht : |(t:ℝ)| ≤ 1) :
    |(Flat.eval j t (Flat.series s):ℝ) - ends w t| ≤ (d+1:ℝ)*E := by
  rw [Flat.eval_series,ends,Rat.cast_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_card_nsmul _ _ E ?_).trans (by simp))
  intro i _
  rw [Rat.cast_mul,Rat.cast_pow,← sub_mul,abs_mul,abs_pow]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)).trans (h i)

def loss (d : ℕ) (E H : ℝ) := 3*((d+1:ℝ)*E + H + (d+1:ℝ)*E) + (d+1:ℝ)*(E*(1+(d+1:ℝ)))

theorem repaired {s : Fin (d+1) → Column n} {v : ℕ → Fin (d+1) → ℝ} {E H : ℝ}
    (hE : 0 ≤ E) (hH : 0 ≤ H)
    (approx : ∀ j < 2^n, ∀ i, |(Flat.val (s i) 0 j:ℝ) - v j i| ≤ E)
    (seams : ∀ j, j+1 < 2^n → |ends (v j) 1 - ends (v (j+1)) 0| ≤ H)
    (t : Axis) (j : ℕ) (hj : j < 2^n) :
    jet (atCell t j (Flat.repair (Flat.series s)) - series t (v j)) ≤ loss d E H := by
  let l := Flat.series s
  have corr : |(Flat.val (Flat.correction l) 0 j:ℝ)| ≤ (d+1:ℝ)*E + H + (d+1:ℝ)*E := by
    simp only [Flat.correction,Flat.val_add,Flat.val_scale,Flat.val_mul,
      Flat.previous_eq _ _ _ hj,Flat.collect_eq,Flat.val_const]
    cases j with
    | zero => simp; positivity
    | succ j =>
      simp only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,one_mul,neg_one_mul,
        ← sub_eq_add_neg,Rat.cast_sub]
      have e := endpoint j (v j) (approx j (by omega)) 1 (by norm_num)
      have e' := endpoint (j+1) (v (j+1)) (approx (j+1) hj) 0 (by norm_num)
      rw [Rat.cast_one] at e
      rw [Rat.cast_zero,abs_sub_comm] at e'
      exact (abs_sub_le _ (ends (v (j+1)) 0) _).trans
        (add_le_add ((abs_sub_le _ (ends (v j) 1) _).trans (add_le_add e (seams j hj))) e')
  rw [← sub_add_sub_cancel _ (atCell t j l)]
  refine (jet_add _ _).trans (add_le_add
    ((repair_error _ _ _).trans (mul_le_mul_of_nonneg_left corr (by norm_num))) ?_)
  rw [show l = Flat.series s from rfl,raw]
  simpa only [Nat.cast_add,Nat.cast_one] using
    series_error t (fun i => (Flat.val (s i) 0 j:ℝ)) (v j) hE (approx j hj)

end ThreeBody.BlockLearn.Form
