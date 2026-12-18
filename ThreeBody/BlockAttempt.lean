module
public import ThreeBody.BlockAssemble
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-70. One fixed-budget rational attempt. Separate the four
quantitative coefficient inequalities from every other acceptance test. -/
@[expose] public section
namespace ThreeBody.BlockLearn
open BlockArc BlockCheck BlockColumns BlockTrain

def draft {n : ℕ} (d : ℕ) (a : Arrays n) (R : ℚ) : Candidate :=
  ⟨n,d,a,1/R^4,1/(16*R^6),R,1/(16*R),1/(16*R^6),fun _ => 0⟩

def finish (q : Query) (a : Candidate) : Candidate :=
  { a with answer := fun i => chop (q.p+4) (a.sample |q.T| (.inl i)) }

theorem rounded (q : Query) (a : Candidate) : rounding q (finish q a) := by
  intro i
  change |a.sample |q.T| (.inl i) - chop _ _| ≤ _
  rw [abs_sub_comm]
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_abs,Rat.cast_sub]
  refine (chop_error _ _).trans ?_
  simp only [ulp,Query.tolerance,Rat.cast_div,Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat,
    Rat.cast_pow,pow_add]
  apply one_div_le_one_div_of_le (by positivity)
  rw [mul_comm (10:ℝ)]
  gcongr
  norm_num

theorem strict {H R : ℚ} (hR : 1 ≤ R) (hH : H ≤ R) :
    2*(R*(1/(16*R^6)) + H*(1/(16*R)*(1/R^4)+R*(1/(16*R^6)))) < 1/R^4 := by
  have hp : 0 < R := by linarith
  apply lt_of_le_of_lt (b := 2*(R*(1/(16*R^6)) + R*(1/(16*R)*(1/R^4)+R*(1/(16*R^6)))))
  · gcongr
  field_simp
  linarith

theorem bracket_of_close {d w δ : ℚ} (hd : 0 < d)
    (close : |(w:ℝ) - (Real.sqrt (d:ℝ))⁻¹| ≤ δ) : bracket d w δ := by
  let s := Real.sqrt (d:ℝ)
  have hp : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have h : -(δ:ℝ) ≤ w - s⁻¹ ∧ (w:ℝ) - s⁻¹ ≤ δ := abs_le.mp close
  have nn : 0 ≤ (w:ℝ)+δ := by linarith [inv_pos.mpr hp]
  have lo : max 0 ((w:ℝ)-δ) * s ≤ 1 := by
    exact (mul_le_mul_of_nonneg_right (max_le (inv_pos.mpr hp).le
      (by linarith : (w:ℝ)-δ ≤ s⁻¹)) hp.le).trans_eq (inv_mul_cancel₀ hp.ne')
  have hi : 1 ≤ ((w:ℝ)+δ) * s := by
    rw [← div_le_iff₀ hp,one_div]
    linarith
  have low := pow_le_pow_left₀ (mul_nonneg (le_max_left _ _) hp.le) lo 2
  have high := pow_le_pow_left₀ zero_le_one hi 2
  have sq : s^2 = d := Real.sq_sqrt (by exact_mod_cast hd.le)
  rw [mul_pow,sq,one_pow] at low high
  exact ⟨by exact_mod_cast nn,by exact_mod_cast low,by exact_mod_cast high⟩

theorem launch_of_close (q : Query) (a : Candidate) (mass : ∀ i, 0 < q.m i)
    (apart : ∀ i j, i ≠ j → 0 < q.square i j)
    (close : ∀ i, |(Flat.eval 0 0 (a.cores.Y i):ℝ) - graph q.input.p q.input.v i| ≤ a.δ) :
    launchTest q a := by
  have at0 (i) : a.sample 0 i = Flat.eval 0 0 (a.cores.Y i) := by
    simp [Candidate.sample,Flat.at_point]
  refine ⟨mass,apart,fun i => ?_,fun e => ?_⟩
  · rw [at0,abs_sub_comm]
    have h := close (.inl i)
    rcases i with ⟨i,k⟩|⟨i,k⟩ <;>
      simp only [graph,physical,Query.input] at * <;> exact_mod_cast h
  · have ne : left e ≠ right e := by fin_cases e <;> decide
    apply bracket_of_close (apart _ _ ne)
    rw [at0,← square_eq]
    exact close (.inr e)

namespace Setup
variable {c : Setup} {q : Query} {k : ℕ}

def candidate (c : Setup) (q : Query) (k : ℕ) :=
  finish q (draft c.depth (c.arrays q) (2^k))

def attempt (c : Setup) (q : Query) (k : ℕ) := check q (c.candidate q k)

structure Scale (c : Setup) (q : Query) (k : ℕ) : Prop where
  date : |q.T| ≤ (2:ℚ)^c.n / 2^c.depth
  cells : c.n ≤ k
  requested : q.p+4 ≤ k
  precision : 6*k+5 ≤ 10*c.u

theorem Scale.budget (s : c.Scale q k) : budget q (c.candidate q k) := by
  let R : ℚ := 2^k
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hh : (2:ℚ)^c.n / 2^c.depth ≤ R :=
    (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans
      (pow_le_pow_right₀ (by norm_num) s.cells)
  change |q.T| ≤ _ ∧ 0 < 1/R^4 ∧ 1/R^4 ≤ q.tolerance ∧
    0 ≤ 1/(16*R^6) ∧ 0 ≤ R ∧ 0 ≤ 1/(16*R) ∧ 0 ≤ 1/(16*R^6) ∧ _
  have hp : 0 < R := by linarith
  refine ⟨s.date,by positivity,?_,by positivity,hp.le,by positivity,by positivity,strict hR hh⟩
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ ≤ (2:ℚ)^(q.p+4) := by rw [pow_add,mul_comm 10]; gcongr; norm_num
    _ ≤ R := pow_le_pow_right₀ (by norm_num) s.requested
    _ ≤ _ := le_self_pow₀ hR (by decide)

theorem Scale.launch (s : c.Scale q k) {F : c.Data} (h : F.Bounds q)
    (mass : ∀ i, 0 < q.m i) (apart : ∀ i j, i ≠ j → 0 < q.square i j) :
    launchTest q (c.candidate q k) := by
  have hp := s.precision
  apply launch_of_close q _ mass apart
  intro i
  refine (launch_value h (by omega) apart i).trans ?_
  change 2 * ulp (10*c.u) ≤ ((1/(16*((2:ℚ)^k)^6):ℚ):ℝ)
  refine (mul_le_mul_of_nonneg_left (ulp_anti hp) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [ulp,mul_comm 6 k,pow_add,pow_mul]
  push_cast
  field_simp
  norm_num

structure Tests (q : Query) (a : Candidate) : Prop where
  state : ∀ i, Small (a.cores.defect q.m q.σ a.rate a.r i) a.B
  kernel : ∀ i j, Small (pair (a.cores.K i j)) (a.M/21)
  backward : ∀ i j, Small (a.cores.backward a.rate i j) (a.ε/21)
  diagonal : ∀ i j, Small (a.cores.diagonal i j) (1/2/21)

/-- Reduction only. The outstanding `Tests` premise consists of the
four quantitative coefficient bounds, not a passing-check hypothesis. -/
theorem of_tests (s : c.Scale q k) {F : c.Data} (h : F.Bounds q)
    (mass : ∀ i, 0 < q.m i) (apart : ∀ i j, i ≠ j → 0 < q.square i j)
    (tests : Tests q (c.candidate q k)) :
    c.attempt q k = some (c.candidate q k).answer := by
  have seams := c.matched q
  exact accepts q _ s.budget (s.launch h mass apart) (rounded q _)
    ⟨seams.1,seams.2,tests.state,tests.kernel,tests.backward,tests.diagonal⟩

end Setup
end ThreeBody.BlockLearn
