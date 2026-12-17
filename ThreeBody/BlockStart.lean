module
public import ThreeBody.BlockSlack
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-69. Nonvacuity through the same finite tests, without a special
acceptance branch. A constant trial and identity kernel work locally
for every ordinary rational input and every requested precision. -/
@[expose] public section
namespace ThreeBody.BlockCheck
open BlockArc BlockTrain BlockTrain.Poly BlockColumns

theorem exists_bracket {d δ : ℚ} (hd : 0 < d) (hδ : 0 < δ) : ∃ w, bracket d w δ := by
  let s := Real.sqrt (d:ℝ)
  have hp : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have h : 0 < (δ:ℝ) := by exact_mod_cast hδ
  obtain ⟨w,hw,hw'⟩ := exists_rat_btwn (lt_add_of_pos_right s⁻¹ h)
  have nn : 0 ≤ (w:ℝ)+δ := by linarith [inv_pos.mpr hp]
  have lo : max 0 ((w:ℝ)-δ) * s ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (max_le (inv_pos.mpr hp).le
      (by linarith : (w:ℝ)-δ ≤ s⁻¹)) hp.le).trans_eq (inv_mul_cancel₀ hp.ne')
  have hi : 1 ≤ ((w:ℝ)+δ) * s := by
    rw [← div_le_iff₀ hp,one_div]
    linarith
  have low := pow_le_pow_left₀ (mul_nonneg (le_max_left _ _) hp.le) lo 2
  have high := pow_le_pow_left₀ zero_le_one hi 2
  have sq : s^2 = d := Real.sq_sqrt (by exact_mod_cast hd.le)
  rw [mul_pow,sq,one_pow] at low high
  exact ⟨w,by exact_mod_cast nn,by exact_mod_cast low,by exact_mod_cast high⟩

namespace Start

def scalar (q : ℚ) : Column 0 := ⟨1,fun _ => 1,Fin.elim0,fun _ => q⟩
def arrays (z : Coord → ℚ) : Arrays 0 where
  Y l := [(0,scalar (z l))]
  A _ _ := []
  K l b := [(0,0,scalar (if l = b then 1 else 0))]

theorem scalar_value (q : ℚ) (w : Word 0) : (scalar q).net.read w = q := by
  rw [Net.read]
  change (∑ _ : Fin 1, q * 1) = q
  simp

theorem no_joins (p : Poly 0) : Match p := by
  intro i hi k hk
  rw [pow_zero] at hi
  omega

theorem constant_kernel (q : ℚ) (h : q = 0 ∨ q = 1) :
    Small (pair [(0,0,scalar q)]) (21/21) := by
  refine ⟨by norm_num,fun i _ j _ k _ e he => ?_⟩
  simp [keys,pair] at he
  subst e
  rcases h with rfl|rfl <;> norm_num [keys,pair,coeff,scalar_value]

theorem identity (q : ℚ) :
    Small (sub (const q) (diag (pair [(0,0,scalar q)]))) (1/2/21) := by
  refine ⟨by norm_num,fun i _ j _ k _ e he => ?_⟩
  have eq : ((0,0,0):Power) = 0 := rfl
  have zero : e = 0 := by simpa [keys,sub,const,diag,pair,scale,mul,eq] using he
  subst e
  norm_num [coeff,sub,const,diag,pair,scale,mul,scalar_value,eq]

theorem empty : Small ([] : Poly 0) (0/21) := by
  refine ⟨by norm_num,fun i _ j _ k _ e he => ?_⟩
  simp [keys] at he

/-- A common finite entry budget for all components and both signs. -/
theorem finite_budget {ι : Type} [Fintype ι] (f : ι → Poly 0) :
    ∃ B : ℚ, 0 ≤ B ∧ ∀ i, Small (f i) B := by
  let a := fun i e => |((keys (f i)).card : ℚ) * (coeff e (f i)).read (word 0 0 0 0)|
  let B := ∑ i, ∑ e ∈ keys (f i), a i e
  have nn (i) : 0 ≤ ∑ e ∈ keys (f i), a i e := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb : 0 ≤ B := Finset.sum_nonneg fun i _ => nn i
  refine ⟨B,hb,fun i => ⟨hb,?_⟩⟩
  intro l hl j hj k hk e he
  have h : a i e ≤ B := (Finset.single_le_sum (f := a i) (fun _ _ => abs_nonneg _) he).trans
    (Finset.single_le_sum (fun i _ => nn i) (Finset.mem_univ i))
  have w : word 0 l j k = word 0 0 0 0 := Subsingleton.elim _ _
  rw [w,pow_zero,one_mul,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem common (z : Coord → ℚ) (m : Body → ℚ) (r : ℚ) :
    ∃ B : ℚ, 0 ≤ B ∧ ∀ (a : ℚ) (σ : ℚ), (σ = -1 ∨ σ = 1) →
      ∀ l, Small ((arrays z).defect m σ a r l) B := by
  obtain ⟨B,hb,h⟩ := finite_budget (fun i : Bool × Coord =>
    (arrays z).defect m (if i.1 then -1 else 1) 0 r i.2)
  refine ⟨B,hb,fun a σ hs l => ?_⟩
  have eq : (arrays z).defect m σ a r l = (arrays z).defect m σ 0 r l := by
    unfold Arrays.defect
    have zero : derivV (line ((arrays z).Y l)) = [] := by simp [arrays,derivV,line]
    rw [zero]
    rfl
  rw [eq]
  rcases hs with rfl|rfl
  · exact h (true,l)
  · exact h (false,l)

def initial (q : Query) (w : Body → ℚ) : Coord → ℚ :=
  Sum.elim (physical q.x q.v) w

def seed (q : Query) (w : Body → ℚ) (B : ℚ) (d : ℕ) : Candidate :=
  ⟨0,d,arrays (initial q w),q.tolerance,q.tolerance/100,21,0,B,physical q.x q.v⟩

theorem constant_sample (q : Query) (w : Body → ℚ) (B : ℚ) (d : ℕ) (t : ℚ) (i : Coord) :
    (seed q w B d).sample t i = initial q w i := by
  simp [Candidate.sample,seed,arrays,line,atPoint,Net.atWord_eq,scalar_value]

end Start

open Start in
/-- For every valid rational launch and precision one finite candidate
works at *all* sufficiently small dates of either sign, including zero.
This is nonvacuity, not a claim about cost or a long-time constructor. -/
theorem local_acceptance (q : Query) (mass : ∀ i, 0 < q.m i)
    (apart : ∀ i j, i ≠ j → 0 < q.square i j) :
    ∃ (d : ℕ) (c : Candidate), ∀ T : ℚ, |T| ≤ 1/2^d →
      check {q with T := T} c = some (physical q.x q.v) := by
  have hr : 0 < q.tolerance := by unfold Query.tolerance; positivity
  have roots (e : Body) : ∃ w, bracket (q.square (left e) (right e)) w (q.tolerance/100) :=
    exists_bracket (apart _ _ (by fin_cases e <;> decide)) (by positivity)
  choose w hw using roots
  obtain ⟨B,hb,h⟩ := common (initial q w) q.m q.tolerance
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (100*B/q.tolerance) (by norm_num : (1:ℚ) < 2)
  refine ⟨d,seed q w B d,fun T ht => ?_⟩
  apply accepts
  · have b : 1/(2:ℚ)^d*B < q.tolerance/100 := by
      rw [div_lt_iff₀ hr] at hd
      field_simp
      linarith
    refine ⟨by simpa [Candidate.horizon,Candidate.rate,seed] using ht,hr,le_rfl,
      div_nonneg hr.le (by norm_num),by norm_num [seed],le_rfl,hb,?_⟩
    simp only [Candidate.horizon,Candidate.rate,seed,pow_zero]
    linarith
  · refine ⟨mass,apart,fun i => ?_,fun e => ?_⟩
    · rw [constant_sample]
      simp [initial,seed]
      positivity
    · rw [constant_sample]
      exact hw e
  · intro i
    rw [constant_sample]
    change |physical q.x q.v i - physical q.x q.v i| ≤ q.tolerance
    simpa using hr.le
  · refine ⟨fun _ => no_joins _,fun _ _ => no_joins _,?_,?_,?_,?_⟩
    · exact h _ _ (by unfold Query.σ; split <;> simp)
    · exact fun l b => constant_kernel (if l = b then 1 else 0) (by split <;> simp)
    · intro l b
      have zero : (arrays (initial q w)).backward ((seed q w B d).rate) l b = [] := by
        simp [Arrays.backward,arrays,pair,line,derivV,sumZ,sum3,scale,mul,const]
      exact zero.symm ▸ empty
    · exact fun l b => identity (if l = b then 1 else 0)

end ThreeBody.BlockCheck
