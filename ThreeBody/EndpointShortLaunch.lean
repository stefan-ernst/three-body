module

public import ThreeBody.EndpointShortStage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-108. Fixed unit masses, a shrinking launch with a nonzero
observation date and precision n. The verifier admits a single
linear stage despite the large necessary radius. -/
@[expose] public noncomputable section
namespace ThreeBody.EndpointDiscovery.ShortStage
open BlockArc BlockCheck EndpointDomain BlockLearn.Binary Storage
open BlockLearn (Bits InputBits)
open EndpointRelation (start)

def axis : Body → ℚ := ![-1,0,1]
def radius (n : ℕ) : ℚ := 2^(n+1)
def family (c n : ℕ) : Query :=
  ⟨fun _ => 1,fun i k => if k = 0 then axis i / 2^n else 0,fun _ _ => 0,
    1/(c*2^n*(radius n)^6),n⟩
def propose (q : Query) := make q (radius q.p) (2*q.p+7)
def witness (c n : ℕ) := propose (family c n)

theorem positive {c : ℕ} (hc : 0 < c) (n : ℕ) : 0 < (family c n).T := by
  simp only [family,radius]
  positivity

private theorem gap (c n : ℕ) (i j : Body) (ne : i ≠ j) :
    (1/(2:ℝ)^n) ≤ separation ((family c n).input.p i) ((family c n).input.p j) := by
  rw [separation,Real.le_sqrt (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  apply le_trans _ (Finset.single_le_sum (f := fun k =>
    ((family c n).input.p j k - (family c n).input.p i k)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ 0))
  have large : 1 ≤ ((axis j:ℝ) - (axis i:ℝ))^2 := by
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | norm_num [axis]
  simp only [family,Query.input,ite_true,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,← sub_div,div_pow,
    one_pow]
  exact div_le_div_of_nonneg_right large (by positivity)

theorem reciprocal (c n : ℕ) :
    (separation ((family c n).input.p 0) ((family c n).input.p 1))⁻¹ = 2^n := by
  simp [separation,Fin.sum_univ_three,Query.input,family,axis,Real.sqrt_sq_eq_abs,
    abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^n)]

private theorem room (c n : ℕ) : ‖start (family c n)‖+1 ≤ (radius n:ℝ) := by
  have one : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have bound : ‖start (family c n)‖ ≤ (2:ℝ)^n := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    rintro ((⟨i,k⟩|⟨i,k⟩)|e) <;> rw [Real.norm_eq_abs]
    · change |((family c n).x i k:ℝ)| ≤ _
      by_cases h : k = 0
      · have a : |(axis i : ℝ)| ≤ 1 := by fin_cases i <;> norm_num [axis]
        simp only [family,h,ite_true,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,abs_div,
          abs_of_pos (by positivity : (0:ℝ) < 2^n)]
        exact (div_le_self (abs_nonneg _) one).trans (a.trans one)
      · simp [family,h]
    · change |((0:ℚ):ℝ)| ≤ _
      simp
    · have ne : left e ≠ right e := by fin_cases e <;> decide
      have g := gap c n _ _ ne
      rw [start,graph,abs_of_pos (inv_pos.mpr (lt_of_lt_of_le (by positivity) g))]
      simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (by positivity) g
  rw [radius,Rat.cast_pow,Rat.cast_ofNat,pow_succ]
  linarith

theorem accepted {c : ℕ} (hc : 0 < c)
    (large : 320 * BlockLearn.Cell.scale (fun _ => 1) ≤ (c:ℝ)) (n : ℕ) :
    Pass (family c n) (witness c n) := by
  let q := family c n
  let R : ℝ := radius n
  have one : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have Rone : 1 ≤ R := by simp only [R,radius,Rat.cast_pow,Rat.cast_ofNat]; exact one_le_pow₀ (by norm_num)
  have Rp := zero_lt_one.trans_le Rone
  have speed : |(q.T:ℝ)| * BlockLearn.Cell.scale q.m * R^5 ≤ 1/(320*2^n) := by
    rw [abs_of_pos (by exact_mod_cast positive hc n : 0 < (q.T:ℝ))]
    have date : (q.T:ℝ) = 1/((c:ℝ)*2^n*R^6) := by simp [q,family,R]
    rw [date]
    field_simp
    rw [mul_comm _ 320]
    exact large.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) Rone)
  have safe : BlockLearn.Cell.Safe q.m q.T R := by
    refine ⟨Rone,?_⟩
    have le : (1:ℝ)/(320*2^n) ≤ 1/320 :=
      one_div_le_one_div_of_le (by norm_num) (le_mul_of_one_le_right (by norm_num) one)
    linarith
  have tail : R*(1/2^(2*n+7)) = 1/(64*2^n) := by
    unfold R
    rw [radius,Rat.cast_pow,Rat.cast_ofNat,pow_succ,show 2*n+7 = n+n+7 by omega,pow_add,pow_add]
    field_simp
    ring
  refine pass (fun _ => zero_lt_one) ?_ (room c n) safe ?_
  · intro i j ne
    have g := (by positivity : (0:ℝ) < 1/2^n).trans_le (gap c n i j ne)
    rw [square_eq] at g
    exact_mod_cast Real.sqrt_pos.mp g
  · change _ + 2*(R*(1/2^(2*n+7))) ≤ 1/(10*(2:ℝ)^n)
    rw [tail]
    apply (add_le_add_left speed _).trans
    field_simp
    norm_num

theorem linear (c n : ℕ) :
    query.len (family c n) + recordWire.len (witness c n) ≤ 10^20 * (c+n+1) := by
  let h := c+n+(n+1)*6
  have r : Bits (n+1) (radius n) := Bits.two _
  have fields : InputBits (family c n) h := by
    refine ⟨fun _ => Bits.one _,?_,fun _ _ => Bits.zero _,?_⟩
    · intro i k
      simp only [family]
      split
      · have small : Bits 0 (axis i) := by fin_cases i <;> constructor <;> decide
        exact (small.div (Bits.two n)).mono (by unfold h; omega)
      · exact Bits.zero _
    · exact (Bits.one 0).div (((Bits.nat (Nat.lt_two_pow_self.le : c ≤ 2^c)).mul
        (Bits.two n)).mul (r.pow 6)) |>.mono (by unfold h; omega)
  have tol : Bits h (family c n).tolerance := by
    have ten : Bits 4 10 := by constructor <;> decide
    exact ((Bits.one 0).div (ten.mul (Bits.two n))).mono (by unfold h; omega)
  have ans : ∀ i, Bits h (EndpointForms.launch (family c n) i) := by
    rintro (⟨i,j⟩|⟨i,j⟩)
    · exact fields.pos i j
    · exact fields.vel i j
  apply (Nat.add_le_add (query_len fields)
    (length (r.mono (by unfold h; omega : n+1 ≤ h)) tol ans (2*n+7))).trans
  simp only [recordCost,formCost,polyCost,listCost,show (family c n).p = n from rfl,h]
  norm_num
  omega

end ThreeBody.EndpointDiscovery.ShortStage
