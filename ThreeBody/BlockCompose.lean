module
public import ThreeBody.BlockPromise
public import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-70. Common polynomial features survive substitution of the
mesh-state approximants into each local Taylor coefficient. -/
@[expose] public section
namespace ThreeBody.BlockLearn
open BlockArc MvPolynomial

def overhead (d : ℕ) := 21*(d+1)
def degree (d l : ℕ) := d + l*d
def height (d A l B : ℕ) := A + B + l*(A + overhead d) + overhead l

namespace Budget
variable {d A l B : ℕ} {P Q : Polynomial21}

theorem mono (p : Budget d A P) (hd : d ≤ l) (ha : A ≤ B) : Budget l B P :=
  ⟨p.1.trans hd,fun e => (p.2 e).trans (pow_le_pow_right₀ (by norm_num) ha)⟩

theorem card (p : Budget d A P) : (P.support.card:ℝ) ≤ 2^overhead d := by
  have h := (Finset.card_le_card (cover p.1)).trans Finset.card_image_le
  rw [Finset.card_univ,Fintype.card_fin] at h
  rw [overhead,mul_comm,pow_mul]
  exact_mod_cast h.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 21)

theorem addMany {ι : Type} {s : Finset ι} (f : ι → Polynomial21)
    (cnt : (s.card:ℝ) ≤ 2^B) (h : ∀ i ∈ s, Budget d A (f i)) :
    Budget d (A+B) (∑ i ∈ s, f i) := by
  refine ⟨totalDegree_finsetSum_le fun i hi => (h i hi).1,fun e => ?_⟩
  rw [coeff_sum,pow_add,mul_comm]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum (fun i hi => (h i hi).2 e)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right cnt (by positivity)

theorem times (p : Budget d A P) (q : Budget l B Q) :
    Budget (d+l) (A+B+overhead l) (P*Q) := by
  refine ⟨(totalDegree_mul ..).trans (Nat.add_le_add p.1 q.1),fun e => ?_⟩
  conv_lhs => rw [Q.as_sum,Finset.mul_sum,coeff_sum]
  rw [pow_add,mul_comm,pow_add]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum (g := fun _ => (2:ℝ)^A * 2^B) ?_).trans
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right q.card (by positivity)
  intro i _
  rw [coeff_mul_monomial']
  split
  · rw [abs_mul]
    exact mul_le_mul (p.2 _) (q.2 _) (abs_nonneg _) (by positivity)
  · rw [abs_zero]
    positivity

theorem timesPow (p : Budget d A P) (q : Budget l B Q) (k : ℕ) :
    Budget (d+k*l) (A+k*(B+overhead l)) (P*Q^k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ,← mul_assoc,Nat.succ_mul,Nat.succ_mul,← add_assoc,← add_assoc,← add_assoc]
    exact ih.times q

theorem terms (p : Budget d A P) (f : Coord → Polynomial21)
    (q : ∀ i, Budget l B (f i)) (e : Coord →₀ ℕ) (s : Finset Coord) :
    Budget (d+(∑ i ∈ s, e i)*l) (A+(∑ i ∈ s, e i)*(B+overhead l))
      (P * ∏ i ∈ s, f i ^ e i) := by
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,mul_comm (f i ^ _),← mul_assoc,Finset.sum_insert hi,
      add_comm (e i),add_mul,add_mul,← add_assoc,← add_assoc]
    exact ih.timesPow (q i) _

theorem compose (p : Budget l B P) {f : Coord → Polynomial21} (q : ∀ i, Budget d A (f i)) :
    Budget (degree d l) (height d A l B) (bind₁ f P) := by
  rw [P.as_sum,map_sum]
  apply addMany _ p.card
  intro e he
  rw [bind₁_monomial]
  have c : Budget 0 B (C (P.coeff e)) := by
    refine ⟨(totalDegree_C _).le,fun u => ?_⟩
    rw [coeff_C]
    split
    · exact p.2 _
    · rw [abs_zero]; positivity
  have le : ∑ i ∈ e.support, e i ≤ l := (le_totalDegree he).trans p.1
  refine (c.terms f q e e.support).mono ?_ ?_
  · unfold degree
    exact Nat.add_le_add (Nat.zero_le _) (Nat.mul_le_mul_right _ le)
  · exact Nat.add_le_add (Nat.le_add_left ..) (Nat.mul_le_mul_right _ le)

end Budget
end ThreeBody.BlockLearn
