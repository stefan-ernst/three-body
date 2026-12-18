module

public import ThreeBody.EndpointLabels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-108. The rational leaf in R20a §3, including the error of all
three radicals. Only the proof evaluates at the exact graph point. -/
@[expose] public section
namespace ThreeBody.EndpointDiscovery
open BlockArc BlockCheck BlockLearn PredictionTarget
open EndpointForms (State view)

noncomputable def inflate (x : State) : Z :=
  graph (fun i k => x (.inl (i,k))) (fun i k => x (.inr (i,k)))

theorem inflate_view (x : Z) : inflate (view x) = liftState x := rfl

theorem view_inflate (x : State) : view (inflate x) = x := by
  funext i
  cases i <;> rfl

namespace Taylor

def gap (x : Answer) (i j : Body) :=
  ∑ k : Body, (x (.inl (j,k)) - x (.inl (i,k)))^2

def rounded (s : ℕ) (x : Answer) : Start
  | .inl i => x i
  | .inr e => radical s (gap x (left e) (right e))

def leaf (m : Body → ℚ) (h : ℚ) (B p : ℕ) (x : Answer) : Answer :=
  let D := p+B+2
  let s := D+D+4
  let y := Cell.endpoint m h (rounded s x) D s
  fun i => y (.inl i)

theorem radical_below (s : ℕ) (q : ℚ) (hq : 0 < q) :
    |(radical s q : ℝ)| ≤ (Real.sqrt (q:ℝ))⁻¹ := by
  let z : ℚ := (2^s)^2 * q⁻¹
  have lower : (Nat.sqrt ⌊z⌋₊ : ℚ)^2 ≤ z :=
    le_trans (by exact_mod_cast Nat.sqrt_le' ⌊z⌋₊) (Nat.floor_le (by unfold z; positivity))
  have le : (Nat.sqrt ⌊z⌋₊ : ℝ) ≤ Real.sqrt (z:ℝ) :=
    (Real.le_sqrt (by positivity) (by unfold z; positivity)).mpr (by exact_mod_cast lower)
  have eq : Real.sqrt (z:ℝ) = 2^s * (Real.sqrt (q:ℝ))⁻¹ := by
    simp only [z,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_inv,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : (0:ℝ) ≤ 2^s),Real.sqrt_inv]
  rw [eq,mul_comm] at le
  change |((Nat.sqrt ⌊z⌋₊ / 2^s : ℚ) : ℝ)| ≤ _
  push_cast
  rw [abs_of_nonneg (by positivity)]
  exact (div_le_iff₀ (by positivity)).mpr le

theorem lift_bounds (s : ℕ) (x : Answer) (reg : Regular (inflate (EndpointForms.cast x))) :
    let z := inflate (EndpointForms.cast x)
    ‖lift (rounded s x)‖ ≤ ‖z‖ ∧ ‖lift (rounded s x) - z‖ ≤ ulp s := by
  let z := inflate (EndpointForms.cast x)
  have edge (e : Body) :
      0 < gap x (left e) (right e) ∧
      z (.inr e) = (Real.sqrt (gap x (left e) (right e) : ℝ))⁻¹ := by
    have eq (i j : Body) : separation (pos z i) (pos z j) = Real.sqrt (gap x i j : ℝ) := by
      simp [z,pos,inflate,graph,physical,EndpointForms.cast,gap,separation]
    have h := reg (left e) (right e) (by fin_cases e <;> decide)
    rw [eq] at h
    exact ⟨by exact_mod_cast Real.sqrt_pos.mp h,congrArg Inv.inv (eq _ _)⟩
  constructor
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
    intro i
    apply le_trans _ (norm_le_pi_norm z i)
    cases i with
    | inl i => cases i <;> exact le_rfl
    | inr e =>
      rw [Real.norm_eq_abs,Real.norm_eq_abs,(edge e).2]
      exact (radical_below s _ (edge e).1).trans (le_abs_self _)
  · apply (pi_norm_le_iff_of_nonneg (ulp_pos s).le).mpr
    intro i
    rw [Real.norm_eq_abs,Pi.sub_apply]
    cases i with
    | inl i =>
      have eq : lift (rounded s x) (.inl i) = z (.inl i) := by cases i <;> rfl
      rw [eq,sub_self,abs_zero]
      exact (ulp_pos s).le
    | inr e =>
      change |lift (rounded s x) (.inr e) - z (.inr e)| ≤ _
      rw [(edge e).2]
      exact radical_error s _ (edge e).1

private theorem budget {R : ℝ} (p B : ℕ) (one : 1 ≤ R) (size : R ≤ 2^B) :
    let D := p+B+2
    let s := D+D+4
    ulp s + (((D:ℝ)+1) * (5*R * ulp s) + R * ulp D) ≤ ulp p := by
  let D := p+B+2
  have n : (D:ℝ)+1 ≤ 2^D := by exact_mod_cast Nat.lt_two_pow_self (n := D)
  have r := zero_le_one.trans one
  have u : ulp (D+D+4) * 2^D * 16 = ulp D := by
    unfold ulp
    rw [pow_add,pow_add]
    field_simp
    ring
  have tail : 4 * (2:ℝ)^B * ulp D = ulp p := by
    unfold ulp D
    rw [pow_add,pow_add]
    field_simp
    ring
  have pos := ulp_pos (D+D+4)
  have a := mul_le_mul_of_nonneg_right n (show 0 ≤ 5*R * ulp (D+D+4) by positivity)
  have e : ulp (D+D+4) ≤ R * ulp D :=
    (ulp_anti (by omega : D ≤ D+D+4)).trans (le_mul_of_one_le_left (ulp_pos D).le one)
  change ulp (D+D+4) + (((D:ℝ)+1) * (5*R * ulp (D+D+4)) + R * ulp D) ≤ _
  rw [← tail]
  linarith only [a,e,pos,mul_le_mul_of_nonneg_right size (ulp_pos D).le,
    congrArg (R * ·) u]

theorem accurate {m : Body → ℚ} {h : ℚ} {R : ℝ} {B : ℕ} (p : ℕ)
    (safe : Cell.Safe m h R) (size : R ≤ 2^B) (x : Answer)
    (reg : Regular (inflate (EndpointForms.cast x)))
    (room : ‖inflate (EndpointForms.cast x)‖+1 ≤ R) :
    dist (EndpointForms.cast (leaf m h B p x))
      (view (realStep m h (inflate (EndpointForms.cast x)))) ≤ ulp p := by
  let D := p+B+2
  let s := D+D+4
  let z := inflate (EndpointForms.cast x)
  let a := rounded s x
  obtain ⟨norm,err⟩ := lift_bounds s x reg
  have ra : ‖lift a‖ + 1 ≤ R := le_trans (add_le_add_left norm _) room
  have ea := safe.expansion (step_arc safe ra)
  have ez := safe.expansion (step_arc safe room)
  have ha : ‖lift a‖ ≤ R := by linarith
  have hz : ‖z‖ ≤ R := by unfold z; linarith
  apply (dist_pi_le_iff (ulp_pos p).le).mpr
  intro i
  let c : Coord := .inl i
  let f (y : Z) (k : ℕ) := MvPolynomial.eval y (Cell.poly m h k c)
  let J (y : Z) := ∑ k ∈ Finset.range (D+1), f y k
  have tail : |J z - realStep m h z c| ≤ R * ulp D := by
    simpa only [J,f,z,← Cell.coeff_poly] using ez.tail c D
  have poly : |J (lift a) - J z| ≤ ((D:ℝ)+1) * (5*R * ulp s) := by
    unfold J
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply (Finset.sum_le_sum (g := fun _ => 5*R * ulp s) ?_).trans
    · simp
    intro k _
    exact (safe.small.lip ha hz c k).trans
      (mul_le_mul_of_nonneg_left err (by linarith [safe.1]))
  have chopBound : |(Cell.endpoint m h a D s c : ℝ) - J (lift a)| ≤ ulp s := by
    rw [Cell.endpoint,BlockTrain.Net.tabulate_eq]
    have eq : ((∑ k ∈ Finset.range (D+1), Cell.table m h a D k c : ℚ) : ℝ) = J (lift a) := by
      rw [Rat.cast_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      exact (Cell.coefficients ea D c k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).trans
        (Cell.coeff_poly ..)
    rw [← eq]
    exact chop_error ..
  rw [Real.dist_eq]
  apply le_trans _ (budget p B safe.1 size)
  apply (abs_sub_le _ (J (lift a)) _).trans
  exact add_le_add chopBound ((abs_sub_le _ (J z) _).trans (add_le_add poly tail))

end Taylor
end ThreeBody.EndpointDiscovery
