module

public import ThreeBody.DistanceCertificate
public import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact expressions from rational constants, field operations and finitely
many real square roots. A cubic obstruction on a single parabolic launch. -/
@[expose] public section
noncomputable section
namespace ThreeBody.SquareRoots

def adjoin (K : Subfield ℝ) (z : ℝ) := Subfield.closure (insert z (K : Set ℝ))

/-- Each step permits all field operations and either real sign of one
square root of a previously available number. -/
inductive Tower : Subfield ℝ → Prop
  | base : Tower (Rat.castHom ℝ).fieldRange
  | step {K : Subfield ℝ} (h : Tower K) (z : ℝ) (hz : z^2 ∈ K) : Tower (adjoin K z)

def Constructible (x : ℝ) : Prop := ∃ K, Tower K ∧ x ∈ K

-- Every element after one adjoining step is a + b z. In the inverse
-- case handle a vanishing conjugate separately, even if z was already in K.
private theorem linear_form {K : Subfield ℝ} {z x : ℝ} (hz : z^2 ∈ K)
    (hx : x ∈ adjoin K z) : ∃ a ∈ K, ∃ b ∈ K, x = a + b*z := by
  have basic (y : ℝ) (hy : y ∈ K) : ∃ a ∈ K, ∃ b ∈ K, y = a + b*z :=
    ⟨y, hy, 0, K.zero_mem, by ring⟩
  unfold adjoin at hx
  induction hx using Subfield.closure_induction with
  | mem y hy =>
    rcases hy with rfl | hy
    · exact ⟨0, K.zero_mem, 1, K.one_mem, by ring⟩
    · exact basic _ hy
  | one => exact basic _ K.one_mem
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h₁
    obtain ⟨c, hc, d, hd, rfl⟩ := h₂
    exact ⟨_, K.add_mem ha hc, _, K.add_mem hb hd, by ring⟩
  | neg _ _ h =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact ⟨_, K.neg_mem ha, _, K.neg_mem hb, by ring⟩
  | mul _ _ _ _ h₁ h₂ =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h₁
    obtain ⟨c, hc, d, hd, rfl⟩ := h₂
    exact ⟨_, K.add_mem (K.mul_mem ha hc) (K.mul_mem (K.mul_mem hb hd) hz),
      _, K.add_mem (K.mul_mem ha hd) (K.mul_mem hb hc), by ring⟩
  | inv _ _ h =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    by_cases he : a - b*z = 0
    · rw [← sub_eq_zero.mp he]
      exact basic _ (K.inv_mem (K.add_mem ha ha))
    have hd := K.sub_mem (K.pow_mem ha 2) (K.mul_mem (K.pow_mem hb 2) hz)
    refine ⟨_, K.div_mem ha hd, _, K.div_mem (K.neg_mem hb) hd, ?_⟩
    rw [show a^2 - b^2*z^2 = (a-b*z)*(a+b*z) by ring, div_mul_eq_mul_div, ← add_div,
      neg_mul, ← sub_eq_add_neg, ← one_div (a+b*z)]
    simpa only [mul_one] using (mul_div_mul_left 1 (a+b*z) he).symm

-- Modulo two, n³ + 3n²d = cd³ with c odd forces n and d both even.
private theorem no_rational (c : ℕ) (hc : ¬ Even c) (q : ℚ) :
    (q : ℝ)^3 + 3*(q : ℝ)^2 ≠ c := by
  intro h
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [Rat.cast_def] at h
  field_simp at h
  have e : q.num^3 + 3*q.num^2*(q.den : ℤ) = (c : ℤ)*(q.den : ℤ)^3 := by
    exact_mod_cast (show (q.num : ℝ)^3 + 3*(q.num : ℝ)^2*q.den = c*(q.den : ℝ)^3 by
      linear_combination h)
  have parity := congrArg Even e
  rw [Int.even_add, Int.even_mul, Int.even_mul, Int.even_mul, Int.even_pow, Int.even_pow,
    Int.even_pow, Int.even_natCast, Int.even_natCast] at parity
  have both : Even q.num ∧ Even q.den := by
    have h3 : ¬ Even (3 : ℤ) := by decide
    simp [h3, hc] at parity
    tauto
  have dvd := Nat.dvd_gcd (even_iff_two_dvd.mp (Int.natAbs_even.mpr both.1))
    (even_iff_two_dvd.mp both.2)
  rw [q.reduced.gcd_eq_one] at dvd
  exact (by decide : ¬ 2 ∣ (1 : ℕ)) dvd

theorem no_cubic {K : Subfield ℝ} (hK : Tower K) (c : ℕ) (hc : ¬ Even c) :
    ∀ x ∈ K, x^3 + 3*x^2 ≠ (c : ℝ) := by
  induction hK with
  | base =>
    intro x hx
    obtain ⟨q, rfl⟩ := RingHom.mem_fieldRange.mp hx
    exact no_rational c hc q
  | @step K _ z hz ih =>
    intro x hx h
    by_cases hxK : x ∈ K
    · exact ih x hxK h
    obtain ⟨a, ha, b, hb, rfl⟩ := linear_form hz hx
    let y := b*z
    have hy : y^2 ∈ K := by
      rw [show y^2 = b^2*z^2 by unfold y; ring]
      exact K.mul_mem (K.pow_mem hb 2) hz
    let B := 3*a^2 + 6*a + y^2
    have hB : B ∈ K := K.add_mem (K.add_mem (K.mul_mem (ofNat_mem K 3) (K.pow_mem ha 2))
      (K.mul_mem (ofNat_mem K 6) ha)) hy
    -- B is the coefficient of y in the cubic. If nonzero, solve for y in K.
    have zero : B = 0 := by
      by_contra hn
      apply hxK
      apply K.add_mem ha
      have eq : y = (c - (a^3 + 3*a^2 + (3*a+3)*y^2)) / B := by
        apply (eq_div_iff hn).2
        change (a+y)^3 + 3*(a+y)^2 = c at h
        unfold B
        linear_combination h
      change y ∈ K
      rw [eq]
      exact K.div_mem (K.sub_mem (natCast_mem K c) (K.add_mem
        (K.add_mem (K.pow_mem ha 3) (K.mul_mem (ofNat_mem K 3) (K.pow_mem ha 2)))
        (K.mul_mem (K.add_mem (K.mul_mem (ofNat_mem K 3) ha) (ofNat_mem K 3)) hy))) hB
    -- Both conjugates are roots, so the third root -3-2a lies in K.
    apply ih _ (K.sub_mem (K.neg_mem (ofNat_mem K 3)) (K.mul_mem (ofNat_mem K 2) ha))
    change (a+y)^3 + 3*(a+y)^2 = c at h
    unfold B at zero
    linear_combination h - (3*a + y + 3)*zero

end ThreeBody.SquareRoots

namespace ThreeBody.Parabolic
open SquareRoots Circular

/-- At every odd natural time, even allowing arbitrary finite nests of
real square roots does not suffice to give the exact side or its square. -/
theorem odd_time {m : Body → ℝ} (hm : ∀ i, 0 < m i) (hM : totalMass m = 2)
    (n : ℕ) (hn : Odd n) :
    ¬ Constructible (side m n) ∧ ¬ Constructible (side m n ^ 2) := by
  have hc : ¬ Even (4 + 9*n^2) := Nat.not_even_iff_odd.mpr
    ((by decide : Even 4).add_odd ((by decide : Odd 9).mul hn.pow))
  have h : ¬ Constructible (side m n) := by
    rintro ⟨K, hK, hx⟩
    apply no_cubic hK _ hc _ hx
    have e := radial_side hm n
    rw [hM, radial] at e
    push_cast
    linear_combination e / 2
  refine ⟨h, ?_⟩
  rintro ⟨K, hK, hx⟩
  exact h ⟨_, hK.step _ hx, Subfield.subset_closure (Set.mem_insert _ _)⟩

def thirds : Body → ℝ := fun _ => 2/3

theorem thirds_mass : totalMass thirds = 2 := by norm_num [totalMass, thirds]

-- No hidden input of cubic degree: the entire initial state lives in ℚ(√3).
theorem thirds_inputs :
    ∃ K, Tower K ∧ (∀ i, thirds i ∈ K) ∧
      ∀ i k, position thirds 0 i k ∈ K ∧ velocity thirds 0 i k ∈ K := by
  let K := adjoin (Rat.castHom ℝ).fieldRange (Real.sqrt 3)
  have hr : Real.sqrt 3 ∈ K := Subfield.subset_closure (Set.mem_insert _ _)
  have hm (i : Body) : thirds i ∈ K := K.div_mem (ofNat_mem K 2) (ofNat_mem K 3)
  have ht : Tower K := Tower.base.step _ (by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    exact ofNat_mem _ 3)
  refine ⟨K, ht, hm, ?_⟩
  have center_mem (u : Body → ℝ) (hu : ∀ i, u i ∈ K) (i : Body) : center thirds u i ∈ K := by
    unfold center
    rw [thirds_mass]
    exact K.sub_mem (hu i) (K.div_mem (K.sum_mem fun j _ => K.mul_mem (hm j) (hu j))
      (ofNat_mem K 2))
  have hx := center_mem X (by
    intro i
    fin_cases i <;> simp [X])
  have hy := center_mem Y (by
    intro i
    fin_cases i <;> simp [Y, hr, K.div_mem])
  have hs : scale thirds = 1 := by norm_num [scale, thirds_mass]
  have h0 : anomaly thirds 0 = 0 := cubic_mono.injective (by rw [barker]; simp [cubic])
  intro i k
  have ha : a thirds i k ∈ K := by fin_cases k <;> simp [a, hx, hy]
  have hb : b thirds i k ∈ K := by fin_cases k <;> simp [b, hx, hy]
  simpa [position, velocity, h0, side, hs] using
    And.intro ha (K.mul_mem (ofNat_mem K 2) hb)

/-- One explicitly constructible launch with infinitely many excluded times. -/
theorem thirds_obstruction :
    Solves thirds Set.univ (position thirds) (velocity thirds) ∧
    ∀ n : ℕ, Odd n → ∀ i j : Body, i ≠ j →
      ¬ Constructible (separation (position thirds n i) (position thirds n j)) := by
  have hm (i : Body) : 0 < thirds i := by norm_num [thirds]
  refine ⟨solves hm, fun n hn i j hij => ?_⟩
  rw [edge _ _ hij]
  exact (odd_time hm thirds_mass n hn).1

end ThreeBody.Parabolic
