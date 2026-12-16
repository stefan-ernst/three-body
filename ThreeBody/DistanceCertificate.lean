module

public import ThreeBody.Parabolic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A certificate for one physical-time query on the parabolic launch.
The search is external. Only integer comparisons enter the certificate. -/
@[expose] public section
namespace ThreeBody.Parabolic

noncomputable def radial (x : ℝ) := 2 * x * (x + 3)^2

theorem radial_strict : StrictMonoOn radial (Set.Ici 0) := by
  intro x hx y hy h
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  exact mul_lt_mul_of_nonneg_of_pos (mul_lt_mul_of_pos_left h (by norm_num : (0 : ℝ) < 2))
    (pow_le_pow_left₀ (by positivity) (add_le_add_left h.le 3) 2) (by positivity) (by positivity)

theorem radial_side {m : Body → ℝ} (hm : ∀ i, 0 < m i) (t : ℝ) :
    radial (side m t - 1) = 9 * totalMass m * t^2 := by
  calc
    _ = 18 * cubic (anomaly m t)^2 := by unfold radial side cubic; ring
    _ = _ := by rw [barker, mass_eq hm]; ring

theorem side_unique {m : Body → ℝ} (hm : ∀ i, 0 < m i) (t r : ℝ) (hr : 1 ≤ r) :
    radial (r - 1) = 9 * totalMass m * t^2 ↔ r = side m t := by
  rw [← radial_side hm t, radial_strict.injOn.eq_iff (show r - 1 ∈ Set.Ici 0 from sub_nonneg.mpr hr)
    (show side m t - 1 ∈ Set.Ici 0 by simp [side, sq_nonneg]), sub_left_inj]

/- Masses a/d, b/d, c/d and signed observation time t/e.
The family fixes the orientation and the initial velocity field. -/
structure Query where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  t : ℤ
  e : ℕ
  p : ℕ

namespace Query
variable (q : Query)

def scaleDen : ℕ := 2^q.p

def lhs (k : ℕ) : ℕ := 2 * q.d * q.e^2 * k * (k + 3 * q.scaleDen)^2
def target : ℕ := 9 * (q.a + q.b + q.c) * q.t.natAbs^2
def rhs : ℕ := q.target * q.scaleDen^3

def valid : Bool := decide (0 < q.a ∧ 0 < q.b ∧ 0 < q.c ∧ 0 < q.d ∧ 0 < q.e)

/-- `k` is the lower dyadic numerator for the offset `r - 1`. -/
def check (k : ℕ) : Bool :=
  q.valid && decide (q.lhs k ≤ q.rhs ∧ q.rhs < q.lhs (k+1))

/-- Test the remaining bits from most to least significant. One comparison
per bit, with structural recursion on the number of bits left. -/
def search (q : Query) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | n+1, lo =>
    let mid := lo + 2^n
    q.search n (if q.lhs mid ≤ q.rhs then mid else lo)

def steps : ℕ := q.rhs.log2 / 3 + 1
def answer : ℕ := q.search q.steps 0

theorem steps_le : q.steps ≤ q.p + q.target.log2 / 3 + 1 := by
  have hu : q.rhs < 2^(q.target.log2 + 1 + q.p * 3) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (by positivity : 0 < ((2 : ℕ)^q.p)^3)
  unfold steps
  by_cases h : q.rhs = 0
  · rw [h, Nat.log2_zero]; omega
  · have := (Nat.log2_lt h).mpr hu
    omega

theorem initial_upper (hv : q.valid = true) : q.rhs < q.lhs (2^q.steps) := by
  rw [valid, decide_eq_true_eq] at hv
  obtain ⟨_, _, _, hd, he⟩ := hv
  let u := 2^q.steps
  calc
    q.rhs < 2^(q.rhs.log2 + 1) := Nat.lt_log2_self
    _ ≤ 2^(q.steps * 3) := Nat.pow_le_pow_right (by decide) (by unfold steps; omega)
    _ = u * u^2 := by rw [pow_mul]; exact pow_succ' u 2
    _ ≤ q.lhs u := Nat.mul_le_mul (Nat.le_mul_of_pos_left u (by positivity))
      (Nat.pow_le_pow_left (Nat.le_add_right u _) 2)

theorem search_spec (n lo : ℕ) (hl : q.lhs lo ≤ q.rhs) (hu : q.rhs < q.lhs (lo + 2^n)) :
    q.lhs (q.search n lo) ≤ q.rhs ∧ q.rhs < q.lhs (q.search n lo + 1) := by
  induction n generalizing lo with
  | zero => simpa only [search, pow_zero] using And.intro hl hu
  | succ n ih =>
    rw [search]
    split
    · apply ih _ ‹_›
      rw [pow_succ] at hu
      rwa [show lo + 2^n + 2^n = lo + 2^n * 2 by omega]
    · exact ih _ hl (lt_of_not_ge ‹_›)

theorem answer_checked (hv : q.valid = true) : q.check q.answer = true := by
  rw [check, hv, Bool.true_and, decide_eq_true_eq]
  exact q.search_spec q.steps 0 (by simp [lhs]) (by simpa only [zero_add] using q.initial_upper hv)

theorem answer_eq (k : ℕ) (h : q.check k = true) : q.answer = k := by
  have mono : Monotone q.lhs := by
    intro i j hij
    unfold lhs
    gcongr
  rw [check, Bool.and_eq_true, decide_eq_true_eq] at h
  have ha := q.answer_checked h.1
  rw [check, Bool.and_eq_true, decide_eq_true_eq] at ha
  apply le_antisymm
  · exact Nat.le_of_not_gt fun hlt => h.2.2.not_ge ((mono hlt).trans ha.2.1)
  · exact Nat.le_of_not_gt fun hlt => ha.2.2.not_ge ((mono hlt).trans h.2.1)

noncomputable section

def masses : Body → ℝ := ![(q.a : ℝ) / q.d, (q.b : ℝ) / q.d, (q.c : ℝ) / q.d]
def time : ℝ := (q.t : ℝ) / q.e
def endpoint (k : ℕ) : ℝ := 1 + (k : ℝ) / q.scaleDen

def DistanceIn (lo hi : ℝ) : Prop :=
  Solves q.masses Set.univ (position q.masses) (velocity q.masses) ∧
  (∀ i j : Body, i ≠ j →
    separation (position q.masses q.time i) (position q.masses q.time j) ∈
      Set.Ico lo hi) ∧
  hi - lo = (2^q.p : ℝ)⁻¹

def Encloses (k : ℕ) : Prop := q.DistanceIn (q.endpoint k) (q.endpoint (k+1))

private theorem below_iff (hm : ∀ i, 0 < q.masses i) (hd : 0 < q.d) (he : 0 < q.e) (k : ℕ) :
    q.lhs k ≤ q.rhs ↔ q.endpoint k ≤ side q.masses q.time := by
  have hQ : (0 : ℝ) < q.scaleDen := by unfold scaleDen; positivity
  have hl : q.endpoint k - 1 ∈ Set.Ici 0 := by
    simp only [endpoint, Set.mem_Ici]
    exact sub_nonneg.mpr (le_add_of_nonneg_right (by positivity))
  have hr : side q.masses q.time - 1 ∈ Set.Ici 0 := by simp [side, sq_nonneg]
  rw [← sub_le_sub_iff_right (1 : ℝ), ← radial_strict.le_iff_le hl hr, radial_side hm,
    ← Nat.cast_le (α := ℝ)]
  simp [lhs, rhs, target, radial, endpoint, time, totalMass, masses]
  field_simp

/-- Kernel-checkable soundness, independent of how Go found the bracket. -/
theorem certified (k : ℕ) (h : q.check k = true) : q.Encloses k := by
  rw [check, valid, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨⟨ha, hb, hc, hd, he⟩, hl, hu⟩ := h
  have hm (i : Body) : 0 < q.masses i := by
    fin_cases i <;> simp [masses] <;> positivity
  refine ⟨solves hm, fun i j hij => ?_, ?_⟩
  · rw [edge _ _ hij]
    exact ⟨(q.below_iff hm hd he k).mp hl,
      lt_of_not_ge (fun hle => hu.not_ge ((q.below_iff hm hd he (k+1)).mpr hle))⟩
  · simp [endpoint, scaleDen]
    ring

theorem answer_correct (hv : q.valid = true) : q.Encloses q.answer :=
  q.certified _ (q.answer_checked hv)

/-- Check the displayed numerators and denominator too, not just the offset. -/
theorem verify (k lo hi den : ℕ)
    (h : q.check k = true ∧ den = q.scaleDen ∧ lo = den + k ∧ hi = lo + 1) :
    q.DistanceIn ((lo : ℝ) / den) ((hi : ℝ) / den) ∧ q.answer = k := by
  obtain ⟨hc, rfl, rfl, rfl⟩ := h
  have hd : (q.scaleDen : ℝ) ≠ 0 := by unfold scaleDen; positivity
  have eq (n : ℕ) : ((q.scaleDen + n : ℕ) : ℝ) / q.scaleDen = q.endpoint n := by
    rw [Nat.cast_add, add_div, div_self hd, endpoint]
  rw [Nat.add_assoc, eq, eq]
  exact ⟨q.certified k hc, q.answer_eq k hc⟩

end
end Query
end ThreeBody.Parabolic
