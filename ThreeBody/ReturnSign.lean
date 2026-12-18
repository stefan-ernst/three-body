module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-95 / R18-sign. Two finite shooting graphs, compared through
their common letters. The section estimates are hypotheses here. -/
@[expose] public section
noncomputable section
namespace ThreeBody.ReturnSign
open Set

/-- Both speed graphs are close to the same decreasing parabolic
threshold at the ends. Reflecting the phase pairs two equal speeds. -/
theorem match_speed {r ε : ℝ} {p f g : ℝ → ℝ} (hr : 0 ≤ r)
    (hf : ContinuousOn f (Icc (-r) r)) (hg : ContinuousOn g (Icc (-r) r))
    (left : |f (-r) - p (-r)| ≤ ε ∧ |g (-r) - p (-r)| ≤ ε)
    (right : |f r - p r| ≤ ε ∧ |g r - p r| ≤ ε)
    (drop : 2 * ε < p (-r) - p r) :
    ∃ φ ∈ Icc (-r) r, f φ = g (-φ) := by
  have ct : ContinuousOn (fun x => f x - g (-x)) (Icc (-r) r) := by
    refine hf.sub (hg.comp continuousOn_id.neg ?_)
    intro x hx
    exact ⟨neg_le_neg hx.2, neg_le.mp hx.1⟩
  simp only [abs_le] at left right
  obtain ⟨φ, hφ, eq⟩ := intermediate_value_Icc' (neg_le_self hr) ct
    (show (0 : ℝ) ∈ Icc (f r - g (-r)) (f (-r) - g (- -r)) by
      rw [neg_neg]
      constructor <;> linarith)
  exact ⟨φ, hφ, sub_eq_zero.mp eq⟩

/-- `d` is the site gap, `x` the next incoming phase gap. The local
inverse bounds `d` by its neighbours. The outgoing cross derivative
controls `x` from below; the incoming chart recovers the rest of `d`.
At launch `i-1=0` allows the upper estimate with a redundant term. -/
theorem attenuation {n : ℕ} {a q : ℝ} {d x : ℕ → ℝ}
    (ha : 0 ≤ a) (small : a ≤ 1/2) (hq : 0 ≤ q) (cap : q ≤ 1)
    (pos : ∀ i ≤ n, 0 ≤ d i)
    (localBound : ∀ i < n, d i ≤ a * (d (i-1) + d (i+1)))
    (outgoing : ∀ i < n, q * x (i+1) ≤ d i)
    (incoming : ∀ i < n, d (i+1) ≤ x (i+1) + a * d i) :
    (q/2)^n * d n ≤ d 0 ∧ d 0 ≤ (2*a)^n * d n := by
  have up (i : ℕ) (hi : i < n) : d i ≤ 2*a * d (i+1) := by
    have prev : d (i-1) ≤ d i := by
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
        have lt := Nat.lt_of_succ_lt hi
        have b := (localBound i lt).trans (mul_le_mul_of_nonneg_left
          (add_le_add_left (ih lt) _) ha)
        have c := mul_le_mul_of_nonneg_right small (add_nonneg
          (pos i lt.le) (pos (i+1) hi.le))
        change d i ≤ d (i+1)
        linarith
    have b := (localBound i hi).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left prev _) ha)
    linarith [mul_le_mul_of_nonneg_right small (pos i hi.le)]
  have down (i : ℕ) (hi : i < n) : q/2 * d (i+1) ≤ d i := by
    have b := mul_le_mul_of_nonneg_left (incoming i hi) hq
    have c := mul_le_mul_of_nonneg_right cap (mul_nonneg ha (pos i hi.le))
    linarith [outgoing i hi, pos i hi.le, mul_le_mul_of_nonneg_right small (pos i hi.le)]
  suffices ∀ i ≤ n, (q/2)^i * d i ≤ d 0 ∧ d 0 ≤ (2*a)^i * d i from this n le_rfl
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨lo, high⟩ := ih (Nat.le_of_succ_le hi)
    rw [pow_succ, pow_succ, mul_assoc, mul_assoc]
    exact ⟨(mul_le_mul_of_nonneg_left (down i hi) (by positivity)).trans lo,
      high.trans (mul_le_mul_of_nonneg_left (up i hi) (by positivity))⟩

/-- Cartesian data: base positions ±(r,0,0), speeds ±(s,t,0);
outer position (0,0,z), speed (k,0,p). -/
structure Launch where
  r : ℚ
  z : ℚ
  t : ℚ
  k : ℚ
  p : ℚ
  s : ℚ

def flip (a : Launch) : Launch := { a with s := -a.s }

def view (a : Launch) := (a.r, a.z, a.t, a.k, a.p, a.s^2)

theorem same (a : Launch) : view (flip a) = view a := by simp [view, flip]

/-- A sign suffices even when the radial velocity is zero. -/
theorem resolve {a b : Launch} (e : view a = view b) (sign : 0 ≤ a.s ↔ 0 ≤ b.s) :
    a = b := by
  cases a
  obtain ⟨r,z,t,k,p,s⟩ := b
  simp only [view, Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl,rfl,rfl,h⟩ := e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · rw [h]
  · simp only at sign
    rw [h] at sign ⊢
    congr 1
    rcases le_total 0 s with h' | h'
    · linarith [sign.mpr h']
    · linarith [sign.mp (neg_nonneg.mpr h')]

def Window (τ : ℝ) (w : ℝ × ℝ) : Prop :=
  0 < w.1 ∧ w.1 ≤ τ ∧ τ < w.2 ∧ w.2 ≤ 2*w.1

/-- A common report on an interval containing both phases must fail
on at least one input. This also applies to a partial rule when it
returns a window on this observation. -/
theorem incompatible {a : Launch} {τ σ : ℝ} (gap : 2*τ ≤ σ)
    (answer : (ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) → ℝ × ℝ) :
    ¬ (Window τ (answer (view a)) ∧ Window σ (answer (view (flip a)))) := by
  rw [same]
  rintro ⟨⟨_,lo,_,ratio⟩,⟨_,_,hi,_⟩⟩
  linarith

/-- A late inside reading and an earlier linear escape tail also
separate any two diameter predictions made at that same date. -/
theorem endpoint {U t v R A B ε y : ℝ}
    (early : R + v * (t-U) ≤ A) (late : B ≤ R)
    (first : |A - y| ≤ ε) (second : |B - y| ≤ ε) :
    v * (t-U) ≤ 2*ε := by
  linarith [(abs_le.mp first).2, (abs_le.mp second).1]

end ThreeBody.ReturnSign
