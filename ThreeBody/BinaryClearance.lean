module

public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-148. A signed continuous-time encounter estimate from one-time
volume and a speed bound. The same proof works for the regularized
amplitude (d = 1) and the physical gap to power 3/2 (d = 3).
Clock and momentum readout are separate from exclusion of old contacts. -/
@[expose] public section
noncomputable section
namespace ThreeBody.BinaryClearance
open MeasureTheory Filter Set

/-- TB-198. With `x=1/β`, `a=A/d`, `c=d C`, `e=d² E`, the apparent
pole in the quadratic action coefficient cancels *before* taking a
limit. The denominator after cancellation is `8 a c`. -/
theorem removePole (d x : ℝ) :
    let a := 4 + 2*d*x
    let c := d^2*a + 10*(1-d^2)*(1+d*x)
    let D := -(1+d*x)*(2-d*x)
    let e := D*d^2 + 5*((1-d^2)*(3+3*d*x+d^2*x^2)+4*d^2*(1+d*x))
    D*(3*c^2 + a*c*d^2) + e*(3*d^2*a^2 + a*c) =
      d^2*(c*(48+50*x^2+88*d*x+40*d*x^3-2*d^2*x^2-32*d^3*x^3) +
        D*a*c + 3*e*a^2) := by
  dsimp
  ring

/-- The regular-side quotient at zero agrees with the three quartic
oscillator averages on the signed cylinder. -/
theorem quartic (x : ℝ) :
    (10*(48+50*x^2)-2*4*10+3*15*4^2)/(8*4*10) =
      x^2/4*(15/4) + 5/3*(3/5) + 5*(1+x^2/4)*(1/2) := by ring

/-- Hessian determinant after removing the positive `β⁻⁶` factor.
The passage to canonical actions is a separate analytic argument. -/
theorem torsion {x : ℝ} (hx : x^2 ≤ 1) :
    let q := 7/2 + 25*x^2/16
    2*q*(20*x^2-2) - 1125*x^2/2 =
      -(56+1715*x^2-250*x^4)/4 ∧ -(56+1715*x^2-250*x^4)/4 < 0 := by
  refine ⟨by ring, ?_⟩
  nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
  {u : X → ℝ → ℝ} {L C : ℝ}

/-- A signed grid including both ends. The mesh is only used in the
measure argument; it need not be traversed by the predictor. -/
theorem sample (N d : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht : |t| ≤ N) :
    ∃ i ∈ Finset.range (2*N^(d+1)+1), |i/(N:ℝ)^d - N - t| ≤ 1/(N:ℝ)^d := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h : 0 < (N:ℝ)^d := by positivity
  let a := (t + N) * (N:ℝ)^d
  have ha : 0 ≤ a := mul_nonneg (by linarith [(abs_le.mp ht).1]) h.le
  have size : a ≤ ((2*N^(d+1) : ℕ) : ℝ) := by
    push_cast
    rw [pow_succ]
    unfold a
    nlinarith [mul_le_mul_of_nonneg_right (abs_le.mp ht).2 h.le]
  refine ⟨⌊a⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le
    (by exact_mod_cast (Nat.floor_le ha).trans size)), ?_⟩
  rw [sub_sub, div_sub' h.ne', abs_div, abs_of_pos h]
  apply div_le_div_of_nonneg_right _ h.le
  rw [abs_le]
  have hi := Nat.lt_floor_add_one a
  have lo := Nat.floor_le ha
  unfold a at *
  constructor <;> linarith

/-- Near misses at *any* real time cost at most `3C/N`. No independence
or measurable disintegration across different invariant tori. -/
theorem hit (N d : ℕ) (hN : 1 ≤ N) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (speed : ∀ x ∈ S, ∀ s t, |u x s - u x t| ≤ L * |s-t|)
    (vol : ∀ t, μ {x ∈ S | u x t ≤ (L+1)/(N:ℝ)^d} ≤ ENNReal.ofReal (C/(N:ℝ)^(d+2))) :
    μ {x ∈ S | ∃ t : ℝ, |t| ≤ N ∧ u x t < 1/(N:ℝ)^d} ≤ ENNReal.ofReal (3*C/N) := by
  let D := Finset.range (2*N^(d+1)+1)
  let A := fun i : ℕ => {x ∈ S | u x (i/(N:ℝ)^d - N) ≤ (L+1)/(N:ℝ)^d}
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have sub : {x ∈ S | ∃ t : ℝ, |t| ≤ N ∧ u x t < 1/(N:ℝ)^d} ⊆ ⋃ i ∈ D, A i := by
    rintro x ⟨hx,t,ht,small⟩
    obtain ⟨i,hi,dist⟩ := sample N d hN ht
    refine mem_iUnion₂.mpr ⟨i,hi,hx,?_⟩
    have le := (le_abs_self _).trans ((speed x hx _ t).trans
      (mul_le_mul_of_nonneg_left dist hL))
    rw [← mul_div_assoc, mul_one] at le
    rw [add_div]
    linarith
  refine (measure_mono sub).trans ((measure_biUnion_finset_le D A).trans ?_)
  apply (Finset.sum_le_sum (s := D) (fun i _ => vol (i/(N:ℝ)^d - N))).trans
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have card : (D.card:ℝ) ≤ 3*(N:ℝ)^(d+1) := by
    simp only [D, Finset.card_range]
    push_cast
    linarith [one_le_pow₀ hn (n := d+1)]
  calc
    _ ≤ 3*(N:ℝ)^(d+1) * (C/(N:ℝ)^(d+2)) := by gcongr
    _ = _ := by rw [pow_succ _ (d+1)]; field_simp

/-- A single onset works on a set of positive measure, and almost
every point has some onset. -/
theorem clearance (d : ℕ) (hL : 0 ≤ L) (hC : 0 ≤ C) (pos : 0 < μ S)
    (speed : ∀ x ∈ S, ∀ s t, |u x s - u x t| ≤ L * |s-t|)
    (vol : ∀ n : ℕ, ∀ t, μ {x ∈ S | u x t ≤ (L+1)/((2:ℝ)^n)^d} ≤
      ENNReal.ofReal (C/((2:ℝ)^n)^(d+2))) :
    (∀ᵐ x ∂μ, x ∈ S → ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ 2^n → 1/((2:ℝ)^n)^d ≤ u x t) ∧
    ∃ k : ℕ, 0 < μ {x ∈ S | ∀ n ≥ k, ∀ t : ℝ, |t| ≤ 2^n → 1/((2:ℝ)^n)^d ≤ u x t} := by
  let B := fun n : ℕ => {x ∈ S | ∃ t : ℝ, |t| ≤ 2^n ∧ u x t < 1/((2:ℝ)^n)^d}
  have hs : (∑' n, μ (B n)) ≠ ⊤ := by
    let f := fun n : ℕ => 3*C * ((1:ℝ)/2)^n
    have finite : (∑' n, ENNReal.ofReal (f n)) ≠ ⊤ := by
      have sum : Summable f :=
        (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by unfold f; positivity) sum]
      exact ENNReal.ofReal_ne_top
    refine ne_top_of_le_ne_top finite (tsum_le_tsum fun n => ?_)
    have h := hit (μ := μ) (2^n) d (one_le_pow₀ (by decide)) hL hC speed
      (by push_cast; exact vol n)
    push_cast at h
    simpa [B, f, div_pow, div_eq_mul_inv] using h
  have ae : ∀ᵐ x ∂μ, x ∈ S → ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
      |t| ≤ 2^n → 1/((2:ℝ)^n)^d ≤ u x t := by
    filter_upwards [ae_eventually_notMem hs] with x hx hS
    filter_upwards [hx] with n hn t ht
    exact le_of_not_gt fun bad => hn ⟨hS,t,ht,bad⟩
  refine ⟨ae, ?_⟩
  by_contra! bad
  apply pos.ne'
  refine nonpos_iff_eq_zero.mp (le_trans ?_
    (measure_iUnion_null fun i => nonpos_iff_eq_zero.mp (bad i)).le)
  apply measure_mono_ae
  filter_upwards [ae] with x hx h
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hx h)
  exact mem_iUnion.mpr ⟨k,h,hk⟩

/-- `a` is the square root of physical separation, `clock` elapsed
physical time from signed regularized time. A single loss of `k` bits
of amplitude works for both clocks on every dyadic horizon. -/
theorem both (a clock : X → ℝ → ℝ) (b : ℕ) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (pos : 0 < μ S)
    (speed : ∀ x ∈ S, ∀ s t, |a x s ^ 3 - a x t ^ 3| ≤ L * |s-t|)
    (vol : ∀ n : ℕ, ∀ t, μ {x ∈ S | a x t ^ 3 ≤ (L+1)/((2:ℝ)^n)^3} ≤
      ENNReal.ofReal (C/((2:ℝ)^n)^5))
    (upper : ∀ x ∈ S, ∀ s, |clock x s| ≤ 2^b * |s|) :
    ∃ k : ℕ, 0 < μ {x ∈ S | ∀ m : ℕ, ∀ t : ℝ, |t| ≤ 2^m →
      1/((2:ℝ)^(k+m))^2 ≤ a x t ^ 2 ∧
      1/((2:ℝ)^(k+m))^2 ≤ a x (clock x t) ^ 2} := by
  obtain ⟨j,hj⟩ := (clearance (u := fun x t => a x t ^ 3) 3 hL hC pos speed vol).2
  refine ⟨j+b, lt_of_lt_of_le hj (measure_mono ?_)⟩
  rintro x ⟨hx,h⟩
  refine ⟨hx, fun m t ht => ?_⟩
  have lower : ∀ s : ℝ, |s| ≤ 2^(j+b+m) → 1/((2:ℝ)^(j+b+m))^2 ≤ a x s ^ 2 := by
    intro s hs
    have cube := h (j+b+m) (by omega) s hs
    have bound : 1/(2:ℝ)^(j+b+m) ≤ a x s := by
      by_contra! bad
      have lt := (show Odd 3 by decide).strictMono_pow bad
      simp only [div_pow,one_pow] at lt
      exact (not_lt.mpr cube) lt
    simpa only [div_pow,one_pow] using pow_le_pow_left₀ (by positivity) bound 2
  refine ⟨lower t (ht.trans (pow_le_pow_right₀ (by norm_num) (by omega))),
    lower _ ((upper x hx t).trans ?_)⟩
  rw [pow_add _ (j+b)]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) ht (abs_nonneg _) (by positivity)

/-- Two interior probes avoid any need to decide exact equality of
the target and a real clock value. -/
theorem probe {clock gap : ℝ → ℝ} {s t δ e a b : ℝ}
    (st : s < t) (diff : ∀ x ∈ Icc s t, HasDerivAt clock (gap x) x)
    (floor : ∀ x ∈ Icc s t, δ ≤ gap x)
    (left : |a - clock s| ≤ e) (right : |b - clock t| ≤ e)
    (room : 4*e < δ*(t-s)) (T : ℝ) :
    a + e < T ∨ T < b - e := by
  obtain ⟨x,hx,slope⟩ := exists_hasDerivAt_eq_slope clock gap st
    (fun x hx => (diff x hx).continuousAt.continuousWithinAt)
    (fun x hx => diff x (Ioo_subset_Icc_self hx))
  have le := floor x (Ioo_subset_Icc_self hx)
  rw [slope] at le
  have sep := (le_div_iff₀ (sub_pos.mpr st)).mp le
  by_cases h : a + e < T
  · exact Or.inl h
  exact Or.inr (by linarith [(abs_le.mp left).2,(abs_le.mp right).1])

/-- Division at the selected date only. `a` is one regularized
numerator, `r` the true gap, `b,q` their approximations. -/
theorem velocity {a b r q δ e M : ℝ} (hd : 0 < δ) (hr : δ ≤ r) (he : e ≤ δ/2)
    (ha : |a| ≤ M) (num : |b-a| ≤ e) (den : |q-r| ≤ e) :
    0 < q ∧ |b/q - a/r| ≤ 2*e/δ + 2*M*e/δ^2 := by
  have hq : δ/2 ≤ q := by linarith [(abs_le.mp den).1]
  have h : 0 < q := by linarith
  have rpos := hd.trans_le hr
  have he' := (abs_nonneg _).trans num
  have hm := (abs_nonneg _).trans ha
  refine ⟨h, ?_⟩
  rw [show b/q - a/r = (b-a)/q + a*(r-q)/(r*q) by field_simp; ring]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_div,abs_mul,abs_mul,abs_sub_comm r q,abs_of_pos h,abs_of_pos rpos]
  calc
    _ ≤ e/(δ/2) + M*e/(δ*(δ/2)) := by gcongr
    _ = _ := by field_simp

end ThreeBody.BinaryClearance
