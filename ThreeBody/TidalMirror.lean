module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-! TB-179. Reversing frames, the logarithmic jump of a reflected
pair of distinct real lines, and its power sum on the spin interval.
The existence and boundary values of the sections are paper inputs. -/
@[expose] public noncomputable section
namespace ThreeBody.TidalMirror
open MeasureTheory Set
open scoped ComplexConjugate

/-- Unnormalized averaging frame. `h` goes from `x` to `-x`, `g`
goes back, `k` goes from `-x-ζ` to `x+ζ`. The one-step defect
contains only the forward and reflected inverse defects. -/
theorem frame {R : Type*} [Ring R] (s h g k a b r t : R)
    (ss : s*s = 1) (hg : h*g = 1) (rev : a*g = k*b) (rot : s*r = t*s) :
    h*(1+g*s) = (1+h*s)*s ∧
    a*(1+g*s) - (1+k*s)*r = a-r + k*(b-t)*s := by
  constructor
  · rw [mul_add, add_mul, ← mul_assoc, hg, mul_assoc h, ss]
    simp [add_comm]
  · rw [mul_add, add_mul, ← mul_assoc a, rev, mul_assoc k s, rot]
    noncomm_ring

/-- In the disk coordinate real projective lines have unit modulus.
The two reflecting axes are excluded by distinctness. -/
theorem cayley {w : ℂ} (line : ‖w‖ = 1) (apart : conj w ≠ w) :
    ((1+w)/(1-w)).re = 0 ∧ ((1+w)/(1-w)).im ≠ 0 := by
  have hn : w.im ≠ 0 := mt Complex.conj_eq_iff_im.mpr apart
  have hp : 0 < Complex.normSq (1-w) := by
    apply Complex.normSq_pos.mpr
    intro h
    exact hn (by rw [← sub_eq_zero.mp h, Complex.one_im])
  have h := Complex.normSq_eq_norm_sq w
  rw [line, Complex.normSq_apply, one_pow] at h
  simp only [Complex.div_re, Complex.div_im, Complex.add_re, Complex.sub_re,
    Complex.add_im, Complex.sub_im, Complex.one_im, Complex.one_re]
  rw [← add_div, ← sub_div]
  constructor
  · rw [show (1+w.re)*(1-w.re)+(0+w.im)*(0-w.im) = 0 by nlinarith, zero_div]
  · apply div_ne_zero _ hp.ne'
    convert mul_ne_zero (two_ne_zero : (2:ℝ) ≠ 0) hn using 1
    ring

/-- Jump divided by `πi`, lower boundary minus upper boundary. -/
def jump (w : ℂ) : ℂ :=
  (Complex.log ((1+conj w)/(1-conj w)) - Complex.log ((1+w)/(1-w))) /
    (Real.pi * Complex.I)

theorem sign {w : ℂ} (line : ‖w‖ = 1) (apart : conj w ≠ w) :
    jump w = 1 ∨ jump w = -1 := by
  obtain ⟨hr,hi⟩ := cayley line apart
  set v := (1+w)/(1-w)
  have arg : v.arg = Real.pi/2 ∨ v.arg = -(Real.pi/2) := by
    rcases hi.lt_or_gt with h | h
    · exact Or.inr (Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨hr,h⟩)
    · exact Or.inl (Complex.arg_eq_pi_div_two_iff.mpr ⟨hr,h⟩)
  have ne : v.arg ≠ Real.pi := by rcases arg with h | h <;> linarith [Real.pi_pos]
  have pp : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  unfold jump
  rw [show (1+conj w)/(1-conj w) = conj v by simp [v], Complex.log_conj v ne]
  change (conj (Complex.log v) - Complex.log v) / _ = 1 ∨
    (conj (Complex.log v) - Complex.log v) / _ = -1
  rw [← neg_sub, Complex.sub_conj, Complex.log_im, div_eq_iff pp, div_eq_iff pp]
  rcases arg with h | h
  · right; rw [h]; push_cast; ring
  · left; rw [h]; push_cast; ring

/-- At `x=δ/2`, `v` is the lifted unstable line angle in half-turns
and `k` pairs its degree with `δ`. The strip integer `j` is common
to all four fixed phases by transversality of the reflected lines. -/
theorem parity {v : ℝ} {j k : ℤ} (lo : j < 2*v-k) (hi : 2*v-k < j+1) :
    0 < (-1:ℝ)^j * (-1:ℝ)^k * Real.sin (2*v*Real.pi) := by
  let t := (2*v-k-j)*Real.pi
  have pos : 0 < t := mul_pos (by linarith) Real.pi_pos
  have lt : t < Real.pi := mul_lt_of_lt_one_left Real.pi_pos (by linarith)
  rw [← zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0),
    show 2*v*Real.pi = t + ((j+k:ℤ):ℝ)*Real.pi by unfold t; push_cast; ring,
    Real.sin_add_int_mul_pi, ← mul_assoc, ← sq]
  exact mul_pos (sq_pos_of_ne_zero (zpow_ne_zero _ (by norm_num)))
    (Real.sin_pos_of_pos_of_lt_pi pos lt)

/-- Parseval on the actual interval, with Lebesgue length (not
probability). No sign assumption relating different gaps. -/
theorem width {G : Set ℝ} (hg : MeasurableSet G) (sub : G ⊆ Ioc (-1) 1)
    (w : ℝ → ℂ) (line : ∀ x ∈ G, ‖w x‖ = 1) (apart : ∀ x ∈ G, conj (w x) ≠ w x)
    (mem : MemLp (G.indicator (jump ∘ w)) 2 (volume.restrict (Ioc (-1) 1))) :
    HasSum (fun n : ℤ =>
      2 * ‖fourierCoeffOn (by norm_num : (-1:ℝ) < 1) (G.indicator (jump ∘ w)) n‖^2)
      (volume.real G) := by
  have sq : (fun x => ‖G.indicator (jump ∘ w) x‖^2) = G.indicator (1 : ℝ → ℝ) := by
    funext x
    by_cases hx : x ∈ G
    · rcases sign (line x hx) (apart x hx) with h | h <;> simp [hx,h]
    · simp [hx]
  have h := (hasSum_sq_fourierCoeffOn (by norm_num : (-1:ℝ) < 1) mem).mul_left 2
  rw [intervalIntegral.integral_of_le (by norm_num), sq, integral_indicator_one hg,
    Measure.real_def, Measure.restrict_apply hg, inter_eq_self_of_subset_left sub,
    smul_eq_mul] at h
  convert h using 1
  rw [Measure.real_def]
  ring

/-- `c = a + b` splits the signed indicator into retained and
discarded gap labels. Keep finitely many spin harmonics `S`. -/
theorem truncation (a b c : ℤ → ℂ) (S : Finset ℤ) {L τ B : ℝ}
    (split : ∀ n, c n = a n + b n)
    (full : HasSum (fun n => 2 * ‖c n‖^2) L)
    (rare : HasSum (fun n => 2 * ‖b n‖^2) τ)
    (low : Summable (fun n => ‖a n‖^2))
    (tail : (∑' n : {i // i ∉ S}, ‖a n‖^2) ≤ B) :
    let p := ∑ n ∈ S, 2 * ‖c n‖^2
    p ≤ L ∧ L ≤ p + 4*B + 2*τ := by
  have eq := full.summable.sum_add_tsum_compl (s := S)
  rw [full.tsum_eq] at eq
  have eq' := rare.summable.sum_add_tsum_compl (s := S)
  rw [rare.tsum_eq] at eq'
  change (∑ n ∈ S, 2 * ‖c n‖^2) + (∑' n : {i // i ∉ S}, 2 * ‖c n‖^2) = L at eq
  change (∑ n ∈ S, 2 * ‖b n‖^2) + (∑' n : {i // i ∉ S}, 2 * ‖b n‖^2) = τ at eq'
  have bound : (∑' n : {i // i ∉ S}, 2 * ‖c n‖^2) ≤
      4 * (∑' n : {i // i ∉ S}, ‖a n‖^2) +
      2 * (∑' n : {i // i ∉ S}, 2 * ‖b n‖^2) := by
    have f := (low.subtype (fun i => i ∉ S)).mul_left 4
    have g := (rare.summable.subtype (fun i => i ∉ S)).mul_left 2
    simp only [Function.comp_apply] at f g
    rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add f g]
    refine (full.summable.subtype (fun i => i ∉ S)).tsum_le_tsum ?_ (f.add g)
    intro n
    simp only [Function.comp_apply, split]
    nlinarith [sq_le_sq₀ (norm_nonneg (a n + b n))
      (add_nonneg (norm_nonneg (a n)) (norm_nonneg (b n))) |>.mpr (norm_add_le (a n) (b n)),
      sq_nonneg (‖a n‖ - ‖b n‖)]
  have pos : 0 ≤ ∑ n ∈ S, 2 * ‖b n‖^2 := by positivity
  exact ⟨(full.summable.sum_le_tsum S (by intros; positivity)).trans_eq full.tsum_eq,
    by linarith⟩

end ThreeBody.TidalMirror
