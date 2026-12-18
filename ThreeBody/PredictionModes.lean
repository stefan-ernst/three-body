module

public import ThreeBody.PredictionPhase
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! TB-73. A continuous periodic scalar invariant under all sufficiently
small dyadic translations along a nonresonant line is constant. -/
@[expose] public noncomputable section
namespace ThreeBody.PredictionTarget
open UnitAddTorus MeasureTheory Real Filter Topology

def Nonresonant (w : Five) : Prop :=
  ∀ k : Fin 5 → ℤ, k ≠ 0 → ∑ i, (k i : ℝ) * w i ≠ 0

def PeriodOne {E : Type} (g : Five → E) : Prop :=
  ∀ t (j : Fin 5 → ℤ), g (t + fun i => (j i : ℝ)) = g t

private abbrev Tor := UnitAddTorus (Fin 5)
private def tor (x : Five) : Tor := fun i => (x i : UnitAddCircle)

private theorem quotient : IsOpenQuotientMap tor :=
  IsOpenQuotientMap.piMap (f := fun _ : Fin 5 => ((↑) : ℝ → UnitAddCircle))
    fun _ => QuotientAddGroup.isOpenQuotientMap_mk

private theorem descend {f : Five → ℝ} (c : Continuous f) (p : PeriodOne f) :
    ∃ g : C(Tor,ℂ), ∀ x, g (tor x) = f x := by
  choose rep hr using quotient.surjective
  let g := fun x => (f (rep x) : ℂ)
  have eq (x) : g (tor x) = f x := by
    have h (i) : ∃ n : ℤ, (n:ℝ) = rep (tor x) i - x i := by
      have e : ((rep (tor x) i - x i : ℝ) : UnitAddCircle) = 0 :=
        sub_eq_zero.mpr (congrFun (hr (tor x)) i)
      simpa [zsmul_eq_mul] using (AddCircle.coe_eq_zero_iff 1).mp e
    choose n hn using h
    have r : rep (tor x) = x + fun i => (n i:ℝ) :=
      funext fun i => by rw [Pi.add_apply,hn,add_sub_cancel]
    exact congrArg Complex.ofReal ((congrArg f r).trans (p x n))
  refine ⟨⟨g,quotient.isQuotientMap.continuous_iff.mpr ?_⟩,eq⟩
  rw [show g ∘ tor = Complex.ofReal ∘ f from funext eq]
  exact Complex.continuous_ofReal.comp c

private theorem character (k : Fin 5 → ℤ) (x : Five) :
    mFourier k (tor x) = Complex.exp (2 * π * Complex.I * (∑ i, (k i : ℝ) * x i : ℝ)) := by
  simp only [mFourier,ContinuousMap.coe_mk,tor,fourier_coe_apply,Complex.ofReal_one,div_one,
    ← Complex.exp_sum,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast,
    Finset.mul_sum,mul_assoc]

private theorem detect {w : Five} (h : Nonresonant w) (d : ℕ) {k : Fin 5 → ℤ} (hk : k ≠ 0) :
    ∃ n ≥ d, mFourier k (tor ((1/(2:ℝ)^n) • w)) ≠ 1 := by
  let a := ∑ i, (k i:ℝ) * w i
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt |a| (by norm_num : (1:ℝ) < 2)
  let n := max d j
  have small : |a| < (2:ℝ)^n := hj.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_right ..))
  refine ⟨n,le_max_left ..,?_⟩
  rw [character,show (∑ i, (k i:ℝ) * ((1/(2:ℝ)^n) • w) i) = a/2^n by
    simp only [a,Pi.smul_apply,smul_eq_mul,Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring]
  intro e
  obtain ⟨b,hb⟩ := Complex.exp_eq_one_iff.mp e
  have ne : 2 * (π:ℂ) * Complex.I ≠ 0 := by simp [Real.pi_ne_zero]
  rw [mul_comm (b:ℂ)] at hb
  have eq : a/2^n = (b:ℝ) := Complex.ofReal_injective (by
    rw [Complex.ofReal_intCast]; exact mul_left_cancel₀ ne hb)
  have lt : |(b:ℝ)| < 1 := by
    rw [← eq,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^n)]
    exact (div_lt_one (by positivity)).mpr small
  have zero : b = 0 := by
    have : |b| < 1 := by exact_mod_cast lt
    rw [abs_lt] at this
    omega
  rw [zero,Int.cast_zero] at eq
  exact div_ne_zero (h k hk) (by positivity : (2:ℝ)^n ≠ 0) eq

-- Match the probability Haar normalization in AddCircleMulti.
private local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
private local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure (AddCircle.haarAddCircle : Measure UnitAddCircle))
private local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure (AddCircle.haarAddCircle : Measure UnitAddCircle))

private theorem invariant_mode {f : C(Tor,ℂ)} {v : Five}
    (fix : ∀ x, f (tor (x+v)) = f (tor x)) {k : Fin 5 → ℤ}
    (ne : mFourier (-k) (tor v) ≠ 1) : mFourierCoeff f k = 0 := by
  let H := fun x => mFourier (-k) x • f x
  have shift (x : Tor) : H (x + tor v) = mFourier (-k) (tor v) • H x := by
    obtain ⟨y,rfl⟩ := quotient.surjective x
    rw [← show tor (y+v) = tor y + tor v from rfl]
    simp only [H,fix,character,Pi.add_apply,mul_add,Finset.sum_add_distrib,Complex.ofReal_add,
      Complex.exp_add,smul_eq_mul]
    ring
  have eq := integral_add_right_eq_self H (tor v) (μ := volume)
  simp_rw [shift] at eq
  rw [integral_smul,smul_eq_mul] at eq
  change (∫ x, H x) = 0
  exact (mul_eq_zero.mp (show (mFourier (-k) (tor v)-1)*(∫ x, H x) = 0 by
    rw [sub_mul,eq,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr ne)

theorem Nonresonant.constant {w : Five} (h : Nonresonant w) {f : Five → ℝ}
    (c : Continuous f) (p : PeriodOne f) (d : ℕ)
    (fix : ∀ n ≥ d, ∀ x, f (x + (1/(2:ℝ)^n) • w) = f x) (x y : Five) : f x = f y := by
  obtain ⟨g,r⟩ := descend c p
  have killed (k : Fin 5 → ℤ) (hk : k ≠ 0) : mFourierCoeff g k = 0 := by
    obtain ⟨n,hn,ne⟩ := detect h d (neg_ne_zero.mpr hk)
    exact invariant_mode (fun t => by rw [r,r,fix n hn]) ne
  have sum : Summable (mFourierCoeff g) := summable_of_ne_finset_zero (s := {0})
    fun k hk => killed k (by simpa using hk)
  have value (z : Five) : g (tor z) = mFourierCoeff g 0 := by
    rw [← (hasSum_mFourier_series_apply_of_summable sum (tor z)).tsum_eq,
      tsum_eq_single 0 (fun i hi => by rw [killed i hi,zero_smul])]
    simp [mFourier_zero]
  exact Complex.ofReal_injective (by rw [← r,← r,value,value])

end ThreeBody.PredictionTarget
