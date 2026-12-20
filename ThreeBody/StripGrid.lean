module

public import ThreeBody.RotationGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-152. A coarse second moment suffices for a *fine first moment*
on a family cut out by five-frequency divisor inequalities. The chart,
single-strip comparison and coarse lattice moment are paper inputs. -/

@[expose] public section
noncomputable section
namespace ThreeBody.StripGrid
open MeasureTheory Filter Finset

/-- Pay full price below the crossover `P = L 2^q`. -/
def low (L d : ℝ) (q : ℕ) :=
  ∑ i ∈ range q, (L*2^i)^5 * (1/(L*2^i)^6 + d)

/-- Above it only a fraction `(P/K)^6` of a fine bump is charged.
The widening `d` dominates the strip width here. -/
def high (P d : ℝ) (n : ℕ) :=
  ∑ i ∈ range n, (P*2^i)^5 * d * (P/(P*2^i))^6

theorem shells {L d : ℝ} (hl : 0 < L) (hd : 0 ≤ d) (q n : ℕ) :
    low L d q + high (L*2^q) d n ≤ 2/L + 3*d*(L*2^q)^5 := by
  have head (j : ℕ) : low L d j + 2/(L*2^j) ≤ 2/L + d*(L*2^j)^5 := by
    induction j with
    | zero => simp only [low, range_zero, sum_empty, zero_add, pow_zero, mul_one]
              exact le_add_of_nonneg_right (by positivity)
    | succ j ih =>
      rw [low, sum_range_succ, ← low, pow_succ (2:ℝ) j, ← mul_assoc L]
      let K := L*2^j
      have hk : 0 < K := by unfold K; positivity
      rw [add_assoc, show K^5 * (1/K^6 + d) + 2/(K*2) = 2/K + d*K^5 by
        field_simp; ring]
      unfold K
      linarith [show 0 ≤ d*(L*2^j)^5 by positivity]
  have tail (P : ℝ) (hp : 0 < P) : high P d n ≤ d*P^5*2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (RotationGrid.thin n)
      (by positivity : 0 ≤ d*P^5))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    apply le_of_eq
    rw [div_pow (1:ℝ) 2, one_pow]
    field_simp
  linarith [head q, tail (L*2^q) (by positivity), show 0 < 2/(L*2^q) by positivity]

/-- `N=M^250`, fine radius `M⁻⁴⁵⁰`, coarse radius `M⁻³⁷⁶`.
The dyadic pivot can overshoot `M^75` by a factor of two. -/
theorem budget {L M : ℝ} {q : ℕ} (hl : 0 < L) (hm : L ≤ M)
    (pivot : L*2^q ≤ 2*M^75) (n : ℕ) :
    low L (1/M^376) q + high (L*2^q) (1/M^376) n ≤ 98/L := by
  have hp := hl.trans_le hm
  refine (shells hl (by positivity) q n).trans ?_
  calc
    _ ≤ 2/L + 3*(1/M^376)*(2*M^75)^5 := by gcongr
    _ = 2/L + 96/M := by field_simp; ring
    _ ≤ 2/L + 96/L := by gcongr
    _ = _ := by ring

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Freeze the parameters. Each row loses at most its whole coarse
mass and at most the sum of individual strip losses. A strip charged
on a row must be widened over the *whole* coarse support of that row. -/
theorem charge {G I : Type*} (rows : Finset G) (modes : Finset I)
    (v : G → X → ℝ) (lost : G → ℝ) (part : G → I → ℝ) (pay : I → X → ℝ)
    (h : X → ℝ) (mask : ∀ x, h x = min 1 (∑ i ∈ modes, pay i x))
    (vi : ∀ g ∈ rows, Integrable (v g) μ)
    (vp : ∀ g ∈ rows, ∀ x, 0 ≤ v g x)
    (prod : ∀ g ∈ rows, Integrable (fun x => v g x * h x) μ)
    (whole : ∀ g ∈ rows, lost g ≤ ∫ x, v g x ∂μ)
    (cover : ∀ g ∈ rows, lost g ≤ ∑ i ∈ modes, part g i)
    (strip : ∀ g ∈ rows, ∀ i ∈ modes, ∀ x, 0 < v g x →
      part g i ≤ (∫ y, v g y ∂μ) * pay i x) :
    ∑ g ∈ rows, lost g ≤ ∫ x, (∑ g ∈ rows, v g x) * h x ∂μ := by
  simp_rw [sum_mul]
  rw [integral_finsetSum _ prod]
  apply sum_le_sum
  intro g hg
  let mass := ∫ y, v g y ∂μ
  have mp : 0 ≤ mass := integral_nonneg (vp g hg)
  rcases mp.eq_or_lt with zero | pos
  · refine (whole g hg).trans ?_
    change mass ≤ ∫ x, v g x * h x ∂μ
    have null := (integral_eq_zero_iff_of_nonneg (vp g hg) (vi g hg)).mp zero.symm
    rw [← zero]
    exact le_of_eq (integral_eq_zero_of_ae (by
      filter_upwards [null] with x hx
      simp [show v g x = 0 from hx])).symm
  apply le_of_mul_le_mul_left _ pos
  have bound (x : X) : v g x * lost g ≤ mass * (v g x * h x) := by
    rw [mul_left_comm mass]
    rcases (vp g hg x).eq_or_lt with zero | hit
    · rw [← zero, zero_mul, zero_mul]
    apply mul_le_mul_of_nonneg_left _ hit.le
    rw [mask, mul_min_of_nonneg _ _ mp, mul_one, mul_sum]
    exact le_min (whole g hg) ((cover g hg).trans
      (sum_le_sum fun i hi => strip g hg i hi x hit))
  have est := integral_mono ((vi g hg).mul_const (lost g)) ((prod g hg).const_mul mass) bound
  rw [integral_mul_const, integral_const_mul] at est
  exact est

/-- Square the coarse density, never the fine one. The cap on the
union of strips is essential; the uncapped sum can have large peaks. -/
theorem weighted {J h : X → ℝ} {C : ℝ} (t : ℝ)
    (ji : Integrable (fun x => J x ^ 2) μ) (moment : ∫ x, J x ^ 2 ∂μ ≤ C)
    (hi : Integrable h μ) (prod : Integrable (fun x => J x * h x) μ)
    (cap : ∀ x, h x ∈ Set.Icc (0:ℝ) 1) :
    2*t*(∫ x, J x * h x ∂μ) ≤ C + t^2*(∫ x, h x ∂μ) := by
  have bound (x : X) : 2*t*(J x*h x) ≤ J x^2 + t^2*h x := by
    obtain ⟨a, b⟩ := cap x
    nlinarith [sq_nonneg (J x-t*h x),
      mul_nonneg (sq_nonneg t) (mul_nonneg a (sub_nonneg.mpr b))]
  have est := integral_mono (prod.const_mul (2*t)) (ji.add (hi.const_mul (t^2))) bound
  simp only [Pi.add_apply] at est
  rw [integral_const_mul, integral_add ji (hi.const_mul _), integral_const_mul] at est
  exact est.trans (add_le_add_left moment _)

/-- `E L` retains just the low-mode tests, `S` all of them. `h` charges
the excluded strips up to some finite truncation, with `1/L` slack
for the rest. No open-set or moment hypothesis on the fine comb on S. -/
theorem capture {S : Set X} {E : ℝ → Set X} {F J : ℕ → X → ℝ}
    {C b : ℝ} (hc : 0 < C) (hb : b < μ.real S)
    (sample : ∀ L : ℝ, 1 ≤ L → ∀ u < μ.real S,
      ∀ᶠ B in atTop, u < ∫ x in E L, F B x ∂μ)
    (coarse : ∀ᶠ B in atTop, Integrable (fun x => J B x ^ 2) μ ∧
      ∫ x, J B x ^ 2 ∂μ ≤ C)
    (compare : ∀ L : ℝ, 1 ≤ L → ∀ᶠ B in atTop,
      ∃ (M : ℝ) (q n : ℕ) (h : X → ℝ), M^250 = 2^B ∧ L ≤ M ∧ L*2^q ≤ 2*M^75 ∧
        Integrable h μ ∧ Integrable (fun x => J B x*h x) μ ∧
        (∀ x, h x ∈ Set.Icc (0:ℝ) 1) ∧
        (∫ x, h x ∂μ) ≤ C*(low L (1/M^376) q + high (L*2^q) (1/M^376) n) ∧
        (∫ x in E L, F B x ∂μ) ≤ (∫ x in S, F B x ∂μ) + (∫ x, J B x*h x ∂μ) + 1/L) :
    ∀ᶠ B in atTop, b < ∫ x in S, F B x ∂μ := by
  let ε := (μ.real S-b)/3
  have he : 0 < ε := by unfold ε; linarith
  let t := C/ε
  have ht : 0 < t := by unfold t; positivity
  let L := 1 + 1/ε + 98*t^2
  have hl : 1 ≤ L := by unfold L; linarith [show 0 < 1/ε by positivity, sq_nonneg t]
  have lp : 0 < L := by linarith
  have rem : 1/L ≤ ε := (div_le_iff₀ lp).mpr (by
    have h : 1/ε ≤ L := by unfold L; linarith [sq_nonneg t]
    linarith [(div_le_iff₀ he).mp h])
  have cost : t^2*(C*(98/L)) ≤ C := by
    have h : 98*t^2 ≤ L := by unfold L; linarith [show 0 < 1/ε by positivity]
    field_simp
    linarith
  filter_upwards [sample L hl (b+2*ε) (by unfold ε; linarith), coarse, compare L hl]
    with B hs hj data
  obtain ⟨M, q, n, h, _, hm, pivot, hi, prod, cap, mass, gap⟩ := data
  have small := mass.trans (mul_le_mul_of_nonneg_left (budget lp hm pivot n) hc.le)
  have h₁ := weighted t hj.1 hj.2 hi prod cap
  have h₂ := (mul_le_mul_of_nonneg_left small (sq_nonneg t)).trans cost
  have h₃ : (∫ x, J B x*h x ∂μ) ≤ ε := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
    linarith [show t*ε = C by unfold t; field_simp]
  linarith

end ThreeBody.StripGrid
