module

public import ThreeBody.PlanetaryBlocks
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-165 / R17h. Time from the outgoing coordinate, outer area of
a thickened saddle level, and charging the exceptional branch. -/
@[expose] public noncomputable section
namespace ThreeBody.SaddleBand
open MeasureTheory Set

theorem flag {g a δ : ℝ} (near : |g-a| ≤ δ/4) :
    (2*δ ≤ |a| → δ ≤ |g|) ∧ (|a| < 2*δ → |g| ≤ 3*δ) := by
  constructor
  · intro h
    linarith [abs_sub_abs_le_abs_sub a g, abs_sub_comm g a, abs_nonneg (g-a)]
  · intro h
    linarith [abs_sub_abs_le_abs_sub g a, abs_nonneg (g-a)]

/-- `j` includes the contraction of the external action derivative
(including the saddle value) with the action drift. -/
theorem drift {T M η : ℝ} (ht : 0 ≤ T) (hm : 0 ≤ M)
    (g a b r s j : ℝ → ℝ)
    (dg : ∀ t ∈ Icc 0 T,
      HasDerivAt g (a t*(b t+r t)+b t*(-a t+s t)+j t) t)
    (bd : ∀ t ∈ Ico 0 T, |a t| ≤ M ∧ |b t| ≤ M ∧ |r t| ≤ η ∧
      |s t| ≤ η ∧ |j t| ≤ η) :
    |g T-g 0| ≤ (2*M+1)*η*T := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t h => (dg t h).hasDerivWithinAt)
    (C := (2*M+1)*η) (by
      intro t h
      obtain ⟨ha,hb,hr,hs,hj⟩ := bd t h
      rw [Real.norm_eq_abs, show a t*(b t+r t)+b t*(-a t+s t)+j t =
        a t*r t+b t*s t+j t by ring]
      refine (abs_add_le ..).trans ?_
      refine (add_le_add (abs_add_le ..) hj).trans ?_
      rw [abs_mul, abs_mul]
      linarith [mul_le_mul ha hr (abs_nonneg _) hm, mul_le_mul hb hs (abs_nonneg _) hm])
    T (right_mem_Icc.mpr ht)
  simpa [Real.norm_eq_abs] using h

private theorem rate {x a b r c d M ε η : ℝ} (hc : 0 < c) (hd : 0 < d)
    (ha : c ≤ a) (hx : d ≤ x) (hb : |b| ≤ M) (close : |a-b| ≤ ε)
    (force : |r| ≤ η) :
    |1 + (-b/x)*(x/a+r)| ≤ ε/c + M*η/d := by
  have pa := hc.trans_le ha
  have px := hd.trans_le hx
  rw [show 1 + (-b/x)*(x/a+r) = (a-b)/a + -(b*r/x) by field_simp; ring]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos pa]
    exact div_le_div₀ ((abs_nonneg _).trans close) close hc ha
  · rw [abs_neg, abs_div, abs_mul, abs_of_pos px]
    have h := mul_le_mul hb force (abs_nonneg _) ((abs_nonneg _).trans hb)
    exact div_le_div₀ ((by positivity : 0 ≤ |b| * |r|).trans h) h hd hx

/-- `x` is the absolute outgoing coordinate in slow time. The
reference time to the face uses the launch density, not the true
drifting density. No derivatives of either density are needed. -/
theorem passage {T c d M ε η : ℝ} (ht : 0 ≤ T) (hc : 0 < c) (hd : 0 < d)
    (x a r F b : ℝ → ℝ)
    (dx : ∀ t ∈ Icc 0 T, HasDerivAt x (x t/a t+r t) t)
    (df : ∀ t ∈ Icc 0 T, HasDerivAt F (-b (x t)/x t) (x t))
    (data : ∀ t ∈ Ico 0 T, c ≤ a t ∧ d ≤ x t ∧ |b (x t)| ≤ M ∧
      |a t-b (x t)| ≤ ε ∧ |r t| ≤ η)
    (exit : F (x T) = 0) :
    |T-F (x 0)| ≤ (ε/c + M*η/d)*T := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t h => ((hasDerivAt_id' t).add ((df t h).comp t (dx t h))).hasDerivWithinAt)
    (C := ε/c + M*η/d) (by
      intro t h
      obtain ⟨ha,hx,hb,close,force⟩ := data t h
      rw [Real.norm_eq_abs]
      exact rate hc hd ha hx hb close force) T (right_mem_Icc.mpr ht)
  simpa [Function.comp_def,exit,Real.norm_eq_abs] using h

private def rect (a b : ℝ) := Icc (-a) a ×ˢ Icc (-b) b

private theorem area {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume.real (rect a b) = 4*a*b := by
  change (volume.prod volume).real (Icc (-a) a ×ˢ Icc (-b) b) = _
  rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Icc,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring

private theorem finite (a b : ℝ) : volume (rect a b) ≠ ⊤ :=
  (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne

private def strip (a b : ℝ) (n : ℕ) :=
  {p : ℝ × ℝ | |p.1| ≤ a ∧ |p.2| ≤ b ∧ |p.1| * |p.2| ≤ a*b/2^n}

private theorem bounded (a b : ℝ) (n : ℕ) : strip a b n ⊆ rect a b :=
  fun _ h => ⟨abs_le.mp h.1, abs_le.mp h.2.1⟩

/-- Halving the first axis leaves a single rectangle on the outside. -/
private theorem slices {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    volume.real (strip a b n) ≤ 4*a*b*(2*n+1)/2^n := by
  induction n generalizing a with
  | zero =>
    simpa [area ha.le hb.le] using
      measureReal_mono (bounded a b 0) (finite a b)
  | succ n ih =>
    have cover : strip a b (n+1) ⊆ strip (a/2) b n ∪ rect a (b/2^n) := by
      intro p hp
      obtain ⟨hx,hy,h⟩ := hp
      rw [pow_succ, show a*b/(2^n*2) = a/2*(b/2^n) by ring] at h
      by_cases small : |p.1| ≤ a/2
      · exact Or.inl ⟨small,hy,by rw [mul_div_assoc]; exact h⟩
      · refine Or.inr ⟨abs_le.mp hx, abs_le.mp ?_⟩
        exact le_of_mul_le_mul_left
          ((mul_le_mul_of_nonneg_right (le_of_not_ge small) (abs_nonneg _)).trans h)
          (by positivity)
    refine (measureReal_mono cover (measure_union_ne_top
      (measure_ne_top_of_subset (bounded ..) (finite _ _)) (finite _ _))).trans ?_
    refine (measureReal_union_le ..).trans ?_
    rw [area ha.le (by positivity)]
    refine (add_le_add_left (ih (half_pos ha)) _).trans_eq ?_
    push_cast
    rw [pow_succ]
    ring

/-- A grid cube displaced in both coordinates costs a linear collar,
without a logarithmic multiplier on the mesh. No measurability premise. -/
theorem collar (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (small : s ≤ 1)
    (S : Set (ℝ × ℝ))
    (near : ∀ p ∈ S, ∃ x y : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧ |x*y| ≤ 1/2^n ∧
      |p.1-x| ≤ s ∧ |p.2-y| ≤ s) :
    volume.real S ≤ 16*(2*n+1)/2^n + 32*s := by
  have cover : S ⊆ strip 2 2 n ∪ (rect (2*s) 2 ∪ rect 2 (2*s)) := by
    intro p hp
    obtain ⟨x,y,hx,hy,gap,u,v⟩ := near p hp
    have a := abs_sub_abs_le_abs_sub p.1 x
    have b := abs_sub_abs_le_abs_sub p.2 y
    have X : |p.1| ≤ 2 := by linarith
    have Y : |p.2| ≤ 2 := by linarith
    by_cases h : |p.1| ≤ 2*s
    · exact Or.inr (Or.inl ⟨abs_le.mp h,abs_le.mp Y⟩)
    by_cases k : |p.2| ≤ 2*s
    · exact Or.inr (Or.inr ⟨abs_le.mp X,abs_le.mp k⟩)
    refine Or.inl ⟨X,Y,?_⟩
    rw [abs_mul] at gap
    have m := mul_le_mul (show |p.1| ≤ 2*|x| by linarith)
      (show |p.2| ≤ 2*|y| by linarith) (abs_nonneg _) (by positivity)
    refine m.trans ?_
    convert mul_le_mul_of_nonneg_left gap (by norm_num : (0:ℝ) ≤ 4) using 1 <;> ring
  refine (measureReal_mono cover (measure_union_ne_top
    (measure_ne_top_of_subset (bounded ..) (finite _ _))
    (measure_union_ne_top (finite _ _) (finite _ _)))).trans ?_
  refine (measureReal_union_le ..).trans (add_le_add ?_ ?_)
  · convert slices (a := 2) (b := 2) (by norm_num) (by norm_num) n using 1
    ring
  · refine (measureReal_union_le ..).trans ?_
    rw [area (by positivity) (by norm_num),area (by norm_num) (by positivity)]
    exact le_of_eq (by ring)

/-- An exceptional probability at most `1/W` pays for a `W`-fold
extra cost on that branch. `base` includes all trials on a launch. -/
theorem charge {ι : Type*} [DecidableEq ι] (grid bad : Finset ι)
    (cost : ι → ℝ) {base W : ℝ} (hp : 0 ≤ base)
    (few : (bad.card : ℝ)*W ≤ grid.card)
    (limit : ∀ i ∈ grid, cost i ≤ base + if i ∈ bad then W*base else 0) :
    ∑ i ∈ grid, cost i ≤ grid.card*(2*base) := by
  have sub : (grid.filter (· ∈ bad)).card ≤ bad.card :=
    Finset.card_le_card (fun i hi => (Finset.mem_filter.mp hi).2)
  have upper : ((grid.filter (· ∈ bad)).card : ℝ)*W ≤ grid.card := by
    by_cases hw : 0 ≤ W
    · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast sub) hw).trans few
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hw)).trans
        (by positivity)
  refine (Finset.sum_le_sum limit).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right upper hp]

end ThreeBody.SaddleBand
