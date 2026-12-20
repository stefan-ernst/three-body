module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! R25a / TB-174. Choose a short shift from noisy samples, then remove
the fixed finite-difference bias at that shift. -/
@[expose] public noncomputable section
namespace ThreeBody.ScalarSamples
open Set

/-- The shifts can range over any type, in particular a bounded dyadic set.
The same list and margin work on an open neighborhood. -/
theorem window {X I : Type*} [TopologicalSpace X] {K : Set X}
    (compact : IsCompact K) (ne : K.Nonempty) (g : I → X → ℝ)
    (cont : ∀ i, Continuous (g i)) (hit : ∀ x ∈ K, ∃ i, g i x ≠ 0) :
    ∃ (U : Finset I) (a : ℝ) (V : Set X), 0 < a ∧ IsOpen V ∧ K ⊆ V ∧
      ∀ x ∈ V, ∃ i ∈ U, 4*a < |g i x| := by
  classical
  let b : I × {r : ℝ // 0 < r} → ℝ := fun p => p.2.val
  let W := fun p => {x | 4*b p < |g p.1 x|}
  have op : ∀ p, IsOpen (W p) := fun p => isOpen_lt continuous_const (cont p.1).abs
  have cov : K ⊆ ⋃ p, W p := by
    intro x hx
    obtain ⟨i,hi⟩ := hit x hx
    have pos := abs_pos.mpr hi
    exact mem_iUnion.mpr ⟨(i,⟨|g i x|/8,by positivity⟩), by
      change 4*(|g i x|/8) < |g i x|
      linarith⟩
  obtain ⟨S,hS⟩ := compact.elim_finite_subcover W op cov
  obtain ⟨x,hx⟩ := ne
  obtain ⟨p,hp,_⟩ := mem_iUnion₂.mp (hS hx)
  obtain ⟨q,_,least⟩ := S.exists_min_image b ⟨p,hp⟩
  refine ⟨S.image Prod.fst,b q,_,q.2.property,
    isOpen_iUnion fun p => isOpen_iUnion fun _ => op p,hS,?_⟩
  intro y hy
  obtain ⟨t,ht,hw⟩ := mem_iUnion₂.mp hy
  exact ⟨t.1,Finset.mem_image_of_mem _ ht,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (least t ht) (by norm_num : (0:ℝ) ≤ 4)) hw⟩

open Filter Topology in
/-- A single point in all orbit closures suffices. Only the orbits
starting on `K` need to have analytic signals for all real times. -/
theorem analytic_window {X : Type*} [TopologicalSpace X] {K : Set X}
    (compact : IsCompact K) (ne : K.Nonempty) (flow : X → ℝ → X)
    (g : X → ℝ) (hg : Continuous g)
    (hit : ∃ y, g y ≠ 0 ∧ ∀ x ∈ K, y ∈ closure (range (flow x)))
    (an : ∀ x ∈ K, AnalyticOnNhd ℝ (g ∘ flow x) univ)
    {s : ℝ} (hs : 0 < s) (cont : ∀ n : ℕ, Continuous fun x => g (flow x (s*(1/2)^n))) :
    ∃ (U : Finset ℕ) (a : ℝ) (V : Set X), 0 < a ∧ IsOpen V ∧ K ⊆ V ∧
      ∀ x ∈ V, ∃ i ∈ U, 4*a < |g (flow x (s*(1/2)^i))| := by
  refine window compact ne _ cont ?_
  obtain ⟨y,hy,dense⟩ := hit
  intro x hx
  rcases (an x hx 0 (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h|h
  · have all := (an x hx).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ 0) h
    have van : EqOn g 0 (range (flow x)) := by
      rintro _ ⟨t,rfl⟩
      exact all (mem_univ t)
    exact (hy (van.closure hg continuous_const (dense x hx))).elim
  · have lim : Tendsto (fun n : ℕ => s*(1/2)^n) atTop (𝓝[≠] (0:ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => ?_⟩
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul s
      · change s*(1/2)^n ≠ 0
        positivity
    exact (lim.eventually h).exists

def forward (h : ℝ) (f : ℝ → ℝ) (t : ℝ) := (f (t+h) - f t) / h

/-- `n+1` samples on a uniform mesh starting at zero. -/
def reading (h : ℝ) (n : ℕ) (f : ℝ → ℝ) := (forward h)^[n] f 0

theorem noise {h ε : ℝ} (hh : 0 < h) (n : ℕ) (f g : ℝ → ℝ)
    (close : ∀ i : ℕ, i ≤ n → |f (i*h) - g (i*h)| ≤ ε) :
    |reading h n f - reading h n g| ≤ (2/h)^n * ε := by
  induction n generalizing f g ε with
  | zero => simpa [reading] using close 0 le_rfl
  | succ n ih =>
    have step : ∀ i : ℕ, i ≤ n → |forward h f (i*h) - forward h g (i*h)| ≤ 2/h*ε := by
      intro i hi
      have a := close i (by omega)
      have b := close (i+1) (by omega)
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at b
      rw [forward,forward,← sub_div,abs_div,abs_of_pos hh,
        show 2/h*ε = (2*ε)/h by ring]
      apply div_le_div_of_nonneg_right _ hh.le
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp a).1,(abs_le.mp a).2,
        (abs_le.mp b).1,(abs_le.mp b).2]
    simpa only [reading,Function.iterate_succ_apply,pow_succ,mul_assoc] using
      ih (forward h f) (forward h g) step

theorem intermediate {h : ℝ} (hh : 0 < h) (n : ℕ) (f : ℕ → ℝ → ℝ)
    (jet : ∀ k < n, ∀ t ∈ Icc 0 (n*h), HasDerivAt (f k) (f (k+1) t) t) :
    ∃ t ∈ Icc 0 (n*h), reading h n (f 0) = f n t := by
  induction n generalizing f with
  | zero => exact ⟨0,by simp,rfl⟩
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at jet ⊢
    have chain : ∀ k < n, ∀ t ∈ Icc 0 (n*h),
        HasDerivAt (forward h (f k)) (forward h (f (k+1)) t) t := by
      intro k hk t ht
      have d := jet k (by omega)
      exact (((d (t+h) ⟨by linarith [ht.1],by linarith [ht.2]⟩).comp_add_const t h).sub
        (d t ⟨ht.1,by linarith [ht.2]⟩)).div_const h
    obtain ⟨s,hs,eq⟩ := ih (fun k => forward h (f k)) chain
    have d : ∀ t ∈ Icc s (s+h), HasDerivAt (f n) (f (n+1) t) t := by
      intro t ht
      exact jet n (by omega) t ⟨hs.1.trans ht.1,by linarith [hs.2,ht.2]⟩
    obtain ⟨t,ht,slope⟩ := exists_hasDerivAt_eq_slope (f n) (f (n+1))
      (show s < s+h by linarith) (fun u hu => (d u hu).continuousAt.continuousWithinAt)
      (fun u hu => d u (Ioo_subset_Icc_self hu))
    refine ⟨t,⟨hs.1.trans ht.1.le,by linarith [hs.2,ht.2]⟩,?_⟩
    rw [show s+h-s = h by ring] at slope
    simpa only [reading,Function.iterate_succ_apply] using eq.trans slope.symm

/-- Apply the scalar mean value theorem to the difference of signals.
This controls bias on arbitrarily small secants, even far below `h`. -/
theorem secant {h C : ℝ} (hh : 0 < h) (n : ℕ) (f g : ℕ → ℝ → ℝ)
    (df : ∀ k < n, ∀ t ∈ Icc 0 (n*h), HasDerivAt (f k) (f (k+1) t) t)
    (dg : ∀ k < n, ∀ t ∈ Icc 0 (n*h), HasDerivAt (g k) (g (k+1) t) t)
    (bound : ∀ t ∈ Icc 0 (n*h), |(f n t - g n t) - (f n 0 - g n 0)| ≤ C*t)
    (hc : 0 ≤ C) :
    |(reading h n (f 0) - f n 0) - (reading h n (g 0) - g n 0)| ≤ C*(n*h) := by
  obtain ⟨t,ht,eq⟩ := intermediate hh n (fun k t => f k t - g k t)
    (fun k hk s hs => (df k hk s hs).sub (dg k hk s hs))
  have sub : ∀ (m : ℕ) (u v : ℝ → ℝ),
      reading h m (fun s => u s - v s) = reading h m u - reading h m v := by
    intro m
    induction m with
    | zero => intros; rfl
    | succ m ih =>
      intro u v
      have step : forward h (fun s => u s - v s) =
          fun s => forward h u s - forward h v s := by funext; unfold forward; ring
      simpa only [reading,Function.iterate_succ_apply,step] using ih (forward h u) (forward h v)
  rw [sub] at eq
  rw [show (reading h n (f 0) - f n 0) - (reading h n (g 0) - g n 0) =
      (f n t - g n t) - (f n 0 - g n 0) by linarith]
  exact (bound t ht).trans (mul_le_mul_of_nonneg_left ht.2 hc)

section Correction
variable {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]

/-- A bound on the two polynomials suffices even if the exact denominator
at *other* shifts is zero. -/
theorem divide {x p : X} {q a d : ℝ} (ha : 0 < a) (hq : a ≤ |q|)
    (err : ‖p - q • x‖ ≤ a*d) : ‖q⁻¹ • p - x‖ ≤ d := by
  have pos := ha.trans_le hq
  have ne := abs_pos.mp pos
  have hd : 0 ≤ d := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans err) ha
  rw [show q⁻¹ • p - x = q⁻¹ • (p - q • x) by rw [smul_sub,inv_smul_smul₀ ne],
    norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_le_iff₀ pos]
  exact err.trans (mul_le_mul_of_nonneg_right hq hd)

private theorem choose {U : Finset I} {a : ℝ} (f v : I → ℝ)
    (hit : ∃ j ∈ U, 4*a ≤ |f j|) (noise : ∀ j ∈ U, |v j - f j| ≤ a)
    (i : I) (hi : i ∈ U) (win : ∀ j ∈ U, |v j| ≤ |v i|) : 2*a ≤ |f i| := by
  obtain ⟨j,hj,good⟩ := hit
  have e := abs_sub_abs_le_abs_sub (f j) (v j)
  rw [abs_sub_comm (f j)] at e
  linarith [noise j hj,noise i hi,win j hj,abs_sub_abs_le_abs_sub (v i) (f i)]

private theorem decay {r e : ℝ} (he : 0 ≤ e) (small : 8*e ≤ r) (u : ℕ → ℝ)
    (start : u 0 ≤ r/2) (step : ∀ n, u n ≤ r → u (n+1) ≤ 2*e + u n/2) (n : ℕ) :
    u n ≤ (r/2)/2^n + 4*e ∧ u n ≤ r := by
  induction n with
  | zero => rw [pow_zero,div_one]; constructor <;> linarith
  | succ n ih =>
    have s := step n ih.2
    rw [pow_succ,div_mul_eq_div_div]
    constructor <;> linarith [ih.1,ih.2]

/-- The winner is selected from proxy data alone. No premise gives an
initial state estimate or assumes an inverse on the sampled data. -/
theorem correct {a r e L : ℝ} (ha : 0 < a) (hr : r ≤ 1) (hl : 0 ≤ L)
    (he : 0 ≤ e) (small : 8*e ≤ r)
    (U : Finset I) (x : I → X) (F v : I → Y) (P : Y → X) (Q : Y → ℝ) (E : X → Y)
    (identity : ∀ j ∈ U, P (F j) = Q (F j) • x j)
    (hit : ∃ j ∈ U, 4*a ≤ |Q (F j)|)
    (poly : ∀ j ∈ U, ∀ w, L * ‖w - F j‖ ≤ r →
      ‖P w - P (F j)‖ + |Q w - Q (F j)| * (1 + ‖x j‖) ≤ a * (L * ‖w - F j‖))
    (bias : ∀ j ∈ U, L * ‖E (x j)‖ ≤ r/4)
    (noise : ∀ j ∈ U, L * ‖v j - E (x j) - F j‖ ≤ e)
    (sec : ∀ j ∈ U, ∀ z, ‖z - x j‖ ≤ r → L * ‖E z - E (x j)‖ ≤ ‖z - x j‖/2)
    (i : I) (hi : i ∈ U) (win : ∀ j ∈ U, |Q (v j)| ≤ |Q (v i)|)
    (z : ℕ → X) (seed : z 0 = (Q (v i))⁻¹ • P (v i))
    (round : ∀ n, ‖z n - x i‖ ≤ r →
      let w := v i - E (z n)
      ‖z (n+1) - (Q w)⁻¹ • P w‖ ≤ e) :
    2*a ≤ |Q (F i)| ∧ ∀ n, ‖z n - x i‖ ≤ (r/2)/2^n + 4*e ∧ ‖z n - x i‖ ≤ r := by
  have near : ∀ j ∈ U, L * ‖v j - F j‖ ≤ r/2 := by
    intro j hj
    have t := mul_le_mul_of_nonneg_left
      (norm_add_le (v j - E (x j) - F j) (E (x j))) hl
    rw [show v j - E (x j) - F j + E (x j) = v j - F j by abel] at t
    linarith [noise j hj,bias j hj]
  have guard : ∀ j ∈ U, ∀ w, L * ‖w - F j‖ ≤ r → |Q w - Q (F j)| ≤ a := by
    intro j hj w hw
    linarith [poly j hj w hw,norm_nonneg (P w - P (F j)),
      mul_nonneg (abs_nonneg (Q w - Q (F j))) (norm_nonneg (x j)),
      mul_le_mul_of_nonneg_left (hw.trans hr) ha.le]
  have good := choose (fun j => Q (F j)) (fun j => Q (v j)) hit
    (fun j hj => guard j hj _ (by linarith [near j hj])) i hi win
  have inv : ∀ w, L * ‖w - F i‖ ≤ r → ‖(Q w)⁻¹ • P w - x i‖ ≤ L * ‖w - F i‖ := by
    intro w hw
    have t := abs_sub_abs_le_abs_sub (Q (F i)) (Q w)
    rw [abs_sub_comm (Q (F i))] at t
    apply divide ha (by linarith [guard i hi w hw])
    have triangle := norm_sub_le (P w - P (F i)) ((Q w - Q (F i)) • x i)
    rw [norm_smul,Real.norm_eq_abs,
      show P w - P (F i) - (Q w - Q (F i)) • x i = P w - Q w • x i by
        rw [identity i hi,sub_smul]; abel] at triangle
    linarith [poly i hi w hw,abs_nonneg (Q w - Q (F i))]
  refine ⟨good,decay he small (fun n => ‖z n - x i‖) ?_ ?_⟩
  · rw [seed]
    exact (inv _ (by linarith [near i hi])).trans (near i hi)
  intro n hn
  let w := v i - E (z n)
  have t := mul_le_mul_of_nonneg_left
    (norm_sub_le (v i - E (x i) - F i) (E (z n) - E (x i))) hl
  rw [show v i - E (x i) - F i - (E (z n) - E (x i)) = w - F i by unfold w; abel] at t
  have input : L * ‖w - F i‖ ≤ e + ‖z n - x i‖/2 := by
    linarith [noise i hi,sec i hi _ hn]
  have output := inv w (by linarith)
  have tri := norm_sub_le (z (n+1) - (Q w)⁻¹ • P w) (x i - (Q w)⁻¹ • P w)
  rw [sub_sub_sub_cancel_right,norm_sub_rev (x i)] at tri
  have err : ‖z (n+1) - (Q w)⁻¹ • P w‖ ≤ e := round n hn
  linarith

end Correction
end ThreeBody.ScalarSamples
