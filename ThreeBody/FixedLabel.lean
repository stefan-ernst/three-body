module

public import ThreeBody.ScalarSamples
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! TB-201. Recover an observable jet without inverting the physical state. -/
@[expose] public noncomputable section
namespace ThreeBody.FixedLabel
open Set ScalarSamples

/-- Quantitative version of the finite-ideal argument in the foundation's
`SpatialSignalFinite`. Evaluations may have kernels of different dimensions. -/
theorem closure {R X : Type*} [CommRing R] [IsNoetherianRing R]
    (b : ℕ → R) (ev : X → R →+* ℝ)
    (bounded : ∀ r, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |ev x r| ≤ C) :
    ∃ n : ℕ, ∃ L : ℝ, 1 ≤ L ∧ ∀ x M, 0 ≤ M →
      (∀ i ≤ n, |ev x (b i)| ≤ M) → |ev x (b (n+1))| ≤ L*M := by
  let chain : ℕ →o Submodule R R :=
    ⟨fun k => Submodule.span R (b '' Iic k),
      fun _ _ h => Submodule.span_mono (image_mono (Iic_subset_Iic.mpr h))⟩
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance chain
  have mem : b (n+1) ∈ Submodule.span R (b '' Iic n) := by
    change b (n+1) ∈ chain n
    rw [hn (n+1) (by omega)]
    exact Submodule.subset_span ⟨_,mem_Iic.mpr le_rfl,rfl⟩
  refine ⟨n,?_⟩
  generalize b (n+1) = z at mem ⊢
  induction mem using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨i,hi,rfl⟩ := hr
    exact ⟨1, le_rfl, fun _ _ _ h => by simpa using h i hi⟩
  | zero => exact ⟨1, le_rfl, fun _ _ hm _ => by simpa⟩
  | add r s _ _ hr hs =>
    obtain ⟨a,ha,ar⟩ := hr
    obtain ⟨c,hc,cs⟩ := hs
    refine ⟨a+c,by linarith,fun x M hm h => ?_⟩
    rw [map_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (ar x M hm h) (cs x M hm h))
  | smul r s _ hs =>
    obtain ⟨a,ha,as'⟩ := hs
    obtain ⟨c,hc,cr⟩ := bounded r
    refine ⟨1+c*a,by nlinarith,fun x M hm h => ?_⟩
    rw [smul_eq_mul,map_mul,abs_mul,add_mul,mul_assoc,one_mul]
    exact (mul_le_mul (cr x) (as' x M hm h) (abs_nonneg _) hc).trans
      (le_add_of_nonneg_left hm)

/-- Each jet coordinate is known to be small *somewhere*, at possibly
different times. Absorb the drift, using only the last-row relation. -/
theorem absorb {n : ℕ} {T L E : ℝ} (f : ℕ → ℝ → ℝ)
    (hT : 0 ≤ T) (hL : 1 ≤ L) (short : L*T ≤ 1/4)
    (df : ∀ i ≤ n, ∀ t ∈ Icc 0 T, HasDerivAt (f i) (f (i+1) t) t)
    (last : ∀ t ∈ Icc 0 T, ∀ M : ℝ, 0 ≤ M →
      (∀ i ≤ n, |f i t| ≤ M) → |f (n+1) t| ≤ L*M)
    (hit : ∀ i ≤ n, ∃ t ∈ Icc 0 T, |f i t| ≤ E) :
    ∀ i ≤ n, ∀ t ∈ Icc 0 T, |f i t| ≤ 2*E := by
  have peak (i : ℕ) (hi : i ≤ n) : ∃ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |f i t| ≤ |f i s| :=
    isCompact_Icc.exists_isMaxOn ⟨0,left_mem_Icc.mpr hT⟩
      (show ContinuousOn (f i) (Icc 0 T) from
        fun t ht => (df i hi t ht).continuousAt.continuousWithinAt).abs
  choose! s hs top using peak
  obtain ⟨j,hj,best⟩ := (Finset.range (n+1)).exists_max_image
    (fun i => |f i (s i)|) (by simp)
  let M := |f j (s j)|
  have hm : 0 ≤ M := abs_nonneg _
  have bound (i : ℕ) (hi : i ≤ n) (t) (ht : t ∈ Icc 0 T) : |f i t| ≤ M :=
    (top i hi t ht).trans (best i (Finset.mem_range.mpr (by omega)))
  have h : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have slope (t) (ht : t ∈ Ico 0 T) : ‖f (j+1) t‖ ≤ L*M := by
    rw [Real.norm_eq_abs]
    have ht' := Ico_subset_Icc_self ht
    rcases h.eq_or_lt with rfl | lt
    · exact last t ht' M hm fun i hi => bound i hi t ht'
    · exact (bound _ lt t ht').trans (le_mul_of_one_le_left hm hL)
  have move (t) (ht : t ∈ Icc 0 T) : |f j t - f j 0| ≤ M/4 := by
    have a := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu => (df j h u hu).hasDerivWithinAt) slope t ht
    rw [Real.norm_eq_abs,sub_zero] at a
    nlinarith [mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (by linarith : 0 ≤ L) hm),
      mul_le_mul_of_nonneg_left short hm]
  obtain ⟨u,hu,small⟩ := hit j h
  have m : M ≤ 2*E := by
    have a := abs_sub_abs_le_abs_sub (f j (s j)) (f j 0)
    have b := abs_sub_abs_le_abs_sub (f j 0) (f j u)
    rw [abs_sub_comm] at b
    change M - _ ≤ _ at a
    linarith [move _ (hs j h),move u hu]
  exact fun i hi t ht => (bound i hi t ht).trans m

/-- Applied to the difference of two traces; no rank assumption. -/
theorem stencil {n : ℕ} {h L ε : ℝ} (f : ℕ → ℝ → ℝ)
    (hh : 0 < h) (mesh : h ≤ 1) (hL : 1 ≤ L) (short : L*(n*h) ≤ 1/4)
    (df : ∀ i ≤ n, ∀ t ∈ Icc 0 (n*h), HasDerivAt (f i) (f (i+1) t) t)
    (last : ∀ t ∈ Icc 0 (n*h), ∀ M : ℝ, 0 ≤ M →
      (∀ i ≤ n, |f i t| ≤ M) → |f (n+1) t| ≤ L*M)
    (samples : ∀ i : ℕ, i ≤ n → |f 0 (i*h)| ≤ ε) :
    ∀ i ≤ n, |f i 0| ≤ 2*((2/h)^n * ε) := by
  have he := (abs_nonneg _).trans (samples 0 (Nat.zero_le _))
  have hit (i : ℕ) (hi : i ≤ n) : ∃ t ∈ Icc 0 (n*h), |f i t| ≤ (2/h)^n * ε := by
    have inc : Icc (0:ℝ) (i*h) ⊆ Icc 0 (n*h) :=
      Icc_subset_Icc le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hh.le)
    obtain ⟨t,ht,r⟩ := intermediate hh i f
      (fun k hk u hu => df k (by omega) u (inc hu))
    have zero (k : ℕ) : (forward h)^[k] (fun _ => (0:ℝ)) = fun _ => 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply',ih]; funext; simp [forward]
    have a := noise hh i (f 0) (fun _ => 0)
      (ε := ε) (fun k hk => by simpa using samples k (hk.trans hi))
    rw [r,show reading h i (fun _ => 0) = 0 by unfold reading; rw [zero],sub_zero] at a
    exact ⟨t,inc ht,a.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ ((one_le_div hh).mpr (by linarith)) hi) he)⟩
  have ht : 0 ≤ (n:ℝ)*h := by positivity
  exact fun i hi => absorb f ht hL short df last hit i hi 0 (left_mem_Icc.mpr ht)

/-- A new lift can be chosen at each step. Both the old and the new
representative fit the previous jet estimate; no state closeness is used. -/
theorem restart {X : Type*} [NormedAddCommGroup X] {ε : ℝ} (he : 0 ≤ ε)
    (N : ℕ) (truth est lift next : ℕ → X)
    (start : ‖est 0 - truth 0‖ ≤ ε)
    (fit : ∀ k < N, ‖lift k - est k‖ ≤ 5^k*ε)
    (step : ∀ k < N, ‖next k - truth (k+1)‖ ≤ 2*‖lift k - truth k‖)
    (round : ∀ k < N, ‖est (k+1) - next k‖ ≤ ε) :
    ‖est N - truth N‖ ≤ 5^N*ε := by
  induction N with
  | zero => simpa
  | succ k ih =>
    have prev := ih (fun i hi => fit i (by omega)) (fun i hi => step i (by omega))
      (fun i hi => round i (by omega))
    have hk := Nat.lt_succ_self k
    rw [pow_succ]
    linarith [norm_sub_le_norm_sub_add_norm_sub (est (k+1)) (next k) (truth (k+1)),
      norm_sub_le_norm_sub_add_norm_sub (lift k) (est k) (truth k),step k hk,fit k hk,round k hk,
      le_mul_of_one_le_left he (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5) (n := k))]

/-- First variation of the x-force, with the inverse fifth power removed. -/
def numerator (x y z dx dy dz : ℝ) :=
  (x^2 + y^2 + z^2)*dx - 3*x*(x*dx + y*dy + z*dz)

/-- At q=(1,1,s), r=(s,0,2), the only variation killing the first
two observations and the three separated numerators is axial rotation.
The separation by continuation around distinct roots is on paper. -/
theorem axial (a b c d u v w x y z : ℝ)
    (q : ∀ s, numerator 1 1 s 0 (a+b*s) (c+d*s) = 0)
    (r : ∀ s, numerator s 0 2 (u+v*s) (w+x*s) (y+z*s) = 0)
    (pair : ∀ s, numerator (s-1) (-1) (2-s) (u+v*s)
      (w+x*s-(a+b*s)) (y+z*s-(c+d*s)) = 0) :
    a = 0 ∧ b = -c ∧ d = 0 ∧ u = 0 ∧ v = 0 ∧
      w = -2*c ∧ x = 0 ∧ y = 0 ∧ z = 0 := by
  unfold numerator at q r pair
  have A : a = 0 := by linarith [q 0]
  have B : b = -c := by linarith [q 1,q (-1)]
  have D : d = 0 := by linarith [q 1,q (-1)]
  have U : u = 0 := by linarith [r 0]
  have V : v = 0 := by linarith [pair 1]
  have Y : y = 0 := by linarith [r 1,r (-1)]
  have Z : z = 0 := by linarith [r 1,r (-1)]
  have W : w = -2*c := by linarith [pair 0]
  exact ⟨A,B,D,U,V,W,by linarith [pair (-1)],Y,Z⟩

end ThreeBody.FixedLabel
