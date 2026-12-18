module

public import ThreeBody.Recenter
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-132. Real energy leaf, complex opposite modes in slow time,
rounded finite sections and arbitrary constrained joins. -/
@[expose] public noncomputable section
namespace ThreeBody.KickWindow
open Set Metric

section Shell
variable {r u z w d : ℝ → ℝ} {s : ℝ}

def energy (r u w d : ℝ) :=
  u^2 + w^2/21 + (1 - 1/r)^2 + 4/7*(1/r - 1/d)

/-- `r` is half the base, `d` is a leg, `z` is the relative height.
Time and angular momentum are in the TB-122 units. -/
theorem conserved (hr : 0 < r s) (hd : 0 < d s)
    (dr : HasDerivAt r (u s) s) (dz : HasDerivAt z (w s) s)
    (du : HasDerivAt u (1/r s^3 - 5/(7*r s^2) - 2*r s/(7*d s^3)) s)
    (dw : HasDerivAt w (-6*z s/d s^3) s)
    (leg : HasDerivAt d ((r s*u s+z s*w s)/d s) s) :
    HasDerivAt (fun t => energy (r t) (u t) (w t) (d t)) 0 s ∧
    HasDerivAt (fun t => d t^2 - r t^2 - z t^2) 0 s := by
  have a := dr.inv hr.ne'
  have b := leg.inv hd.ne'
  constructor
  · simp only [energy, one_div]
    apply ((((du.pow 2).add ((dw.pow 2).div_const 21)).add
      ((a.const_sub 1).pow 2)).add ((a.sub b).const_mul (4/7))).congr_deriv
    dsimp
    field_simp [hr.ne',hd.ne']
    ring
  · apply (((leg.pow 2).sub (dr.pow 2)).sub (dz.pow 2)).congr_deriv
    field_simp
    ring

theorem shell {r u z w d e : ℝ} (he : 0 < e) (small : e ≤ 1/4)
    (hr : 0 < r) (hd : 0 < d) (leg : d^2 = r^2+z^2)
    (level : energy r u w d ≤ e^2/21) :
    |r-1| ≤ 2*e ∧ |u| ≤ e ∧ |z| ≤ 2*e ∧ |w| ≤ e := by
  have rd : r ≤ d := by nlinarith [sq_nonneg z]
  have gap := sub_nonneg.mpr (one_div_le_one_div_of_le hr rd)
  unfold energy at level
  have speed : |w| ≤ e := by nlinarith [sq_nonneg u, sq_nonneg (1-1/r), sq_abs w]
  have radial : |u| ≤ e := by nlinarith [sq_nonneg w, sq_nonneg (1-1/r), sq_abs u]
  have inv : |1-1/r| ≤ e := by nlinarith [sq_nonneg w, sq_nonneg u, sq_abs (1-1/r)]
  have low : 3/4 ≤ 1/r := by linarith [(abs_le.mp inv).2]
  have top : r ≤ 2 := by linarith [(le_div_iff₀ hr).mp low]
  have g : 1/r-1/d ≤ e^2/12 := by
    linarith [sq_nonneg u, sq_nonneg w, sq_nonneg (1-1/r)]
  have dl : 1/4 ≤ 1/d := by nlinarith
  have dt : d ≤ 4 := by linarith [(le_div_iff₀ hd).mp dl]
  refine ⟨?_, radial, ?_, speed⟩
  · rw [show r-1 = (1-1/r)*r by field_simp, abs_mul, abs_of_pos hr]
    exact (mul_le_mul inv top hr.le he.le).trans_eq (mul_comm _ _)
  · have h := mul_le_mul (mul_le_mul top dt hd.le (by norm_num))
      (show r+d ≤ 6 by linarith) (by positivity) (by norm_num)
    have m := mul_le_mul g h (by positivity) (by positivity)
    have eq : (1/r-1/d)*(r*d*(r+d)) = z^2 := by
      field_simp
      nlinarith
    nlinarith [sq_abs z]

/-- Exact clock defect. `a,b` are reciprocal lengths; after subtracting
two boundary derivatives only terms of second order in `a-1,u,a-b`
remain. No fast angle or period is needed. -/
theorem clock (r a b u z w e : ℝ) (ra : r*a = 1) (leg : (r^2+z^2)*b^2 = 1)
    (level : e^2 = 21*u^2+w^2+21*(1-a)^2+12*(a-b)) :
    a^2 - (1-e^2/14) - 2*(a^3-5/7*a^2-2/7*r*b^3) - (w^2-6*z^2*b^3)/14 =
      (a-1)^2*(1/2-2*a) + 3/2*u^2 +
      (-12*(a-1)*(a-b)+(12-9*r)*(a-b)^2+(3*r^2-4*r)*(a-b)^3)/7 := by
  have h : z^2*b^3 = b-r^2*b^3 := by linear_combination b*leg
  have k : r*b^3 = a^2-3*a*(a-b)+3*(a-b)^2-r*(a-b)^3 := by
    linear_combination (a^2-3*a*b+3*b^2)*ra
  have m : b-r^2*b^3 = 2*(a-b)-3*r*(a-b)^2+r^2*(a-b)^3 := by
    linear_combination (-r*a^2+3*r*a*b-3*r*b^2+2*a-3*b)*ra
  rw [level]
  linear_combination 3/7*h + 4/7*k + 3/7*m

end Shell

section Modes
variable {ι : Type*} {x y a b c : ι → ℝ → ℂ} {T A B L δ : ℝ}

/-- The unknown coefficient can couple *all* mode pairs. Only a
bound when all products are small is needed. The coordinate bounds
and the defect budget need only hold up to a putative first exit. -/
theorem modes (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (budget : T*(2*B*δ) ≤ 1)
    (ix : ∀ i, ‖x i 0‖ ≤ A) (iy : ∀ i, ‖y i 0‖ ≤ A)
    (dx : ∀ i t, t ∈ Icc 0 T → HasDerivAt (x i) (a i t*x i t+b i t) t)
    (dy : ∀ i t, t ∈ Icc 0 T → HasDerivAt (y i) (-a i t*y i t+c i t) t)
    (box : ∀ i t, t ∈ Ico 0 T → ‖x i t‖ ≤ B ∧ ‖y i t‖ ≤ B)
    (rem : ∀ i t, t ∈ Ico 0 T → ‖b i t‖ ≤ δ ∧ ‖c i t‖ ≤ δ)
    (rate : ∀ t, t ∈ Ico 0 T → (∀ i, ‖x i t*y i t‖ ≤ A^2+1) → ∀ i, ‖a i t‖ ≤ L) :
    ∀ i t, t ∈ Icc 0 T → ‖x i t*y i t‖ ≤ A^2+1 ∧
      ‖x i t‖ ≤ gronwallBound A L δ t ∧ ‖y i t‖ ≤ gronwallBound A L δ t := by
  have prod (i : ι) (t : ℝ) (ht : t ∈ Icc 0 T) : ‖x i t*y i t‖ ≤ A^2+1 := by
    refine (Recenter.displacement (x := fun s => x i s*y i s)
      (v := fun s => b i s*y i s + x i s*c i s) (d := A^2) (b := 2*B*δ)
      ?_ ?_ ?_ t ht).trans (add_le_add le_rfl
        ((mul_le_mul_of_nonneg_right ht.2 (by positivity)).trans budget))
    · intro s hs
      apply ((dx i s hs).fun_mul (dy i s hs)).congr_deriv
      ring
    · rw [norm_mul,sq]
      exact mul_le_mul (ix i) (iy i) (norm_nonneg _) hA
    · intro s hs
      obtain ⟨u,v⟩ := box i s hs
      obtain ⟨p,q⟩ := rem i s hs
      apply (norm_add_le ..).trans
      rw [norm_mul,norm_mul]
      linarith [mul_le_mul p v (norm_nonneg _) hδ, mul_le_mul u q (norm_nonneg _) hB]
  have gain (s : ℝ) (hs : s ∈ Ico 0 T) := rate s hs (fun j => prod j s (Ico_subset_Icc_self hs))
  intro i t ht
  refine ⟨prod i t ht, ?_, ?_⟩
  · have h := norm_le_gronwallBound_of_norm_deriv_right_le
      (fun s hs => (dx i s hs).continuousAt.continuousWithinAt)
      (fun s hs => (dx i s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (ix i) (K := L) (ε := δ) (fun s hs => (norm_add_le ..).trans (add_le_add
        ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (gain s hs i) (norm_nonneg _)))
        (rem i s hs).1)) t ht
    simpa using h
  · have h := norm_le_gronwallBound_of_norm_deriv_right_le
      (fun s hs => (dy i s hs).continuousAt.continuousWithinAt)
      (fun s hs => (dy i s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (iy i) (K := L) (ε := δ) (fun s hs => (norm_add_le ..).trans (add_le_add
        ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right
          ((norm_neg _).le.trans (gain s hs i)) (norm_nonneg _)))
        (rem i s hs).2)) t ht
    simpa using h

end Modes

section Jets
variable {R : Type*} [NormedRing R]

/-- The norm cap is on exact powers, not the rounded matrices. No
commutation of rounded approximations with the generator is assumed. -/
theorem squares (U V : ℕ → R) (n : ℕ) {M δ : ℝ}
    (hm : 1 ≤ M) (hd : 0 ≤ δ) (small : (2*M+2)^n*δ ≤ 1)
    (cap : ∀ j < n, ‖U j‖ ≤ M) (exactSq : ∀ j < n, U (j+1) = U j*U j)
    (start : ‖V 0-U 0‖ ≤ δ)
    (step : ∀ j < n, ‖V (j+1)-V j*V j‖ ≤ δ) :
    ‖V n-U n‖ ≤ (2*M+2)^n*δ := by
  induction n with
  | zero => simpa using start
  | succ n ih =>
    let d := (2*M+2)^n*δ
    have lo : δ ≤ d := le_mul_of_one_le_left hd (one_le_pow₀ (by linarith))
    have hi : d ≤ 1 := by
      rw [pow_succ', mul_assoc] at small
      exact (le_mul_of_one_le_left (hd.trans lo) (show 1 ≤ 2*M+2 by linarith)).trans small
    have diff := ih hi (fun j hj => cap j (Nat.lt_succ_of_lt hj))
      (fun j hj => exactSq j (Nat.lt_succ_of_lt hj)) (fun j hj => step j (Nat.lt_succ_of_lt hj))
    have u := cap n (Nat.lt_succ_self _)
    have v : ‖V n‖ ≤ M+1 := by linarith [norm_le_norm_sub_add (V n) (U n), diff.trans hi]
    rw [exactSq n (Nat.lt_succ_self _)]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (V n*V n) _).trans
    rw [show V n*V n-U n*U n = V n*(V n-U n)+(V n-U n)*U n by
      rw [mul_sub,sub_mul]; abel]
    apply (add_le_add (step n (Nat.lt_succ_self _)) (norm_add_le ..)).trans
    apply (add_le_add lo (add_le_add ((norm_mul_le ..).trans
      (mul_le_mul v diff (norm_nonneg _) (by linarith))) ((norm_mul_le ..).trans
      (mul_le_mul diff u (norm_nonneg _) (hd.trans lo))))).trans_eq
    unfold d
    rw [pow_succ]
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

open NormedSpace Filter Topology

/-- Exact identification of finite-section coefficients. Physical time
has been rescaled to [0,1], so the generator includes the signed date.
The overflow constant need not be cheap or uniform in the date. -/
theorem section_jet (A : E →L[ℝ] E) (f g : ℝ → ℂ → E) (q : ℕ) {C : ℝ}
    (eqn : ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ closedBall (0:ℂ) 1,
      HasDerivAt (fun s => f s z) (A (f t z) + g t z) t)
    (overflow : ∀ t ∈ Ico (0:ℝ) 1, ∀ z ∈ closedBall (0:ℂ) 1, ‖g t z‖ ≤ C*‖z‖^q)
    (hol : AnalyticOnNhd ℂ (f 1) (closedBall 0 1))
    (poly : AnalyticOnNhd ℂ (fun z => exp A (f 0 z)) (closedBall 0 1))
    (n : ℕ) (hn : n < q) :
    iteratedDeriv n (f 1) 0 = iteratedDeriv n (fun z => exp A (f 0 z)) 0 := by
  let U := fun t : ℝ => exp ((1-t) • A)
  have dU (t : ℝ) : HasDerivAt U (-(U t * A)) t := by
    simpa [U,Function.comp_def] using
      (hasDerivAt_exp_smul_const A (1-t)).scomp t ((hasDerivAt_id' t).const_sub 1)
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn U (Icc 0 1) from fun t _ => (dU t).continuousAt.continuousWithinAt)
  have kp : 0 ≤ K := (norm_nonneg _).trans (hK 0 (left_mem_Icc.mpr zero_le_one))
  let D := fun z => f 1 z - exp A (f 0 z)
  have bound (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 1) : ‖D z‖ ≤ K*(C*‖z‖^q) := by
    have d (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        HasDerivAt (fun s => U s (f s z)) (U t (g t z)) t := by
      apply ((dU t).clm_apply (eqn t ht z hz)).congr_deriv
      simp
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht => (d t ht).hasDerivWithinAt)
      (fun t ht => ((U t).le_opNorm _).trans
        (mul_le_mul (hK t (Ico_subset_Icc_self ht)) (overflow t ht z hz) (norm_nonneg _) kp))
      1 (right_mem_Icc.mpr zero_le_one)
    simpa [U,D] using h
  have hd : AnalyticOnNhd ℂ D (closedBall 0 1) := fun z hz => (hol z hz).sub (poly z hz)
  have zero : ‖PlanetaryBlocks.coeff D n‖ ≤ 0 := by
    have c : ContinuousAt (fun r : ℝ => K*C*r^(q-n)) 0 := by fun_prop
    have lim : Tendsto (fun r : ℝ => K*C*r^(q-n)) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_pow (show q-n ≠ 0 by omega)] using c.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    apply ge_of_tendsto lim
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with r hr
    have h := closedBall_subset_closedBall (x := (0:ℂ)) hr.2.le
    apply (PlanetaryBlocks.coefficient hr.1
      ((hd.differentiableOn.mono (closure_ball_subset_closedBall.trans h)).diffContOnCl)
      (M := K*(C*r^q)) (fun z hz => by
        simpa [mem_sphere_zero_iff_norm.mp hz] using bound z (h (sphere_subset_closedBall hz))) n).trans_eq
    rw [pow_sub₀ _ hr.1.ne' hn.le]
    ring
  have h0 := mem_closedBall_self (x := (0:ℂ)) zero_le_one
  have h := norm_le_zero_iff.mp zero
  rw [PlanetaryBlocks.coeff,smul_eq_zero] at h
  have van := h.resolve_left (by exact inv_ne_zero (by exact_mod_cast n.factorial_pos.ne'))
  unfold D at van
  rw [iteratedDeriv_fun_sub (hol 0 h0).contDiffAt (poly 0 h0).contDiffAt] at van
  exact sub_eq_zero.mp van

/-- Apply along the line from the circular origin to each
scaled starting displacement, keeping the orientation fixed. -/
theorem fit {f : ℂ → E} {M δ : ℝ} {v : E} {q : ℕ}
    (hol : DiffContOnCl ℂ f (ball 0 2)) (size : ∀ z ∈ sphere 0 2, ‖f z‖ ≤ M)
    (rounding : ‖v - ∑ n ∈ Finset.range q, PlanetaryBlocks.coeff f n‖ ≤ δ) :
    ‖v-f 1‖ ≤ δ + 2*M/2^q :=
  (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add rounding (PlanetaryBlocks.normal_tail hol size q))

end Jets

/-- The middle may be any shell state. Only the exact map has a
Lipschitz hypothesis. The polynomial row changes at each doubling. -/
theorem join {E : Type*} [MetricSpace E] {S : Set E} {F P Q : E → E}
    {x y z : E} {s L : ℝ} (hs : 0 ≤ s) (hl : 0 ≤ L)
    (hx : x ∈ S) (hy : y ∈ S) (stay : ∀ u ∈ S, F u ∈ S)
    (gain : ∀ u ∈ S, ∀ v ∈ S, dist (F u) (F v) ≤ L*dist u v)
    (fit : ∀ u ∈ S, dist (P u) (F u) ≤ s)
    (next : dist (Q x) (F (F x)) ≤ s)
    (a : dist (P x) y ≤ 37*s) (b : dist (P y) z ≤ 37*s) :
    dist (Q x) z ≤ 40*(L+1)*s := by
  have m : dist (F x) y ≤ 38*s := by
    linarith [dist_triangle (F x) (P x) y, dist_comm (F x) (P x), fit x hx]
  have n : dist (F y) z ≤ 38*s := by
    linarith [dist_triangle (F y) (P y) z, dist_comm (F y) (P y), fit y hy]
  have h := (gain (F x) (stay x hx) y hy).trans (mul_le_mul_of_nonneg_left m hl)
  linarith only [h,n,next,hs,mul_nonneg hl hs,dist_triangle (Q x) (F (F x)) z,
    dist_triangle (F (F x)) (F y) z]

end ThreeBody.KickWindow
