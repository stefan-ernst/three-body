module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-98. Compress a long iterate to a shorter one, simultaneously
in values and first derivatives. These are existence estimates; no
list of visits or derivative probes is input to the predictor. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnRigidity

variable {X Y E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {B δ r e a : ℝ} {N L : ℕ}

/-- The representative is chosen at the launch only. Commutation
transfers the comparison to every other start with the same index. -/
theorem shorter (S : X → X) (x : X) (hn : N ≤ L)
    (net : ∀ y, ∃ i ≤ N, dist (S^[i] x) y ≤ δ) (hb : 0 ≤ B)
    (lip : ∀ k ≤ L, ∀ u v, dist (S^[k] u) (S^[k] v) ≤ B * dist u v)
    (k : ℕ) (hk : k ≤ L) :
    ∃ i ≤ N, ∀ y, dist (S^[k] y) (S^[i] y) ≤ 3*B*δ := by
  obtain ⟨i,hi,hx⟩ := net (S^[k] x)
  refine ⟨i,hi,fun y => ?_⟩
  obtain ⟨j,hj,hy⟩ := net y
  have c (b : ℕ) (h : b ≤ L) :
      dist (S^[b] (S^[j] x)) (S^[b] y) ≤ B*δ :=
    (lip b h _ _).trans (mul_le_mul_of_nonneg_left hy hb)
  have d : dist (S^[i] (S^[j] x)) (S^[k] (S^[j] x)) ≤ B*δ := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      Nat.add_comm i j, Nat.add_comm k j, Function.iterate_add_apply, Function.iterate_add_apply]
    exact (lip j (hj.trans hn) _ _).trans (mul_le_mul_of_nonneg_left hx hb)
  rw [dist_comm]
  apply (dist_triangle_left _ _ (S^[i] (S^[j] x))).trans
  linarith [c i (hi.trans hn),c k hk,dist_triangle (S^[i] (S^[j] x)) (S^[k] (S^[j] x)) (S^[k] y)]

/-- Compare two derivatives via first differences on an identical
chart segment. `e` bounds the unscaled remainder at each date. -/
theorem slope {u v p q f g : E} (hr : 0 < r)
    (base : dist u v ≤ δ) (shift : dist p q ≤ δ)
    (one : ‖p-u-r • f‖ ≤ e) (two : ‖q-v-r • g‖ ≤ e) :
    dist f g ≤ (2*δ+2*e)/r := by
  rw [le_div_iff₀ hr, mul_comm, dist_eq_norm, ← abs_of_pos hr, ← Real.norm_eq_abs,
    ← norm_smul]
  rw [dist_eq_norm] at base shift
  rw [show r • (f-g) = ((p-q)-(u-v)) - ((p-u-r • f)-(q-v-r • g)) by
    rw [smul_sub]; abel]
  apply (norm_sub_le _ _).trans
  linarith [norm_sub_le (p-q) (u-v), norm_sub_le (p-u-r • f) (q-v-r • g)]

/-- Descend through arbitrarily many horizons. The loss telescopes;
the final net consists of actual maps, not separate coordinate nets. -/
theorem descend {F : Type*} [PseudoMetricSpace F] (J : ℕ → Y → F)
    (size : ℕ → ℕ) (loss : ℕ → ℝ) (nonneg : ∀ n, 0 ≤ loss n)
    (step : ∀ n ≥ N, ∀ k ≤ size (n+1), ∃ i ≤ size n,
      ∀ y, dist (J k y) (J i y) ≤ loss n - loss (n+1))
    (n : ℕ) (hn : N ≤ n) (k : ℕ) (hk : k ≤ size n) :
    ∃ i ≤ size N, ∀ y, dist (J k y) (J i y) ≤ loss N := by
  suffices ∃ i ≤ size N, ∀ y, dist (J k y) (J i y) ≤ loss N - loss n by
    obtain ⟨i,hi,h⟩ := this
    exact ⟨i,hi,fun y => (h y).trans (sub_le_self _ (nonneg _))⟩
  induction n, hn using Nat.le_induction generalizing k with
  | base => exact ⟨k,hk,by simp⟩
  | succ n hn ih =>
    obtain ⟨j,hj,d⟩ := step n hn k hk
    obtain ⟨i,hi,h⟩ := ih j hj
    refine ⟨i,hi,fun y => (dist_triangle _ (J j y) _).trans ?_⟩
    linarith [d y,h y]

/-- Uniform modulus for every forward iterate, from a finite prefix.
No higher derivative, inverse bound or analyticity occurs here. -/
theorem modulus (S : X → X) (x : X) (B δ : ℕ → ℝ)
    (scale : ∀ n ≥ N, 0 ≤ B n ∧ 3*B n*δ n * (n+1:ℝ) * (n+2:ℝ) ≤ 1)
    (net : ∀ n ≥ N, ∀ y, ∃ i ≤ 2^n, dist (S^[i] x) y ≤ δ n)
    (lip : ∀ n ≥ N, ∀ k ≤ 2^(n+1), ∀ u v, dist (S^[k] u) (S^[k] v) ≤ B n * dist u v)
    (k : ℕ) (u v : X) :
    dist (S^[k] u) (S^[k] v) ≤ B N * dist u v + 2/(N+1:ℝ) := by
  let loss (n : ℕ) := 1/(n+1:ℝ)
  have step (n : ℕ) (hn : N ≤ n) (j : ℕ) (hj : j ≤ 2^(n+1)) :
      ∃ i ≤ 2^n, ∀ y, dist (S^[j] y) (S^[i] y) ≤ loss n - loss (n+1) := by
    obtain ⟨i,hi,d⟩ := shorter S x (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
      (net n hn) (scale n hn).1 (lip n hn) j hj
    refine ⟨i,hi,fun y => (d y).trans ?_⟩
    simp only [loss,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two]
    field_simp
    linarith [(scale n hn).2]
  have hk : k ≤ 2^(N+k) := le_trans (Nat.le_add_left _ _) (Nat.lt_two_pow_self).le
  obtain ⟨i,hi,d⟩ := descend (fun i => S^[i]) (fun n => 2^n) loss
    (fun n => by unfold loss; positivity) step (N+k) (by omega) k hk
  have h := lip N le_rfl i (hi.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) u v
  have du := d u
  have dv := d v
  unfold loss at du dv
  apply (dist_triangle _ (S^[i] u) _).trans
  rw [dist_comm] at dv
  rw [show 2/(N+1:ℝ) = 1/(N+1:ℝ) + 1/(N+1:ℝ) by ring]
  linarith [dist_triangle (S^[i] u) (S^[i] v) (S^[k] v)]

/-- Concrete C¹ prefix test. `u y` is a chart origin and `v n y`
its displaced point. Use zero displacement with derivative zero
to include a value-only probe if desired. -/
theorem jets (S : X → X) (x : X) (embed : X → E) (u : Y → X)
    (v : ℕ → Y → X) (J : ℕ → Y → E) (size : ℕ → ℕ)
    (B δ r e loss : ℕ → ℝ) (iso : ∀ a b, dist (embed a) (embed b) = dist a b)
    (nonneg : ∀ n, 0 ≤ loss n)
    (scale : ∀ n ≥ N, size n ≤ size (n+1) ∧ 0 ≤ B n ∧ 0 < r n ∧
      max (3*B n*δ n) ((2*(3*B n*δ n)+2*e n)/r n) ≤ loss n - loss (n+1))
    (net : ∀ n ≥ N, ∀ y, ∃ i ≤ size n, dist (S^[i] x) y ≤ δ n)
    (lip : ∀ n ≥ N, ∀ k ≤ size (n+1), ∀ a b, dist (S^[k] a) (S^[k] b) ≤ B n * dist a b)
    (rem : ∀ n ≥ N, ∀ k ≤ size (n+1), ∀ y,
      ‖embed (S^[k] (v n y)) - embed (S^[k] (u y)) - r n • J k y‖ ≤ e n)
    (n : ℕ) (hn : N ≤ n) (k : ℕ) (hk : k ≤ size n) :
    ∃ i ≤ size N, ∀ y, dist (S^[k] (u y)) (S^[i] (u y)) ≤ loss N ∧
      dist (J k y) (J i y) ≤ loss N := by
  let F (j : ℕ) (y : Y) := (S^[j] (u y), J j y)
  suffices ∃ i ≤ size N, ∀ y, dist (F k y) (F i y) ≤ loss N by
    simpa only [F, Prod.dist_eq, max_le_iff] using this
  refine descend F size loss nonneg ?_ n hn k hk
  intro m hm b h
  obtain ⟨hs,hb,hr,budget⟩ := scale m hm
  obtain ⟨i,hi,d⟩ := shorter S x hs (net m hm) hb (lip m hm) b h
  refine ⟨i,hi,fun y => ?_⟩
  rw [Prod.dist_eq]
  apply le_trans _ budget
  apply max_le_max (d (u y))
  exact slope hr ((iso _ _).trans_le (d (u y))) ((iso _ _).trans_le (d (v m y)))
    (rem m hm b h y) (rem m hm i (hi.trans hs) y)

/-- Apply a nonconstant character to a visit near its antipodal
level. A near-resonant step cannot reach that level quickly. -/
theorem divisor {z : ℂ} (unit : ‖z‖ = 1) (visit : ∃ i ≤ N, 1 ≤ ‖z^i-1‖) :
    1 ≤ N * ‖z-1‖ := by
  obtain ⟨i,hi,h⟩ := visit
  apply h.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (i:ℝ) ≤ N)
    (norm_nonneg (z-1)))
  clear hi h
  induction i with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, show z^j*z-1 = z^j*(z-1)+(z^j-1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_pow,unit,one_pow,Nat.cast_succ]
    linarith

/-- The lift average has only a boundary defect, not a sum of
per-iterate errors. `w` is the translation per unit of time. -/
theorem boundary (z : ℕ → E) (w : E) (N : ℕ) :
    (∑ i ∈ Finset.range N, (z (i+1) - (i:ℝ) • w)) -
      (∑ i ∈ Finset.range N, (z i - (i:ℝ) • w)) - (N:ℝ) • w =
      z N - z 0 - (N:ℝ) • w := by
  rw [← Finset.sum_sub_distrib]
  simp only [sub_sub_sub_cancel_right, Finset.sum_range_sub]

/-- Quadratic improvement absorbs a growing cost of solving the
cohomological equation, measured on a decreasing strip schedule. -/
theorem improve {cost err next : ℝ} (he : 0 ≤ err) (hc : cost ≤ Real.exp (a/2))
    (small : err ≤ Real.exp (-a)) (step : next ≤ cost * err^2) :
    next ≤ Real.exp (-(3/2*a)) := by
  apply step.trans
  apply (mul_le_mul hc (pow_le_pow_left₀ he small 2) (sq_nonneg _) (Real.exp_pos _).le).trans
  rw [sq, ← Real.exp_add, ← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

end ThreeBody.ReturnRigidity
