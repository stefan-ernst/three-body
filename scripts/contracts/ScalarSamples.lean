import ThreeBody.ScalarSamples
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Review.Samples
open Set ThreeBody.ScalarSamples

abbrev X := Fin 12 → ℝ
abbrev Invariants := Fin 4 → ℝ
abbrev Data := Invariants × (Fin 9 → ℝ)
abbrev Jet := X → ℕ → ℝ → ℝ

-- Work inside a common short-flight domain. Only one good phase is given.
theorem shifts {D : Set X} {K : Set D} (compact : IsCompact K)
    (flow : D → ℝ → D) (den : D → ℝ) (cont : Continuous den)
    (minimal : ∀ x ∈ K, K ⊆ closure (range (flow x)))
    (hit : ∃ y ∈ K, den y ≠ 0)
    (an : ∀ x ∈ K, AnalyticOnNhd ℝ (fun t => den (flow x t)) univ)
    (s : ℚ) (hs : 0 < s)
    (short : ∀ n : ℕ, Continuous fun x => den (flow x (s*(1/2:ℝ)^n))) :
    ∃ (U : Finset ℕ) (a : ℝ) (V : Set D),
      0 < a ∧ IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, ∃ i ∈ U, 4*a < |den (flow x (s*(1/2:ℝ)^i))| := by
  obtain ⟨y,hy,good⟩ := hit
  exact analytic_window compact ⟨y,hy⟩ flow den cont
    ⟨y,good,fun x hx => minimal x hx hy⟩ an (by exact_mod_cast hs : (0:ℝ) < s) short

def diff (h : ℝ) (k : ℕ) (f : ℝ → ℝ) :=
  ((fun (g : ℝ → ℝ) t => (g (t+h) - g t)/h)^[k] f) 0

def exactJet (I : Invariants) (f : Jet) (x : X) : Data :=
  (I, fun k => f x k.val 0)

def proxy (h : ℝ) (I : Invariants) (raw : ℝ → ℝ) (j : ℕ) : Data :=
  (I, fun k => diff h k.val (fun t => raw (j*h+t)))

def bias (h : ℝ) (f : Jet) (x : X) : Data :=
  (0, fun k => diff h k.val (f x 0) - f x k.val 0)

private theorem scaled {L b : ℝ} (hl : 0 < L) (hb : 0 ≤ b) (w : Data)
    (left : L * ‖w.1‖ ≤ b) (right : ∀ k, L * |w.2 k| ≤ b) : L * ‖w‖ ≤ b := by
  rw [mul_comm,← le_div_iff₀ hl,Prod.norm_def]
  refine max_le ((le_div_iff₀ hl).mpr (by rwa [mul_comm]))
    ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => (le_div_iff₀ hl).mpr ?_)
  rw [Real.norm_eq_abs,mul_comm]
  exact right k

-- The assumptions on the short flights are about true time derivatives,
-- not the invertibility or accuracy of the sampled observation map.
set_option maxHeartbeats 1000000 in
theorem recover (h a L r B δ e : ℝ) (hh : 0 < h) (ha : 0 < a) (hl : 0 < L)
    (hr : r ≤ 1) (hb : 0 ≤ B) (he : 0 ≤ e) (small : 8*e ≤ r)
    (mesh : ∀ k : Fin 9, L * (B * (k.val*h)) ≤ r/4)
    (guard : ∀ k : Fin 9, L * ((2/h)^k.val * δ) ≤ e)
    (U : Finset ℕ) (x : ℕ → X) (f : Jet) (I measured : Invariants) (raw : ℝ → ℝ)
    (integrals : L * ‖measured - I‖ ≤ e)
    (samples : ∀ j ∈ U, ∀ l : ℕ, l ≤ 8 → |raw (j*h+l*h) - f (x j) 0 (l*h)| ≤ δ)
    (jets : ∀ j ∈ U, ∀ z, ‖z - x j‖ ≤ r → ∀ k < 8, ∀ t ∈ Icc 0 (8*h),
      HasDerivAt (f z k) (f z (k+1) t) t)
    (speed : ∀ j ∈ U, ∀ k : Fin 9, ∀ t ∈ Icc 0 (k.val*h),
      |f (x j) k.val t - f (x j) k.val 0| ≤ B*t)
    (variation : ∀ j ∈ U, ∀ z, ‖z - x j‖ ≤ r → ∀ k : Fin 9, ∀ t ∈ Icc 0 (k.val*h),
      |(f z k.val t - f (x j) k.val t) - (f z k.val 0 - f (x j) k.val 0)| ≤
        B * ‖z - x j‖ * t)
    (P : Data → X) (Q : Data → ℝ)
    (identity : ∀ j ∈ U, P (exactJet I f (x j)) = Q (exactJet I f (x j)) • x j)
    (hit : ∃ j ∈ U, 4*a ≤ |Q (exactJet I f (x j))|)
    (poly : ∀ j ∈ U, ∀ w, L * ‖w - exactJet I f (x j)‖ ≤ r →
      ‖P w - P (exactJet I f (x j))‖ + |Q w - Q (exactJet I f (x j))| * (1 + ‖x j‖) ≤
        a * (L * ‖w - exactJet I f (x j)‖))
    (i : ℕ) (hi : i ∈ U)
    (win : ∀ j ∈ U, |Q (proxy h measured raw j)| ≤ |Q (proxy h measured raw i)|)
    (z : ℕ → X)
    (seed : let v := proxy h measured raw i
            z 0 = (Q v)⁻¹ • P v)
    (update : ∀ n, ‖z n - x i‖ ≤ r →
      let w := proxy h measured raw i - bias h f (z n)
      ‖z (n+1) - (Q w)⁻¹ • P w‖ ≤ e) :
    2*a ≤ |Q (exactJet I f (x i))| ∧
      ∀ n, ‖z n - x i‖ ≤ (r/2)/2^n + 4*e ∧ ‖z n - x i‖ ≤ r := by
  have zero : 0 ≤ r := by linarith
  have jet : ∀ j ∈ U, ∀ z, ‖z - x j‖ ≤ r → ∀ k : Fin 9,
      ∀ l < k.val, ∀ t ∈ Icc 0 (k.val*h), HasDerivAt (f z l) (f z (l+1) t) t := by
    intro j hj y hy k l hlt t ht
    have hk : (k.val:ℝ) ≤ 8 := by exact_mod_cast (show k.val ≤ 8 by omega)
    exact jets j hj y hy l (by omega) t
      ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_right hk hh.le)⟩
  refine correct ha hr hl.le he small U x (fun j => exactJet I f (x j))
    (proxy h measured raw) P Q (bias h f) identity hit poly ?_ ?_ ?_ i hi win z seed update
  · intro j hj
    apply scaled hl (by positivity) _ (by simp [bias]; positivity)
    intro k
    obtain ⟨t,ht,eq⟩ := intermediate hh k.val (f (x j)) (jet j hj _ (by simp [zero]) k)
    change L * |reading h k.val (f (x j) 0) - f (x j) k.val 0| ≤ _
    rw [eq]
    exact (mul_le_mul_of_nonneg_left
      ((speed j hj k t ht).trans (mul_le_mul_of_nonneg_left ht.2 hb)) hl.le).trans (mesh k)
  · intro j hj
    apply scaled hl he _ (by simpa [proxy,bias,exactJet] using integrals)
    intro k
    have err := noise hh k.val (fun t => raw (j*h+t)) (f (x j) 0)
      (fun l hlt => samples j hj l (by omega))
    simp only [proxy,bias,exactJet,Prod.snd_sub,Pi.sub_apply]
    rw [sub_right_comm,sub_sub_sub_cancel_right]
    exact (mul_le_mul_of_nonneg_left err hl.le).trans (guard k)
  · intro j hj y hy
    apply scaled hl (by positivity) _ (by simp [bias]; positivity)
    intro k
    have err := secant hh k.val (f y) (f (x j)) (jet j hj y hy k)
      (jet j hj _ (by simp [zero]) k) (variation j hj y hy k) (by positivity)
    refine (mul_le_mul_of_nonneg_left err hl.le).trans ?_
    calc
      _ = L * (B * (k.val*h)) * ‖y - x j‖ := by ring
      _ ≤ (1/2) * ‖y - x j‖ :=
        mul_le_mul_of_nonneg_right (by linarith [mesh k]) (norm_nonneg _)
      _ = _ := by ring

-- Only a fixed short backward map to all 18 centered entries remains.
theorem answer (p c : ℕ) (r M : ℝ) (hr : r ≤ 1) (hm : 0 ≤ M) (hc : 5*M+1 ≤ 2^c)
    (x z : X) (back : X → EuclideanSpace ℝ (Fin 18)) (out : EuclideanSpace ℝ (Fin 18))
    (close : ‖z - x‖ ≤ (r/2)/2^(p+c) + 4*(1/2^(p+c)))
    (localBound : ‖back z - back x‖ ≤ M * ‖z - x‖)
    (rounded : ‖out - back z‖ ≤ 1/2^(p+c)) : ‖out - back x‖ ≤ 1/2^p := by
  have b : ‖z - x‖ ≤ 5/2^(p+c) := by
    refine close.trans ?_
    rw [← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  calc
    _ ≤ ‖out - back z‖ + ‖back z - back x‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ 1/2^(p+c) + M * (5/2^(p+c)) :=
      add_le_add rounded (localBound.trans (mul_le_mul_of_nonneg_left b hm))
    _ = (5*M+1)/2^(p+c) := by ring
    _ ≤ 2^c/2^(p+c) := div_le_div_of_nonneg_right hc (by positivity)
    _ = _ := by rw [pow_add,div_mul_eq_div_div_swap,div_self (by positivity)]

end Review.Samples
