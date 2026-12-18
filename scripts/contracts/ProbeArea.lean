import ThreeBody.EndpointArea

namespace Review
open Set ThreeBody

-- A single physical output component as a function of two launch
-- increments. The four enclosure errors are independent. Existence
-- of these enclosures at polynomial cost is a paper theorem.
theorem mixed_readout (f p w : ℝ → ℝ → ℝ) (r δ b : ℝ) (hr : 0 < r)
    (df : ∀ s ∈ Icc 0 r, ∀ t ∈ Icc 0 (r^2), HasDerivAt (fun u => f u t) (p s t) s)
    (dp : ∀ s ∈ Icc 0 r, ∀ t ∈ Icc 0 (r^2), HasDerivAt (p s) (w s t) t)
    (variation : ∀ s ∈ Icc 0 r, ∀ t ∈ Icc 0 (r^2), |w s t - w 0 0| ≤ b)
    (x y z u : ℝ) (hx : |x - f r (r^2)| ≤ δ) (hy : |y - f r 0| ≤ δ)
    (hz : |z - f 0 (r^2)| ≤ δ) (hu : |u - f 0 0| ≤ δ) :
    |((x-y) - (z-u))/r^3 - w 0 0| ≤ 4*δ/r^3 + b := by
  have samples : ‖((x-y) - (z-u)) - ((f r (r^2) - f r 0) - (f 0 (r^2) - f 0 0))‖ ≤
      r^3 * (4*δ/r^3) := by
    rw [Real.norm_eq_abs,mul_div_cancel₀ _ (by positivity : r^3 ≠ 0)]
    rw [abs_le] at *
    constructor <;> linarith
  have est := EndpointArea.mixed hr df dp (b := b)
    (fun s hs t ht => by simpa using variation s hs t ht) samples
  simpa only [Real.norm_eq_abs, smul_eq_mul, div_eq_inv_mul] using est

-- The hypotheses include a nonzero mixed derivative, even for very
-- thin rectangles and a perturbed upper-right sample.
theorem bilinear_probe (r x δ : ℝ) (hr : 0 < r) (hx : |x-r^3| ≤ δ) :
    |x/r^3 - 1| ≤ 4*δ/r^3 := by
  have hd := (abs_nonneg _).trans hx
  simpa using mixed_readout (fun s t => s*t) (fun _ t => t) (fun _ _ => 1) r δ 0 hr
    (fun s _ t _ => by simpa using (hasDerivAt_id' s).mul_const t)
    (fun _ _ t _ => hasDerivAt_id' t) (by simp)
    x 0 0 0 (by rwa [show r*r^2 = r^3 by ring]) (by simpa) (by simpa) (by simpa)

end Review
