import ThreeBody.BinaryClearance

namespace Review.BinaryClearance
open ThreeBody.BinaryClearance MeasureTheory Filter Set

-- TB-148. Require the entire signed interval, not just the mesh.
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set X)
  (a : X → ℝ → ℝ) (L C : ℝ)

theorem transverse (hL : 0 ≤ L) (hC : 0 ≤ C) (pos : 0 < μ S)
    (speed : ∀ x ∈ S, ∀ s t, |a x s - a x t| ≤ L * |s-t|)
    (vol : ∀ n : ℕ, ∀ t, μ {x ∈ S | a x t ≤ (L+1)/(2:ℝ)^n} ≤
      ENNReal.ofReal (C/((2:ℝ)^n)^3)) :
    ∀ᵐ x ∂μ, x ∈ S → ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ 2^n → 1/(2:ℝ)^n ≤ a x t := by
  simpa only [pow_one] using (clearance 1 hL hC pos speed
    (by simpa only [pow_one] using vol)).1

-- Here a is the amplitude in physical time. No lower clock bound,
-- independent draws or volume hypothesis on whole orbit segments.
theorem physical (clock : X → ℝ → ℝ) (b : ℕ)
    (hL : 0 ≤ L) (hC : 0 ≤ C) (pos : 0 < μ S)
    (speed : ∀ x ∈ S, ∀ s t, |a x s ^ 3 - a x t ^ 3| ≤ L * |s-t|)
    (vol : ∀ n : ℕ, ∀ t, μ {x ∈ S | a x t ^ 3 ≤ (L+1)/((2:ℝ)^n)^3} ≤
      ENNReal.ofReal (C/((2:ℝ)^n)^5))
    (upper : ∀ x ∈ S, ∀ s, |clock x s| ≤ 2^b * |s|) :
    ∃ k : ℕ, 0 < μ {x ∈ S | ∀ m : ℕ, ∀ t : ℝ, |t| ≤ 2^m →
      1/((2:ℝ)^(k+m))^2 ≤ a x t ^ 2 ∧
      1/((2:ℝ)^(k+m))^2 ≤ a x (clock x t) ^ 2} :=
  both a clock b hL hC pos speed vol upper

theorem compareClock (f g : ℝ → ℝ) (s t δ e l r T : ℝ) (st : s < t)
    (diff : ∀ z ∈ Icc s t, HasDerivAt f (g z) z)
    (floor : ∀ z ∈ Icc s t, δ ≤ g z)
    (left : |l-f s| ≤ e) (right : |r-f t| ≤ e) (room : 4*e < δ*(t-s)) :
    l + e < T ∨ T < r - e :=
  probe st diff floor left right room T

theorem divide (v w r q δ e M : ℝ) (hd : 0 < δ) (hr : δ ≤ r) (he : e ≤ δ/2)
    (ha : |v| ≤ M) (num : |w-v| ≤ e) (den : |q-r| ≤ e) :
    0 < q ∧ |w/q - v/r| ≤ 2*e/δ + 2*M*e/δ^2 :=
  velocity hd hr he ha num den

end Review.BinaryClearance
