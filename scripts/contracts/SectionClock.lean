import ThreeBody.SectionClock

namespace Review.SectionClock
open ThreeBody.SectionClock Set

-- TB-151. Compare squared lengths for an arbitrary variable-speed
-- itinerary from a defect at the single fixed physical lag h.
theorem lengths (q τ a : ℝ → ℝ) (h c T A δ : ℝ)
    (hq : Continuous q) (time : 0 ≤ T) (hd : 0 ≤ δ) (room : δ*A*T ≤ 1/2)
    (dτ : ∀ s ∈ Icc 0 T, HasDerivAt τ (a s) s)
    (speed : ∀ s ∈ Icc 0 T, |a s| ≤ A) :
    let L := fun s => (∫ r in τ s..τ s+h, q r) + c^2
    (∀ s ∈ Icc 0 T, 0 ≤ L s) →
    (∀ s ∈ Icc 0 T, |q (τ s+h)-q (τ s)| ≤ δ * L s) →
    L T ≤ 2*L 0 ∧ L 0 ≤ 2*L T := by
  intro L
  have eq : L = fun s => energy q h c (τ s) := by
    funext s
    unfold L energy
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hq.intervalIntegrable 0 (τ s)) (hq.intervalIntegrable (τ s) (τ s+h))]
    ring
  rw [eq]
  exact comparison hq time hd room dτ speed

theorem angular (x y u v : ℝ → ℝ) (t p q a b : ℝ)
    (dx : HasDerivAt x p t) (dy : HasDerivAt y q t)
    (du : HasDerivAt u a t) (dv : HasDerivAt v b t)
    (nz : 0 < x t^2+y t^2)
    (rate : x t*q-y t*p = x t^2+y t^2)
    (lin : u t*q+x t*b-v t*p-y t*a = 2*(x t*u t+y t*v t)) :
    HasDerivAt (fun s => (x s*v s-y s*u s)/(x s^2+y s^2)) 0 t :=
  row dx dy du dv nz.ne' rate lin

theorem oscillator (w z k : ℝ) (nz : 0 < w^2+z^2) :
    (w*w-z*(-k*z))/(w^2+z^2) ∈ Icc (min 1 k) (max 1 k) :=
  vertical nz (min_le_left _ _) (min_le_right _ _) (le_max_left _ _) (le_max_right _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem delay (F : ℝ × ℝ → E) (R : ℝ → ℝ) (s d : ℝ)
    (B : ℝ × ℝ →L[ℝ] E) (u w : E) (P : E →L[ℝ] ℝ)
    (df : HasFDerivAt F B (s,R s)) (dr : HasDerivAt R d s)
    (phys : HasDerivAt (fun z => F (z,R s)) u s)
    (retimed : HasDerivAt (fun z => F (z,R z)) w s)
    (unit : P (B (0,1)) = 1) :
    w = u + d • B (0,1) ∧ d = P w - P u := by
  simpa only [unit,div_one] using shear P df dr phys retimed (by rw [unit]; exact one_ne_zero)

-- Error is in the requested physical output. No inverse speed bound or
-- reliable sign when a probe is close to the target.
omit [NormedSpace ℝ E] in
theorem endpoint (f g : ℝ → ℝ) (X Y : ℝ → E) (n : ℕ) (t e L H V r : ℝ)
    (hh : 0 ≤ H) (lo : f 0 ≤ t) (hi : t ≤ f H) (he : 0 ≤ e) (hl : 0 ≤ L)
    (err : ∀ x ∈ Icc 0 H, |g x - f x| ≤ e)
    (lip : ∀ x ∈ Icc 0 H, ∀ y ∈ Icc 0 H, f y - f x ≤ L*|y-x|)
    (hv : 0 ≤ V) (speed : ∀ x ∈ Icc 0 H, ‖X (f x) - X t‖ ≤ V*|f x-t|)
    (arc : ∀ x ∈ Icc 0 H, ‖Y x - X (f x)‖ ≤ r) :
    ‖Y (pick g t n 0 H) - X t‖ ≤ r + V*(e+L*H/2^n) := by
  obtain ⟨hx,ht⟩ := invert n hh lo hi he hl err lip
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (arc _ hx) ((speed _ hx).trans (mul_le_mul_of_nonneg_left ht hv)))

end Review.SectionClock
