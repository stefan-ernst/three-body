import ThreeBody.KickReturn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Review.KickReturn
open ThreeBody.KickReturn Set

theorem signed (t : ℤ → ℝ) (zero : t 0 = 0) :
    (∃ C : ℝ, ∀ i k : ℤ, 0 < k →
      |(t (i+2*k)-t (i+k))-(t (i+k)-t i)| ≤ C) ↔
    (∃ r C : ℝ, ∀ i : ℤ, |t i-i*r| ≤ C) := by
  constructor
  · rintro ⟨C,h⟩
    have b (i k : ℤ) (hk : 0 < k) : |t (i+k)+t (i-k)-2*t i| ≤ C := by
      have z := h (i-k) k hk
      rw [show i-k+2*k = i+k by omega, sub_add_cancel] at z
      convert z using 2
      ring
    obtain ⟨r,hr⟩ := slope t C zero (by
      intro i k
      rcases lt_trichotomy k 0 with l|e|u
      · simpa [sub_eq_add_neg, add_comm] using b i (-k) (by omega)
      · have nn := (abs_nonneg _).trans (h 0 1 (by decide))
        simpa [e,two_mul] using nn
      · exact b i k u)
    exact ⟨r,C,hr⟩
  · rintro ⟨r,C,h⟩
    refine ⟨4*C,fun i k _ => ?_⟩
    have a := discrepancy t r C h (i+k) k
    rw [show i+k+k = i+2*k by omega, add_sub_cancel_right] at a
    convert a using 2
    ring

theorem observe (c s : ℝ) (unit : c^2+s^2 = 1) (hs : s ≠ 0) (hc : c ≠ 1) :
    (-s)*(c^2-s^2-c) - (c-1)*(s-2*c*s) ≠ 0 := by
  rw [(delays 0 0 c s unit).2]
  exact mul_ne_zero (mul_ne_zero two_ne_zero hs) (sub_ne_zero.mpr hc.symm)

theorem signal (a b c s : ℝ) (unit : c^2+s^2 = 1) :
    s^2*(a^2+b^2) ≤ 2*(b^2+(c*b-s*a)^2) :=
  projections a b c s unit

theorem normalized (w z D : ℝ) (pos : 0 < w^2+6*z^2*D^3) :
    let S := (w^2+z^2)/(w^2+6*z^2*D^3)
    w*(S*w)-z*(S*(-6*z*D^3)) = w^2+z^2 := vertical z w D pos

theorem volume (R D J L r z N B : ℝ)
    (rInv : R*r = 1) (dInv : D^2*(r^2+z^2) = 1) (nInv : J*N = 1) (bInv : L*B = 1) :
    (B*J*R^2*D^3*J^2*L^2)*(L*N*r^2*((r^2+z^2)*D)^3*N^2*B^2) = 1 :=
  graph R D J L r z N B rInv dInv nInv bInv

theorem curvature :
    let u : ℝ := -15/46
    let v : ℝ := 1275/368
    let U : ℝ := 498735/778688
    let V : ℝ := 10353285/12459008
    (u-v)*(v^2-V) + v*(U-V-v*(u-v)) = 62046675/24918016 := by
  convert bend.2 using 1
  norm_num

theorem closed (τ w F : ℕ → ℝ) (a b : ℝ) (m : ℕ)
    (law : ∀ i < m, τ i = a + b*w i + F (i+1) - F i) (same : F m = F 0) :
    ∑ i ∈ Finset.range m, τ i = m*a + b*∑ i ∈ Finset.range m, w i :=
  cycle τ w F a b m law same

theorem three (f g : ℝ → ℝ) (x h σ e : ℝ) (hh : 0 ≤ h)
    (first : ∀ y ∈ Icc (x-h) (x+h), HasDerivAt f (g y) y)
    (second : ∀ y ∈ Icc (x-h) (x+h), ∃ d, HasDerivAt g d y ∧ d ≤ -σ)
    (margin : 4*e < σ*h^2) :
    ¬ ∃ a b : ℝ, ∀ y ∈ ({x-h,x,x+h} : Set ℝ), |f y-(a+b*y)| ≤ e := by
  rintro ⟨a,b,fit⟩
  exact no_line f g x h σ e hh first second margin a b
    (fit _ (by simp)) (fit _ (by simp)) (fit _ (by simp))

end Review.KickReturn
