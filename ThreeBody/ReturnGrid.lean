module

public import ThreeBody.KickClock

/-! TB-219. Fixed-mass return flags. Keep both endpoint corrections in
the two oscillator estimates. The physical chart, asymptotic bounds and
the passage from circuits to the ordered grid are paper arguments. -/
@[expose] public noncomputable section
namespace ThreeBody.ReturnGrid
open Kick Complex Set

theorem corrected {d T ω k : ℝ} (pos : 0 ≤ d) (freq : |ω*k| ≤ 1)
    {u p r l : ℝ → ℂ} {J : ℝ → ℝ} (localRates : LocalRates d T ω u p r l J)
    (law : ∀ t ∈ Icc (0:ℝ) 1, r t + l t = ω * I * (p t - k*J t*u t)) :
    ‖(u 1 + d*p 1) - turn (T*ω*(1-k*d)) * (u 0 + d*p 0)‖ ≤
      4096 * |T| * d^2 := by
  let f (t : ℝ) := deriv u t - T*(ω*I*u t + d*r t) +
    d*(deriv p t - T*l t) + T*(ω*k:ℝ)*I*d*((1-J t)*u t + d*p t)
  apply transport (u := fun t => u t + d*p t) (f := f)
  · intro t ht
    obtain ⟨hu,hp,_⟩ := localRates t ht
    apply (hu.hasDerivAt.add (hp.hasDerivAt.const_mul (d:ℂ))).congr_deriv
    unfold f
    rw [show r t = _ from eq_sub_of_add_eq (law t ht)]
    push_cast
    ring
  · intro t ht
    obtain ⟨_,_,hu,hp,hj,hd,hl⟩ := localRates t ht
    have aux : ‖(1-J t:ℂ)*u t + d*p t‖ ≤ 100*d := by
      apply (norm_add_le ..).trans
      rw [norm_mul,norm_mul,← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,
        abs_sub_comm,norm_real,Real.norm_eq_abs,abs_of_nonneg pos]
      linarith [mul_le_mul hj hu (norm_nonneg _) (by positivity),
        mul_le_mul_of_nonneg_left hp pos]
    apply (norm_add_le ..).trans
    apply (add_le_add_left (norm_add_le ..) _).trans
    simp only [norm_mul,norm_real,Real.norm_eq_abs,norm_I,mul_one,abs_of_nonneg pos]
    have h := mul_le_mul (mul_le_of_le_one_right (abs_nonneg T) freq)
      (mul_le_mul_of_nonneg_left aux pos) (by positivity) (abs_nonneg T)
    rw [abs_mul] at h
    linarith [mul_le_mul_of_nonneg_left hl pos, show 0 ≤ |T| * d^2 by positivity]

-- The only surviving constant corrections at either vertical zero.
theorem ends (s : ℝ) (hs : s^2 = 1) :
    A 0 0 0 s = -27126/11327477 ∧ B 0 0 0 s = 0 ∧
    Z 0 0 0 s = 0 ∧ V 0 0 0 s = -465/5152*s := by
  simp only [A,B,Z,V,show s^4 = 1 by rw [show s^4 = (s^2)^2 by ring,hs]; norm_num,
    show s^3 = s by rw [show s^3 = s^2*s by ring,hs,one_mul]]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem forcedSplit (z v : ℝ) :
    forced z v = 6/161 * action z v - 6*z^2/322 := by
  unfold forced action
  ring

-- s + t√24 is an upper approximant; the next lower direction
-- (24t,s) provides the short displacement between residues.
theorem step (s t N : ℤ) (pell : s^2 - 24*t^2 = 1) :
    (5*s+24*t)^2 - 24*(s+5*t)^2 = 1 ∧
    (24*t*N+s)*s = 24*t*(s*N+t)+1 := by
  constructor <;> linarith

theorem address {p H a q : ℤ} (unit : p*q = a*H+1) (j k l : ℤ) :
    p*j = k + H*l → j = q*k + H*(q*l-a*j) := by
  intro eq
  linarith [congrArg (fun x => x*j) unit, congrArg (fun x => q*x) eq]

theorem slot {p H a q : ℤ} (unit : p*q = a*H+1) (k l : ℤ) :
    p*(H*l+q*k) = k + H*(p*l+a*k) := by
  linarith [congrArg (fun x => x*k) unit]

theorem block {H q k j l : ℤ} (eq : j = q*k + H*l)
    (small : 2*|q*k| < H) :
    H*(2*l-1) < 2*j ∧ 2*j < H*(2*l+1) := by
  have h := abs_le.mp (le_refl |q*k|)
  constructor <;> linarith

-- Near a hit, radial displacement is linear in the slow beat; the
-- vertical oscillation contributes a square. Combine the errors before
-- comparing to the integer lattice.
theorem read {x base amp u phase drift err : ℝ} {k l α β : ℤ}
    (scale : 0 < amp)
    (radial : |base-x - (phase^2+drift)| ≤ amp/16)
    (axial : |phase^2 - amp * (3*(k:ℝ)+1)^2| ≤ amp/16)
    (slow : |drift - amp * (α:ℝ) * l| ≤ amp/16)
    (target : |u - (base - amp * (β:ℝ))| ≤ amp/32)
    (sensor : |err| ≤ amp/32) :
    (|(x+err)-u| ≤ amp/3 ↔ (3*k+1)^2+α*l = β) ∧
    ((3*k+1)^2+α*l ≠ β → 2*amp/3 < |(x+err)-u|) := by
  let m := (3*k+1)^2+α*l-β
  have h : |u-(x+err)-amp*(m:ℝ)| ≤ amp/4 := by
    unfold m
    push_cast
    obtain ⟨_,_⟩ := abs_le.mp radial
    obtain ⟨_,_⟩ := abs_le.mp axial
    obtain ⟨_,_⟩ := abs_le.mp slow
    obtain ⟨_,_⟩ := abs_le.mp target
    obtain ⟨_,_⟩ := abs_le.mp sensor
    apply abs_le.mpr
    constructor <;> linarith
  have miss (hne : (3*k+1)^2+α*l ≠ β) : 2*amp/3 < |(x+err)-u| := by
    have big : (1:ℝ) ≤ |(m:ℝ)| := by
      have hne' : m ≠ 0 := sub_ne_zero.mpr hne
      have bound : 1 ≤ |m| := by
        have hm := abs_pos.mpr hne'
        omega
      exact_mod_cast bound
    have low := mul_le_mul_of_nonneg_left big scale.le
    rw [← abs_of_pos scale] at low
    rw [← abs_mul] at low
    linarith [abs_sub_abs_le_abs_sub (amp*(m:ℝ)) (u-(x+err)),
      abs_sub_comm (amp*(m:ℝ)) (u-(x+err)), abs_sub_comm u (x+err), le_abs_self amp]
  refine ⟨⟨fun he => by_contra fun hn => by linarith [miss hn],?_⟩,miss⟩
  intro eq
  rw [show m = 0 from sub_eq_zero.mpr eq,Int.cast_zero,mul_zero,sub_zero,abs_sub_comm] at h
  linarith

-- Discard the complementary phase arc without a Taylor approximation.
-- Square the small linear endpoint loss into the main term.
theorem localize {u x base y budget δ : ℝ}
    (model : y^2 ≤ base-x + budget + δ*|y|)
    (target : base-u ≤ budget) (hit : |u-x| ≤ budget) :
    y^2 ≤ 6*budget + δ^2 := by
  have h := sq_nonneg (|y|-δ)
  nlinarith [sq_abs y,(abs_le.mp hit).2]

-- One common half-width separates witness clusters. The nominal
-- center uses the middle label; the final offset includes rounding.
theorem window {c d j w : ℝ} (pos : 0 < w)
    (cluster : |j-c| ≤ 3*w) (apart : 32*w ≤ |c-d|) :
    |j-c| < 4*w ∧ 4*w < |j-d| := by
  have tr := abs_add_le (c-j) (j-d)
  rw [sub_add_sub_cancel,abs_sub_comm c j] at tr
  constructor <;> linarith

end ThreeBody.ReturnGrid
