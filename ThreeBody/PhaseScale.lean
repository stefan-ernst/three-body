module

public import ThreeBody.PhaseDrift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A scale can be read from the launch, but it affects the clock as
well as the amplitude. Times here are physical times of the scaled
launch, not times of the reference orbit. -/
@[expose] public section
noncomputable section
namespace ThreeBody.PhaseDrift
open Set

variable {m : Body → ℝ} {x v : Path 3} {H a b t : ℝ}

def identify (p q : Triple) :=
  Real.sqrt (separation (p 0) (p 1) / separation (q 0) (q 1))

theorem recover (sol : Solves m (Ici 0) x v) (ha : 0 < a) :
    identify (x 0) (pos x a 0) = a := by
  have h := sol.apart 0 le_rfl 0 1 (by decide)
  rw [identify,pos,mul_zero,Spatial.scaled _ (by positivity : 0 < a^2),
    div_div_eq_mul_div,mul_div_cancel_left₀ _ h.ne',Real.sqrt_sq ha.le]

/-- Exact membership within the similarity family requires checking
all oriented initial coordinates after the single distance-ratio test. -/
theorem member (sol : Solves m (Ici 0) x v) (p w : Triple) :
    (∃ a > 0, p = pos x a 0 ∧ w = vel v a 0) ↔
    let a := identify (x 0) p
    0 < a ∧ p = (a^2)⁻¹ • x 0 ∧ w = a • v 0 := by
  constructor
  · rintro ⟨a,ha,rfl,rfl⟩
    rw [recover sol ha]
    simp [ha,pos,vel]
  · rintro ⟨ha,hp,hw⟩
    exact ⟨_,ha,by simpa only [pos,mul_zero] using hp,by simpa only [vel,mul_zero] using hw⟩

private theorem clock (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 2) (ht : 0 < t) :
    2*((b-a)*t) ≤ b^3*t-a^3*t ∧ b^3*t-a^3*t ≤ 12*((b-a)*t) := by
  have e : b^3*t-a^3*t = (a^2+a*b+b^2)*((b-a)*t) := by ring
  have d := mul_pos (sub_pos.mpr hab) ht
  rw [e]
  have a0 : 0 ≤ a := by linarith
  have b0 : 0 ≤ b := by linarith
  exact ⟨mul_le_mul_of_nonneg_right (by nlinarith) d.le,
    mul_le_mul_of_nonneg_right (by nlinarith) d.le⟩

namespace Safe
variable (s : Safe m x v H)
include s

theorem rate_pos : 0 < rate H := by
  have := s.hpos
  unfold rate width
  positivity

private theorem amplitude (ha : 1 ≤ a) (hab : a < b) (ht : 0 < t) :
    dist (b • v (a^3*t)) (vel v a t) ≤ (b-a)*H := by
  have a0 : 0 < a := by linarith
  rw [vel,dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hab)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hab.le)
  exact (pi_norm_le_iff_of_nonneg s.hpos.le).mpr fun i =>
    (pi_norm_le_iff_of_nonneg s.hpos.le).mpr fun k => s.speed _ (by positivity) i k

/-- Matching order in time and scale error. The lower estimate is for
the largest velocity-coordinate error, not for every observation. -/
theorem sensitivity (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 2)
    (ht : 1 ≤ t) (late : H ≤ rate H*t) (early : 12*((b-a)*t) ≤ lag H) :
    rate H*((b-a)*t) ≤ dist (vel v b t) (vel v a t) ∧
    dist (vel v b t) (vel v a t) ≤ (H+24*H^3)*((b-a)*t) := by
  have hp := s.hpos
  have tp : 0 < t := by linarith
  have ap : 0 < a := by linarith
  have bp := ap.trans hab
  have dp := sub_pos.mpr hab
  obtain ⟨lo,hi⟩ := clock ha hab hb tp
  have strict : a^3*t < b^3*t := by linarith [mul_pos dp tp]
  have past : 0 ≤ a^3*t := by positivity
  let w := b • v (a^3*t)
  have amp : dist w (vel v a t) ≤ (b-a)*H := s.amplitude ha hab tp
  have e : dist (vel v b t) w = b * dist (v (b^3*t)) (v (a^3*t)) := by
    rw [vel,dist_smul₀,Real.norm_eq_abs,abs_of_pos bp]
  constructor
  · obtain ⟨i,k,h⟩ := s.drift past strict (hi.trans early)
    have d : rate H*(b^3*t-a^3*t) ≤ dist (v (b^3*t)) (v (a^3*t)) :=
      h.trans ((dist_le_pi_dist (v (b^3*t) i) (v (a^3*t) i) k).trans
        (dist_le_pi_dist _ _ i))
    have f := (mul_le_mul_of_nonneg_left lo s.rate_pos.le).trans d
    have g : 2*(rate H*((b-a)*t)) ≤ dist (vel v b t) w := by
      rw [e]
      exact le_trans (by linarith only [f] : _ ≤ dist (v (b^3*t)) (v (a^3*t)))
        (le_mul_of_one_le_left dist_nonneg (ha.trans hab.le))
    linarith only [g,dist_triangle_right (vel v b t) w (vel v a t),amp,
      mul_le_mul_of_nonneg_left late dp.le]
  · have d : dist (v (b^3*t)) (v (a^3*t)) ≤ H^3*(b^3*t-a^3*t) := by
      have nn := mul_nonneg (pow_nonneg hp.le 3) (sub_nonneg.mpr strict.le)
      exact (dist_pi_le_iff nn).mpr fun i => (dist_pi_le_iff nn).mpr fun k =>
        s.upper past strict i k
    have g : dist (vel v b t) w ≤ 2*(H^3*(12*((b-a)*t))) := by
      rw [e]
      exact mul_le_mul hb (d.trans (mul_le_mul_of_nonneg_left hi (by positivity)))
        dist_nonneg (by norm_num)
    apply (dist_triangle _ w _).trans
    linarith only [amp,g,mul_le_mul_of_nonneg_left ht (mul_pos dp hp).le]

/-- Position error at the same physical time. This needs a bound on
absolute positions at the earlier reference date, unlike sensitivity. -/
theorem position {R : ℝ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 2)
    (ht : 1 ≤ t) (size : ‖x (a^3*t)‖ ≤ R) :
    dist (pos x b t) (pos x a t) ≤ (4*R+12*H)*((b-a)*t) := by
  have hp := s.hpos
  have tp : 0 < t := by linarith
  have ap : 0 < a := by linarith
  have bp := ap.trans hab
  have dp := sub_pos.mpr hab
  have rp := (norm_nonneg _).trans size
  obtain ⟨lo,hi⟩ := clock ha hab hb tp
  have strict : a^3*t < b^3*t := by linarith [mul_pos dp tp]
  have d : dist (x (b^3*t)) (x (a^3*t)) ≤ H*(b^3*t-a^3*t) := by
    have nn := mul_nonneg hp.le (sub_nonneg.mpr strict.le)
    exact (dist_pi_le_iff nn).mpr fun i => (dist_pi_le_iff nn).mpr fun k =>
      s.move (by positivity) strict i k
  have dec : (b^2)⁻¹ ≤ (a^2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ ap.le hab.le 2)
  have inv : (a^2)⁻¹ - (b^2)⁻¹ ≤ 4*(b-a) := by
    rw [show (a^2)⁻¹ - (b^2)⁻¹ = (b^2-a^2)/(a^2*b^2) by field_simp]
    apply (div_le_self (by nlinarith) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ ha) (one_le_pow₀ (ha.trans hab.le)))).trans
    nlinarith
  unfold pos
  apply (dist_triangle _ ((b^2)⁻¹ • x (a^3*t)) _).trans
  rw [dist_smul₀,Real.norm_of_nonneg (by positivity : 0 ≤ (b^2)⁻¹),dist_eq_norm
    ((b^2)⁻¹ • x (a^3*t)),← sub_smul,norm_smul,Real.norm_eq_abs,abs_of_nonpos
    (sub_nonpos.mpr dec),neg_sub]
  have e := mul_le_of_le_one_left (dist_nonneg (x:=x (b^3*t)) (y:=x (a^3*t)))
    (dec.trans (inv_le_one_of_one_le₀ (one_le_pow₀ ha)))
  have f := mul_le_mul inv size (norm_nonneg _) (by positivity)
  linarith only [d,e,f,mul_le_mul_of_nonneg_left hi hp.le,
    mul_le_mul_of_nonneg_left ht (mul_nonneg dp.le rp)]

/-- Transfer one approximate reference query at `b³ t` to the desired
launch of scale `a`, with `b` an upper rounding of `a`. Both the scale
and reference-state errors are charged. -/
theorem readout {R ε : ℝ} {p w : Triple} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2)
    (ht : 1 ≤ t) (late : H ≤ rate H*t) (early : 12*((b-a)*t) ≤ lag H)
    (size : ‖x (a^3*t)‖ ≤ R)
    (px : dist p (x (b^3*t)) ≤ ε) (wv : dist w (v (b^3*t)) ≤ ε) :
    dist ((b^2)⁻¹ • p) (pos x a t) ≤ ε + (4*R+12*H)*((b-a)*t) ∧
    dist (b • w) (vel v a t) ≤ 2*ε + (H+24*H^3)*((b-a)*t) := by
  have bp := ha.trans hab
  have bx : dist ((b^2)⁻¹ • p) (pos x b t) ≤ ε := by
    rw [pos,dist_smul₀,Real.norm_of_nonneg (by positivity : 0 ≤ (b^2)⁻¹)]
    exact (mul_le_of_le_one_left dist_nonneg (inv_le_one_of_one_le₀ (one_le_pow₀ bp))).trans px
  have bv : dist (b • w) (vel v b t) ≤ 2*ε := by
    rw [vel,dist_smul₀,Real.norm_of_nonneg (by linarith : 0 ≤ b)]
    exact mul_le_mul hb wv dist_nonneg (by norm_num)
  rcases hab.eq_or_lt with h|h
  · subst a
    simpa using And.intro bx bv
  exact ⟨(dist_triangle _ _ _).trans (add_le_add bx (s.position ha h hb ht size)),
    (dist_triangle _ _ _).trans (add_le_add bv (s.sensitivity ha h hb ht late early).2)⟩

end Safe
end ThreeBody.PhaseDrift
