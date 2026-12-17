module

public import ThreeBody.SpatialHours
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-56 / R6. Compare the pinned sphere meter to physical time.
`s` is the raw regularization parameter, not a physical date. The
perimeter floor and spectator momentum bound are explicit hypotheses. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Horizon.VirialClock

open Set

variable {M : Masses} {z : ℝ → Space.Phase} {p : Space.Phase}
  {e d b s u t L : ℝ}

def floor (M : Masses) (d : ℝ) := d^3 * min (c₁ M) (min (c₂ M) (c₃ M))

lemma floor_pos (M : Masses) (hd : 0 < d) : 0 < floor M d := by
  obtain ⟨ha,hb,hc⟩ := strengths M
  unfold floor
  positivity

/-- A lower bound which does not deteriorate as the shortest edge tends to zero. -/
theorem cancel_gap (hp : Valid M e p) (hv : 0 < vol p) (hd : 0 < d)
    (hr : 8*d ≤ R p) :
    floor M d ≤ R p * (vol p * edgePotential M p) := by
  rw [edge_product M hv]
  obtain ⟨h₁,h₂,h₃⟩ := (vol_pos p).mp hv
  obtain ⟨ha,hb,hc⟩ := strengths M
  let k := min (c₁ M) (min (c₂ M) (c₃ M))
  have hk : 0 < k := by unfold k; positivity
  have one : d ≤ R p := by linarith
  have item {x y c : ℝ} (hx : d ≤ x) (hy : d ≤ y) (hc' : k ≤ c) :
      d*d*k ≤ x*y*c :=
    mul_le_mul (mul_le_mul hx hy hd.le (hd.le.trans hx)) hc' hk.le
      (mul_nonneg (hd.le.trans hx) (hd.le.trans hy))
  rw [floor, show d^3 = d*(d*d) by ring, mul_assoc]
  refine mul_le_mul one ?_ (by change 0 ≤ d*d*k; positivity) (R_pos hv).le
  rcases le_total (r₂ p) d with h|h
  · obtain ⟨a,b⟩ := hp.clear₁ hd hr h
    exact (item a b (le_trans (min_le_right _ _) (min_le_left _ _))).trans
      (by linarith only [show 0 ≤ r₂ p*r₃ p*c₁ M by positivity,
        show 0 ≤ r₁ p*r₂ p*c₃ M by positivity])
  rcases le_total (r₃ p) d with g|g
  · obtain ⟨a,b⟩ := hp.clear₂ hd hr g
    exact (item a b (le_trans (min_le_right _ _) (min_le_right _ _))).trans
      (le_add_of_nonneg_left (by positivity))
  exact (item h g (min_le_left _ _)).trans
    (by linarith only [show 0 ≤ r₃ p*r₁ p*c₂ M by positivity,
      show 0 ≤ r₁ p*r₂ p*c₃ M by positivity])

def linear (M : Masses) (e d b : ℝ) (p : Space.Phase) :=
  slopeR M e d b * (scaleR M p + slopeR M e d b)

lemma linear_pos (H : Run M e z) (hd : 0 < d) :
    0 < linear M e d b (z 0) :=
  mul_pos (slope_pos M e b hd) (add_pos (scale_pos (H.valid 0)) (slope_pos M e b hd))

lemma size (H : Run M e z) (hd : 0 < d) (hu : 0 ≤ u)
    (ho : ∀ v ∈ Icc 0 u, Outside M d b (z v)) (hc : Clear z u) :
    sizeSq (z u) ≤ linear M e d b (z 0) * (1 + clock M e z u) := by
  refine (size_scale (H.valid u) hc hd (ho u ⟨hu,le_rfl⟩)).trans ?_
  rw [linear,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((scale_bound H hd hu ho le_rfl).trans ?_)
    (slope_pos M e b hd).le
  linarith only [slope_pos M e b hd, mul_nonneg (scale_pos (H.valid 0)).le (H.clock_nn hu)]

lemma height_cost (ht : 0 ≤ t) (hs : sizeSq p ≤ L*(1+t)) :
    (height p t)⁻¹ ≤ (L+2)*(1+t) := by
  rw [height,inv_inv]
  have h := sizeSq_nonneg p
  have h₁ : Real.sqrt (1+sizeSq p+t^2) ≤ 1 + sizeSq p + t := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [mul_nonneg h ht]⟩
  exact h₁.trans (by linarith)

lemma upper_rate (H : Run M e z) (hd : 0 < d) (hc : Clear z u)
    (hr : 8*d ≤ R (z u))
    (hh : (height (z u) (clock M e z u))⁻¹ ≤ L) :
    floor M d * reading M e z u ≤
      L^7 * (edgePotential M (z u) * tick M e (z u)) := by
  have h := cancel_gap (H.valid u) hc hd hr
  have h₁ := mul_le_mul_of_nonneg_right h (H.reading_pos u).le
  have he := scaleRate_mul M e (clock M e z u) (H.full u).1
  have he' : reading M e z u * R (z u) =
      β M e (z u) * ((height (z u) (clock M e z u))⁻¹)^7 := by
    rw [reading,inv_pow,← he]
    have := height_pos (z u) (clock M e z u)
    field_simp
  have hv : 0 ≤ edgePotential M (z u) := by
    obtain ⟨ha,hb,hc'⟩ := strengths M
    obtain ⟨ha',hb',hc''⟩ := (vol_pos _).mp hc
    unfold edgePotential
    positivity
  refine h₁.trans ?_
  rw [show R (z u) * (vol (z u) * edgePotential M (z u)) * reading M e z u =
    (reading M e z u * R (z u)) * (vol (z u) * edgePotential M (z u)) by ring,he']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (inv_nonneg.mpr (height_pos _ _).le) hh 7)
    (mul_nonneg hv (tick_nn _ _ _)))
  unfold tick
  exact le_of_eq (by ring)

/-- The virial primitive pays for the reciprocal distance at every visit.
The only interval data are a perimeter floor and a spectator bound. -/
theorem upper (H : Run M e z) (hd : 0 < d) (hs : 0 ≤ s)
    (ho : ∀ u ∈ Icc 0 s, Outside M d b (z u))
    (hr : ∀ u ∈ Icc 0 s, 8*d ≤ R (z u)) :
    let T := clock M e z s
    let A := linear M e d b (z 0)
    floor M d * meter M e z s ≤ ((A+2)*(1+T))^7 *
      (radial (z s) - 2*e*T - radial (z 0)) := by
  let C := (linear M e d b (z 0)+2)*(1+clock M e z s)
  have hA := linear_pos (b := b) H hd
  let f (u : ℝ) := C^7 * (radial (z u) - 2*e*clock M e z u) - floor M d * meter M e z u
  have cmp : f 0 ≤ f s := by
    apply (H.pieces s).compare le_rfl le_rfl hs
    · exact ((continuous_const.mul ((radial_continuous.comp H.full.cont).sub
        (continuous_const.mul H.clock_cont))).sub (continuous_const.mul H.meter_cont)).continuousOn
    intro u hu hc
    have hsz := size H hd hu.1.le (fun v hv => ho v ⟨hv.1,hv.2.trans hu.2.le⟩) hc
    have hh := (height_cost (H.clock_nn hu.1.le) hsz).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (H.increasing.monotone hu.2.le) 1)
        (by positivity))
    have hu' := upper_rate H hd hc (hr u (Ioo_subset_Icc_self hu)) hh
    refine ⟨_,sub_nonneg.mpr ?_,(((radial_rate H hc).sub
      ((H.clock_deriv u).const_mul (2*e))).const_mul (C^7)).sub
        ((H.meter_deriv u).const_mul (floor M d))⟩
    have he := (H.valid u).energyOf hc
    rw [Masses.energyOf,← (H.valid u).edgePotential_eq] at he
    rw [show M.spread (vel M (z u))/2+e = edgePotential M (z u)+2*e by linarith,add_mul,
      add_sub_cancel_right]
    exact hu'
  simp only [f,clock_zero,meter_zero,mul_zero,sub_zero] at cmp
  change floor M d * meter M e z s ≤ C^7 * _
  linarith only [cmp]

/-- An explicit eighth-power budget at an ordinary endpoint. -/
theorem eighth (H : Run M e z) (hd : 0 < d) (hs : 0 ≤ s) (hc : Clear z s)
    (ho : ∀ u ∈ Icc 0 s, Outside M d b (z u))
    (hr : ∀ u ∈ Icc 0 s, 8*d ≤ R (z u)) :
    let A := linear M e d b (z 0)
    floor M d * meter M e z s ≤
      (A+2)^7 * (A + 2*|e| + |radial (z 0)|) * (1+clock M e z s)^8 := by
  let A := linear M e d b (z 0)
  let T := clock M e z s
  have ht : 0 ≤ T := H.clock_nn hs
  have ha : 0 < A := linear_pos H hd
  have h : radial (z s) - 2*e*T - radial (z 0) ≤
      (A + 2*|e| + |radial (z 0)|)*(1+T) := by
    have h₁ : radial (z s) ≤ A*(1+T) := (radial_bound _).trans (size H hd hs ho hc)
    linarith only [h₁, mul_le_mul_of_nonneg_right (neg_le_abs e) ht, abs_nonneg e,
      neg_le_abs (radial (z 0)), mul_nonneg (abs_nonneg (radial (z 0))) ht]
  exact (upper H hd hs ho hr).trans
    ((mul_le_mul_of_nonneg_left h (show 0 ≤ ((A+2)*(1+T))^7 by positivity)).trans_eq
      (by dsimp only [A,T]; ring))

lemma lower_rate (H : Run M e z) (hu : 0 ≤ u) (hc : Clear z u)
    (hL : 0 < L) (hs : sizeSq (z u) ≤ L*(1+clock M e z u)) :
    (1+clock M e z u)^3 * tick M e (z u) ≤ 2^7 * L^4 * reading M e z u := by
  let T := clock M e z u
  let p := z u
  have ht : 0 ≤ T := H.clock_nn hu
  have hp := height_pos p T
  have hh : (1+T)*height p T ≤ 2 := by
    rw [height,← div_eq_mul_inv,div_le_iff₀ (by have := sizeSq_nonneg p; positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by have := sizeSq_nonneg p; positivity)]
    nlinarith [sizeSq_nonneg p,sq_nonneg (T-1)]
  obtain ⟨h₁,h₂,h₃⟩ := (vol_pos p).mp hc
  have hr : R p ≤ L*(1+T) := by
    refine le_trans ?_ hs
    unfold sizeSq
    linarith only [sq_nonneg ‖p.2.1‖,sq_nonneg ‖p.2.2.1‖,sq_nonneg ‖p.2.2.2‖]
  have hvol : vol p ≤ (L*(1+T))^3 := by
    unfold vol
    rw [pow_succ, pow_two]
    unfold R at hr
    gcongr <;> linarith
  have hprod := mul_le_mul hr hvol (show 0 ≤ vol p from le_of_lt hc) (by positivity)
  have hev : β M e p = reading M e z u * (R p * height p T ^ 7) :=
    (scaleRate_mul M e T (H.full u).1).symm
  change (1+T)^3 * (β M e p * vol p) ≤ _
  rw [hev]
  calc
    _ = ((1+T)^3 * height p T^7 * reading M e z u) * (R p * vol p) := by ring
    _ ≤ ((1+T)^3 * height p T^7 * reading M e z u) *
        (L*(1+T) * (L*(1+T))^3) :=
      mul_le_mul_of_nonneg_left hprod (by have := H.reading_pos u; positivity)
    _ = ((1+T)*height p T)^7 * L^4 * reading M e z u := by ring
    _ ≤ _ := by have := H.reading_pos u; gcongr

theorem lower (H : Run M e z) (hd : 0 < d) (hs : 0 ≤ s)
    (ho : ∀ u ∈ Icc 0 s, Outside M d b (z u)) :
    (1+clock M e z s)^4 - 1 ≤ 512 * linear M e d b (z 0)^4 * meter M e z s := by
  let L := linear M e d b (z 0)
  let f (u : ℝ) := 512 * L^4 * meter M e z u - (1+clock M e z u)^4
  have cmp : f 0 ≤ f s := by
    apply (H.pieces s).compare le_rfl le_rfl hs
    · exact ((continuous_const.mul H.meter_cont).sub
        ((continuous_const.add H.clock_cont).pow 4)).continuousOn
    intro u hu hc
    have hsz := size H hd hu.1.le (fun v hv => ho v ⟨hv.1,hv.2.trans hu.2.le⟩) hc
    have hl := lower_rate H hu.1.le hc (linear_pos H hd) hsz
    refine ⟨_,sub_nonneg.mpr ?_,((H.meter_deriv u).const_mul (512*L^4)).sub
      (((H.clock_deriv u).const_add 1).pow 4)⟩
    norm_num
    unfold L
    linarith only [hl]
  simp only [f,clock_zero,meter_zero,mul_zero,add_zero,one_pow,L] at cmp
  linarith only [cmp]

end ThreeBody.Space.Horizon.VirialClock
