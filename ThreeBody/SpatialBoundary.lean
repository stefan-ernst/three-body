module

public import ThreeBody.SpatialRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A two-speed slice with exact boundaries for the sufficient test.
Only time units vary; there is no optimization over reference frames. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Spatial.Slice
open Filter Set Topology

def launch (d w : ℝ) : Input :=
  ⟨![1/256,2/256,5/256],
    ![![-1,-1,0], ![1,-1,0], ![-1,1,0]],
    ![![-d,-d,-w], ![d,-d,-w], ![-d,d,w]]⟩

variable {d w s R : ℝ}

theorem transverse (d w : ℝ) :
    let a := launch d w
    dot (cross (a.p 1-a.p 0) (a.p 2-a.p 0)) (a.v 2-a.v 0) = 8*w := by
  simp [launch,cross,dot,Fin.sum_univ_three]
  ring

private theorem mass (d w s : ℝ) :
    (∑ i, ((launch d w).reclock s).m i) = (1/32)/s^2 := by
  simp [Input.reclock,launch,Fin.sum_univ_three]
  ring

private theorem at_scale (hs : 0 < s) :
    AtRate (launch d w) s R ↔
      0 < R ∧ (1/32)/s^2 < R^3/64 ∧ R < 2 ∧
        |d/s-5| < R/100 ∧ |w/s| < R/100 := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := h.test.gap 0 1 (by decide)
    refine ⟨h.test.radius,by rw [← mass d w]; exact h.test.small,?_,?_,?_⟩
    · fin_cases k <;> norm_num [Input.reclock,launch] at hk <;> linarith
    · simpa [Input.reclock,launch] using h.test.near 1 0
    · simpa [Input.reclock,launch] using h.test.near 2 2
  · rintro ⟨hr,hm,hg,hv,hw⟩
    refine ⟨hs,hr,?_,by rw [mass]; exact hm,?_,?_⟩
    · intro i
      fin_cases i <;> simp [Input.reclock,launch] <;> positivity
    · intro i j ij
      fin_cases i <;> fin_cases j <;> try contradiction
      all_goals first
        | (use 0; norm_num [Input.reclock,launch]; exact hg)
        | (use 1; norm_num [Input.reclock,launch]; exact hg)
    · intro i k
      rw [abs_lt] at hv hw
      fin_cases i <;> fin_cases k <;>
        simp [Input.reclock,launch,neg_div,abs_lt] <;> constructor <;> linarith

theorem fixed_rate (hs : 0 < s) :
    (∃ R, AtRate (launch d w) s R) ↔
      1/2 < s ∧ |d-5*s| < s/50 ∧ |w| < s/50 := by
  have m : (1/32)/s^2 < 2^3/64 ↔ 1/2 < s := by
    rw [div_lt_iff₀ (by positivity)]
    constructor <;> intro e
    · by_contra! h
      nlinarith
    · nlinarith
  have v (x : ℝ) : |x/s| < 2/100 ↔ |x| < s/50 := by
    rw [abs_div,abs_of_pos hs,div_lt_iff₀ hs]
    constructor <;> intro e <;> linarith
  have e : (d-5*s)/s = d/s-5 := by field_simp
  rw [← m,← v,← v,e]
  constructor
  · rintro ⟨R,h⟩
    obtain ⟨hr,hm,hg,hv,hw⟩ := (at_scale hs).mp h
    have := pow_lt_pow_left₀ hg hr.le (by decide : 3 ≠ 0)
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨hm,hv,hw⟩
    have c : Continuous (fun R : ℝ => R^3/64) := by fun_prop
    have l : Continuous (fun R : ℝ => R/100) := by fun_prop
    have b : ∀ᶠ R in 𝓝[<] (2:ℝ), AtRate (launch d w) s R := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 2),
        c.continuousWithinAt.tendsto.eventually_const_lt hm,
        l.continuousWithinAt.tendsto.eventually_const_lt hv,
        l.continuousWithinAt.tendsto.eventually_const_lt hw] with R h u a b
      exact (at_scale hs).mpr ⟨h.1,u,h.2,a,b⟩
    exact b.exists

theorem optimized :
    (∃ s R, AtRate (launch d w) s R) ↔ 249/100 < d ∧ 249*|w| < d := by
  constructor
  · rintro ⟨s,R,h⟩
    obtain ⟨a,b,c⟩ := (fixed_rate h.pos).mp ⟨R,h⟩
    rw [abs_lt] at b
    constructor <;> linarith
  · rintro ⟨a,b⟩
    obtain ⟨s,lo,hi⟩ := exists_between
      (show max (1/2) (max (50*|w|) (50*d/251)) < 50*d/249 by
        rw [max_lt_iff,max_lt_iff]; exact ⟨by linarith,by linarith,by linarith⟩)
    rw [max_lt_iff,max_lt_iff] at lo
    refine ⟨s,(fixed_rate (by linarith : 0 < s)).mpr ⟨lo.1,?_,by linarith⟩⟩
    rw [abs_lt]
    constructor <;> linarith

def threshold : ℝ := (7+5*Real.sqrt 2)/2048

-- Positive factors are kept on the left to make the sign test explicit.
theorem energy_curve (d w r : ℝ) (hs : 0 < s) :
    64*s^4 * (((launch d w).reclock s).deform r).E =
      r * (2*(5*s*(1-r)+r*d)^2 + (r*w)^2 - r*threshold) := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have side : Real.sqrt 4 = 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  have diag : Real.sqrt 8 = 2*Real.sqrt 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)]; nlinarith
  have inv : (2*Real.sqrt 2)⁻¹ = Real.sqrt 2/4 := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith
  norm_num [Input.E,Input.deform,Input.reclock,energy,binding,dot,launch,Fin.sum_univ_three,
    separation,side,diag,inv,threshold]
  field_simp
  ring

theorem energy_sign :
    (launch d w).E < 0 ↔ 2*d^2+w^2 < threshold := by
  have e := energy_curve d w 1 (show (0:ℝ)<1 by norm_num)
  simp at e
  constructor <;> intro u <;> linarith

theorem slow (h : 2*d^2+w^2 < threshold) (hs : 0 < s) (Y : ℝ → ℂ → State) :
    ¬ Disk ((launch d w).reclock s) Y :=
  Input.negative (energy_sign.mpr h) hs Y

/-- Even a high-energy inward launch may cross negative energy at an
interior parameter. The clock can be chosen arbitrarily. -/
theorem inward (hd : d < 0) (hw : w^2 < threshold) (hs : 0 < s)
    (Y : ℝ → ℂ → State) : ¬ Disk ((launch d w).reclock s) Y := by
  intro h
  let r := 5*s/(5*s-d)
  have den : 0 < 5*s-d := by linarith
  have hr : r ∈ Ioo (0:ℝ) 1 := ⟨div_pos (by positivity) den,
    (div_lt_iff₀ den).mpr (by linarith)⟩
  have zero : 5*s*(1-r)+r*d = 0 := by unfold r; field_simp; ring
  have e := mul_nonneg (by positivity : 0 ≤ 64*s^4) (h.energy_path hr)
  rw [energy_curve d w r hs,zero] at e
  have u : r*w^2 < threshold :=
    (mul_le_of_le_one_left (sq_nonneg _) hr.2.le).trans_lt hw
  have neg := mul_neg_of_pos_of_neg hr.1 (sub_neg.mpr u)
  exact e.not_gt (mul_neg_of_pos_of_neg hr.1 (by nlinarith))

end ThreeBody.Spatial.Slice
