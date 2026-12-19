module

public import ThreeBody.PowerStability
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! TB-144. The physical-time quadrupole primitive and the accumulated
energy estimate. The force and frame bounds are in R7-burrau. -/
@[expose] public noncomputable section
namespace ThreeBody.BinaryMoment
open Set

/-- Test the symmetric tensor on two copies of an arbitrary fixed vector.
`A,B,e` are projections; `p,q` are the scalar frame coordinates. -/
def primitive (A B e p : ℝ) : ℝ :=
  -(A*B)/2 + 8/3*B*e + p*e^2 + p*A*e + p*A^2/6 + p*B^2/2

/-- Only the fast part of the derivative. The weight `1-q` is essential:
the mean is taken in physical time, not eccentric anomaly. -/
theorem fast {A B p : ℝ → ℝ} {t e q ω : ℝ}
    (dA : HasDerivAt A (ω*B t) t) (dB : HasDerivAt B (-ω*A t) t)
    (dp : HasDerivAt p (ω*q) t) (he : e = q*A t - p t*B t) :
    HasDerivAt (fun s => primitive (A s) (B s) e (p s))
      (ω*(1-q)*((A t-e)^2 - ((A t)^2+(B t)^2)/2 - 2*e^2)) t := by
  have h := ((((((dA.fun_mul dB).neg.div_const 2).fun_add
    ((dB.const_mul (8/3)).mul_const e)).fun_add (dp.mul_const (e^2))).fun_add
    ((dp.fun_mul dA).mul_const e)).fun_add ((dp.fun_mul (dA.pow 2)).div_const 6)).fun_add
    ((dp.fun_mul (dB.pow 2)).div_const 2)
  apply h.congr_deriv
  rw [he]
  simp only [Pi.pow_apply]
  ring

/-- `C` is specific energy minus the *exact* disturbing potential.
`X` is the instantaneous second moment; `M` its Kepler mean. The
right side uses only the uncancelled rates, not the drift of C. -/
theorem drift {ι : Type} [Fintype ι] {T : ℝ} (ht : 0 ≤ T)
    (C R g : ℝ → ℝ) (L X M F : ι → ℝ → ℝ)
    (work : ∀ s ∈ Icc 0 T,
      HasDerivAt C (R s - ∑ i, deriv (L i) s * X i s) s)
    (smooth : ∀ s ∈ Icc 0 T, ∀ i, DifferentiableAt ℝ (L i) s ∧
      DifferentiableAt ℝ (deriv (L i)) s ∧ DifferentiableAt ℝ (M i) s ∧
      DifferentiableAt ℝ (F i) s)
    (dg : ∀ s ∈ Icc 0 T, DifferentiableAt ℝ g s) (zero : 0 ≤ g 0)
    (res : ∀ s ∈ Icc 0 T, |R s + ∑ i, (L i s * deriv (M i) s +
      deriv (deriv (L i)) s * F i s +
      deriv (L i) s * (deriv (F i) s - X i s + M i s))| ≤ deriv g s) :
    let J := fun s => C s + ∑ i, (L i s * M i s + deriv (L i) s * F i s)
    |J T - J 0| ≤ g T := by
  intro J
  refine Escape.Power.growOn (f := fun s => J s - J 0) ht ?_
    (fun s hs => (dg s hs).hasDerivAt) (sub_self _) zero res
  intro s hs
  have d := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => by
    obtain ⟨dl, ddl, dm, df⟩ := smooth s hs i
    exact (dl.hasDerivAt.fun_mul dm.hasDerivAt).fun_add
      (ddl.hasDerivAt.fun_mul df.hasDerivAt))
    (A := fun i z => L i z * M i z + deriv (L i) z * F i z)
    (A' := fun i => (deriv (L i) s * M i s + L i s * deriv (M i) s) +
      (deriv (deriv (L i)) s * F i s + deriv (L i) s * deriv (F i) s))
  apply (((work s hs).fun_add d).sub_const (J 0)).congr_deriv
  rw [sub_add_eq_add_sub, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The phase budget needs the rate error integrated once and the
rotating frame error only at readout. It has no eccentricity denominator. -/
theorem mean {T ν₀ b d : ℝ} (ht : 0 ≤ T) (θ p ν P g : ℝ → ℝ)
    (start : θ 0 = 0) (zero : 0 ≤ g 0)
    (smooth : ∀ s ∈ Icc 0 T, DifferentiableAt ℝ θ s ∧
      DifferentiableAt ℝ p s ∧ DifferentiableAt ℝ g s)
    (rates : ∀ s ∈ Icc 0 T,
      |deriv p s - deriv θ s + ν s| + |ν s - ν₀| ≤ b + deriv g s)
    (frame : |p T - P (θ T)| ≤ d) :
    |θ T - P (θ T) - (ν₀*T - p 0)| ≤ d + b*T + g T := by
  have h : |θ T - p T - (ν₀*T - p 0)| ≤ b*T + g T := by
    refine Escape.Power.growOn (f := fun s => θ s - p s - (ν₀*s - p 0))
      (g := fun s => b*s + g s) (u := fun s => deriv θ s - deriv p s - ν₀)
      (v := fun s => b + deriv g s) ht ?_ ?_ (by simp [start]) (by simpa) ?_
    · intro s hs
      obtain ⟨a,c,_⟩ := smooth s hs
      simpa using (a.hasDerivAt.fun_sub c.hasDerivAt).fun_sub
        (((hasDerivAt_id' s).const_mul ν₀).sub_const (p 0))
    · intro s hs
      simpa using ((hasDerivAt_id' s).const_mul b).fun_add (smooth s hs).2.2.hasDerivAt
    · intro s hs
      apply le_trans _ (rates s hs)
      rw [show deriv θ s - deriv p s - ν₀ =
        -(deriv p s - deriv θ s + ν s) + (ν s - ν₀) by ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp h, abs_le.mp frame]

open Real

private theorem cube_order {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x^2-y^2)^3 ≤ (x^3-y^3)^2 := by
  have h : 0 ≤ y^2 * (x-y)^2 * (3*x^2 + 4*x*y + 2*y^2) := by positivity
  linarith only [h]

private theorem cube {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a-b|^3 ≤ (a^(3/2:ℝ)-b^(3/2:ℝ))^2 := by
  have root (x : ℝ) (hx : 0 ≤ x) : x^(3/2:ℝ) = (√x)^3 := by
    rw [sqrt_eq_rpow, ← rpow_mul_natCast hx]
    norm_num
  rw [root a ha, root b hb]
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    simpa [sq_sqrt ha, sq_sqrt hb] using cube_order (sqrt_nonneg a) (sqrt_nonneg b)
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), sub_sq_comm]
    simpa [sq_sqrt ha, sq_sqrt hb] using cube_order (sqrt_nonneg b) (sqrt_nonneg a)

private theorem radius_rate {r p : ℝ} (h : p^2 ≤ 2*r) :
    |p*(3/2)*r^((3/2:ℝ)-1)| ≤ √(9/2)*r := by
  have hr : 0 ≤ r := by linarith [sq_nonneg p]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, mul_pow, show (3/2:ℝ)-1 = 1/2 by norm_num,
    ← sqrt_eq_rpow, sq_sqrt hr, mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 9/2)]
  linarith only [mul_le_mul_of_nonneg_right h hr]

private theorem compare {T : ℝ} (ht : 0 ≤ T) (D P m : ℝ → ℝ)
    (dD : ∀ s, HasDerivAt D (P s) s) (dm : ∀ s, HasDerivAt m (D s) s)
    (h : ∀ s, P s ^ 2 ≤ 2*D s) :
    |D T-D 0|^3 ≤ 9/2*(m T-m 0)^2 := by
  have hr (s) : 0 ≤ D s := by linarith [h s, sq_nonneg (P s)]
  have a : |D T^(3/2:ℝ)-D 0^(3/2:ℝ)| ≤ √(9/2)*(m T-m 0) := by
    refine Escape.Power.growOn (f := fun s => D s^(3/2:ℝ)-D 0^(3/2:ℝ))
      (g := fun s => √(9/2)*(m s-m 0)) ht ?_ ?_ (sub_self _) (by simp)
      (fun s _ => radius_rate (h s))
    · exact fun s _ => ((dD s).rpow_const (Or.inr (by norm_num : (1:ℝ) ≤ 3/2))).sub_const _
    · exact fun s _ => ((dm s).sub_const _).const_mul _
  have b := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs, mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 9/2)] at b
  exact (cube (hr T) (hr 0)).trans b

def radius (p q z : ℝ) : ℝ := 1 + p*sin z - q*cos z
def clock (p q z : ℝ) : ℝ := z - p*cos z - q*sin z

private theorem ordered {p q x y : ℝ} (he : p^2+q^2 ≤ 1) (xy : x ≤ y) :
    |radius p q y - radius p q x|^3 ≤ 9/2*(clock p q y - clock p q x)^2 := by
  have d (s : ℝ) := (hasDerivAt_id' s).const_add x
  have a := compare (sub_nonneg.mpr xy) (fun s => radius p q (x+s))
    (fun s => p*cos (x+s) + q*sin (x+s)) (fun s => clock p q (x+s))
    (fun s => by
      apply ((((d s).sin.const_mul p).const_add 1).fun_sub ((d s).cos.const_mul q)).congr_deriv
      ring)
    (fun s => by
      apply (((d s).fun_sub ((d s).cos.const_mul p)).fun_sub ((d s).sin.const_mul q)).congr_deriv
      unfold radius
      ring)
    (fun s => by
      have norm : (p*cos (x+s) + q*sin (x+s))^2 + (radius p q (x+s)-1)^2 = p^2+q^2 := by
        unfold radius
        linear_combination (p^2+q^2) * sin_sq_add_cos_sq (x+s)
      linarith only [norm, he, sq_nonneg (radius p q (x+s))])
  simpa only [add_zero, add_sub_cancel] using a

/-- No minimum derivative, even when the model reaches zero separation. -/
theorem holder {p q : ℝ} (he : p^2+q^2 ≤ 1) (x y : ℝ) :
    |radius p q y - radius p q x|^3 ≤ 9/2*(clock p q y - clock p q x)^2 := by
  rcases le_total x y with h|h
  · exact ordered he h
  · rw [abs_sub_comm, sub_sq_comm]
    exact ordered he h

end ThreeBody.BinaryMoment
