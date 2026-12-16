module

public import ThreeBody.DeformFlow
public import ThreeBody.PowerLogJet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalize by U rather than the auxiliary 1+t of the disk proof.
The three zeroth-order lengths are constant after this normalization. -/
@[expose] public section
noncomputable section
namespace ThreeBody.Escape.Coupling.Deform
open Metric Filter Topology

abbrev Axis := V →L[ℂ] ℂ
abbrev xAxis : Axis := ContinuousLinearMap.fst ℂ ℂ ℂ
abbrev yAxis : Axis := ContinuousLinearMap.snd ℂ ℂ ℂ
def coord (p : Axis) : Scalar := fun t z => p (path t z) / U t
def radius : Scalar := fun t z => ↑(1+t:ℝ) / U t * L (pos (flow.v z) t)
def horizontal : Scalar := fun t z =>
  -1/4 * ((coord xAxis t z)⁻¹ * (coord xAxis t z)⁻¹) +
  -1 * (coord xAxis t z * ((radius t z)⁻¹ * (radius t z)⁻¹ * (radius t z)⁻¹))
def vertical : Scalar := fun t z =>
  -3 * (coord yAxis t z * ((radius t z)⁻¹ * (radius t z)⁻¹ * (radius t z)⁻¹))

theorem zero_mem : D ∈ 𝓝 (0:ℂ) := ball_mem_nhds _ (by norm_num)

theorem free_path {t : ℝ} (ht : 0 ≤ t) : path t 0 = (U t,U t) := by
  have v (s : ℝ) (hs : 0 ≤ s) : flow.v 0 s = (5,5) := by
    rw [flow.eqn (mem_of_mem_nhds zero_mem) hs]
    change launch 0 + prim (acc (w 0) (flow.v 0)) s = _
    simp [launch,w,prim,acc]
  have e : prim (flow.v 0) t = prim (fun _ => ((5,5):V)) t :=
    intervalIntegral.integral_congr fun s hs => v s (by
      rw [Set.uIcc_of_le ht] at hs; exact hs.1)
  rw [path,e,prim,intervalIntegral.integral_const,sub_zero]
  apply Prod.ext <;> simp [start,U,Complex.real_smul] <;> ring

theorem coord_zero (p : Axis) (hp : p start = 1) {t : ℝ} (ht : 0 ≤ t) :
    coord p t 0 = 1 := by
  rw [coord,free_path ht,show (U t,U t) = U t • start by simp [start],map_smul,hp]
  simp [div_self (nz ht)]

theorem coord_analytic (p : Axis) {t : ℝ} (ht : 0 ≤ t) :
    AnalyticAt ℂ (coord p t) 0 := by
  have h := p.differentiable.comp_differentiableOn (path_holo ht)
  exact (h.analyticAt zero_mem).div analyticAt_const (nz ht)

theorem radius_sq {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    radius t z * radius t z = coord xAxis t z * coord xAxis t z +
      coord yAxis t z * coord yAxis t z := by
  have eq : pos (flow.v z) t = (1+t)⁻¹ • path t z := rfl
  rw [← sq,radius,mul_pow,sqL,eq]
  change _ * (((1+t)⁻¹ • (path t z).1)^2+((1+t)⁻¹ • (path t z).2)^2) =
    (path t z).1 / U t * ((path t z).1 / U t) + (path t z).2 / U t * ((path t z).2 / U t)
  have h : (1:ℂ)+t ≠ 0 := by exact_mod_cast (show (1:ℝ)+t ≠ 0 by positivity)
  have := nz ht
  simp only [Complex.real_smul]
  push_cast
  field_simp

theorem radius_zero {t : ℝ} (ht : 0 ≤ t) : radius t 0 = ↑(Real.sqrt 2) := by
  have e : radius t 0 ^ 2 = (↑(Real.sqrt 2):ℂ)^2 := by
    rw [sq,radius_sq ht,coord_zero _ (by rfl) ht,coord_zero _ (by rfl) ht,
      ← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with h|h
  · exact h
  have b := ((flow.reg (mem_of_mem_nhds zero_mem)).safe t ht).root
  rw [radius,U,← Complex.ofReal_div] at h
  have s := congrArg Complex.re h
  rw [Complex.re_ofReal_mul,Complex.neg_re,Complex.ofReal_re] at s
  have : 0 < (1+t)/(1+5*t) := by positivity
  nlinarith [Real.sqrt_nonneg 2]

theorem radius_analytic {t : ℝ} (ht : 0 ≤ t) : AnalyticAt ℂ (radius t) 0 := by
  have p : DifferentiableOn ℂ (fun z => pos (flow.v z) t) D :=
    (path_holo ht).const_smul (1+t)⁻¹
  have l : DifferentiableOn ℂ (fun z => L (pos (flow.v z) t)) D := by
    intro z hz
    have h := ((flow.reg hz).safe t ht).r
    have s : legSq (pos (flow.v z) t) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (.inl (by linarith))
    exact (Complex.differentiableAt_sqrt s).comp_differentiableWithinAt z
      ((p.fst.pow 2).add (p.snd.pow 2) z hz)
  exact analyticAt_const.mul (l.analyticAt zero_mem)

theorem force_known {n : ℕ} (x : Known n (coord xAxis)) (y : Known n (coord yAxis)) :
    Known n horizontal ∧ Known n vertical := by
  have r := ((x.mul x).add (y.mul y)).root (g:=radius) (fun _ h => radius_analytic h)
    (c:=↑(Real.sqrt 2)) (Complex.ofReal_ne_zero.mpr (by positivity))
    sqrt_mem (fun _ h => radius_zero h) (fun _ h z => radius_sq h z)
  have a := x.inv one_ne_zero K.one_mem (fun _ h => coord_zero _ (by rfl) h)
  have b := r.inv (c:=↑(Real.sqrt 2)) (Complex.ofReal_ne_zero.mpr (by positivity))
    sqrt_mem (fun _ h => radius_zero h)
  have c := (b.mul b).mul b
  exact ⟨((Known.const n (-1/4) (K.div_mem (by simp) (by simp))).mul (a.mul a)).add
    ((Known.const n (-1) (by simp)).mul (x.mul c)),
    (Known.const n (-3) (by simp)).mul (y.mul c)⟩

def acceleration (z : ℂ) := acc (w z) (flow.v z)

theorem physical_force {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    acceleration z t = (w z * horizontal t z / U t^2,w z * vertical t z / U t^2) := by
  have e : pos (flow.v z) t = (1+t)⁻¹ • path t z := rfl
  have h : (1:ℂ)+t ≠ 0 := by exact_mod_cast (show (1:ℝ)+t ≠ 0 by positivity)
  have := nz ht
  apply Prod.ext <;> simp only [acceleration,acc,F,horizontal,vertical,coord,radius,e,
    Prod.smul_fst,Prod.smul_snd,Complex.real_smul,smul_eq_mul,
    show ∀ v, xAxis v = v.1 from fun _ => rfl,show ∀ v, yAxis v = v.2 from fun _ => rfl]
  all_goals
    push_cast
    simp only [div_eq_mul_inv,mul_inv,inv_inv,← inv_pow]
    field_simp
  ring

end ThreeBody.Escape.Coupling.Deform
