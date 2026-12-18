module

public import SpatialKAM.PolarRay
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! TB-73 / TB-79. Split the inclination jet before differentiating.
The only eccentricity derivatives left act on a planar kernel. -/
@[expose] public noncomputable section
namespace SpatialKAM.RPS.Ray
open KAM.Planetary Set Real Filter Topology

def scale (I : Fast) := relativeCoeff (I 0) (I 1) 0

def drift (I : Fast) (z : Phase 3) (s : ℝ) :=
  let a := orbitalSpin I (s • z.1) (s • z.2)
  action (z.2 0,z.1 0) / (2 * I 0 * a 0) + action (z.2 1,z.1 1) / (2 * I 1 * a 1) -
    action (pole z) / (4 * a 0 * a 1)

def planarKernel (I : Fast) (z : Phase 3) (s : ℝ) (t : Fast) :=
  projections I z s t / (√(base I z s t))^3

def extra (I : Fast) (z : Phase 3) (s : ℝ) (t : Fast) :=
  let d := √(base I z s t)
  let D := √(tilted I z s t)
  drift I z s * planarKernel I z s t -
    2 * weight I z s t ^ 2 * (D + 2*d) / (D * d^3 * (D+d)^2)

def projectedMean (I : Fast) (z : Phase 3) (s : ℝ) :=
  SecularForm.avg (planarKernel I z s)

private theorem action_scale (u : Node) (s : ℝ) : action (s • u) = s^2 * action u := by
  simp only [action,sq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

private theorem scale_eq {I : Fast} {z : Phase 3} {s : ℝ}
    (hi : ∀ i, 0 < I i) (ha : ∀ i, 0 < orbitalSpin I (s • z.1) (s • z.2) i) :
    relativeCoeff (orbitalSpin I (s • z.1) (s • z.2) 0)
      (orbitalSpin I (s • z.1) (s • z.2) 1) (s • pole z) =
        scale I + s^2 * drift I z s := by
  let a := orbitalSpin I (s • z.1) (s • z.2)
  have aux (i : Fin 2) : 1 / (2*a i) = 1 / (2*I i) +
      s^2 * (action (z.2 i.castSucc,z.1 i.castSucc) / (2 * I i * a i)) := by
    have h : 0 < a i := ha i
    have := hi i
    field_simp
    have e : a i = I i - s^2 * action (z.2 i.castSucc,z.1 i.castSucc) := by
      rw [← action_scale]; rfl
    rw [e]; ring
  have split (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (u : Node) :
      relativeCoeff x y u = 1/(2*x) + 1/(2*y) - action u / (4*x*y) := by
    unfold relativeCoeff
    field_simp; ring
  have h0 : action 0 = 0 := by simp [action,sq]
  rw [scale, split _ _ (hi 0) (hi 1), split _ _ (ha 0) (ha 1), action_scale,h0]
  change 1 / (2*a 0) + 1 / (2*a 1) - _ = _
  rw [aux,aux]
  simp only [drift, Fin.castSucc_zero, show (1 : Fin 2).castSucc = 1 by rfl, a]
  ring

private theorem second_difference {d D : ℝ} (hd : 0 < d) (hD : 0 < D) (s w : ℝ)
    (he : D^2 = d^2 + 2*s^2*w) :
    2*w/(D*d*(D+d)) = w/d^3 - s^2*(2*w^2*(D+2*d)/(D*d^3*(D+d)^2)) := by
  have h : 2*s^2*w = (D-d)*(D+d) := by linarith
  have hs := add_pos hD hd
  field_simp
  linear_combination w * (D+2*d) * h

variable {l u I : Fast} {R : ℝ} (W : Window l u R) (hI : I ∈ box l u)
include W hI

theorem quotient_eq {z : Phase 3} {s : ℝ} (hz : s • z ∈ discs R) (t : Fast) :
    quotient I z s t = scale I * planarKernel I z s t + s^2 * extra I z s t := by
  obtain ⟨hd,hD⟩ := positive W hI hz t
  have he := scale_eq (fun i => (W.positive i).trans (hI i trivial).1) (inputs W hI hz t).1
  rw [quotient,second_difference (sqrt_pos.mpr hd) (sqrt_pos.mpr hD) s _ (by
    rw [sq_sqrt hd.le,sq_sqrt hD.le]; rfl)]
  simp only [extra,weight,he,planarKernel]
  ring

theorem smooth_kernels {z : Phase 3} {s : ℝ} (hz : s • z ∈ discs R) (t : Fast) :
    ContDiffAt ℝ 4 (Function.uncurry (planarKernel I z)) (s,t) ∧
    ContDiffAt ℝ 4 (Function.uncurry (extra I z)) (s,t) := by
  obtain ⟨ha,hp,hw,hd,hD⟩ := inputs W hI hz t
  obtain ⟨h,h'⟩ := positive W hI hz t
  have d := sqrt_pos.mpr h
  have D := sqrt_pos.mpr h'
  have hk : ContDiffAt ℝ 4 (Function.uncurry (planarKernel I z)) (s,t) :=
    hp.div (hd.pow 3) (pow_ne_zero _ d.ne')
  have hl : ContDiffAt ℝ 4 (fun x : ℝ × Fast => drift I z x.1) (s,t) := by
    have hi (i) := (W.positive i).trans (hI i trivial).1
    simp only [drift]
    refine ContDiffAt.sub (ContDiffAt.add (ContDiffAt.div contDiffAt_const ?_
      (mul_pos (mul_pos two_pos (hi 0)) (ha 0)).ne') (ContDiffAt.div contDiffAt_const ?_
      (mul_pos (mul_pos two_pos (hi 1)) (ha 1)).ne')) (ContDiffAt.div contDiffAt_const ?_
      (mul_pos (mul_pos (by norm_num) (ha 0)) (ha 1)).ne')
    all_goals unfold orbitalSpin action sq; fun_prop
  exact ⟨hk,(hl.mul hk).sub (((contDiffAt_const.mul (hw.pow 2)).mul
    (hD.add (contDiffAt_const.mul hd))).div ((hD.mul (hd.pow 3)).mul ((hD.add hd).pow 2))
      (mul_pos (mul_pos D (pow_pos d _)) (pow_pos (add_pos D d) _)).ne')⟩

theorem coeff_split (z : Phase 3) :
    coeff I z =ᶠ[𝓝 0] fun s =>
      scale I * projectedMean I z s + s^2 * SecularForm.avg (extra I z s) := by
  have ev : ∀ᶠ s : ℝ in 𝓝 0, s • z ∈ discs R :=
    (continuousAt_id.smul continuousAt_const).preimage_mem_nhds
      (by simpa using discs_nhds W.radius)
  filter_upwards [ev] with s hs
  have hk : Continuous (planarKernel I z s) := continuous_iff_continuousAt.mpr fun t =>
    (smooth_kernels W hI hs t).1.continuousAt.comp (f := fun t => (s,t))
      (continuousAt_const.prodMk continuousAt_id)
  have he : Continuous (extra I z s) := continuous_iff_continuousAt.mpr fun t =>
    (smooth_kernels W hI hs t).2.continuousAt.comp (f := fun t => (s,t))
      (continuousAt_const.prodMk continuousAt_id)
  rw [coeff,funext (quotient_eq W hI hs), SecularForm.avg_add
    (f := fun t => scale I * planarKernel I z s t) (g := fun t => s^2 * extra I z s t)
    ((continuous_const.mul hk).continuousOn.integrableOn_compact SecularForm.isCompact_cell)
    (continuous_const.mul he), SecularForm.avg_const_mul,SecularForm.avg_const_mul]
  rfl

theorem inclination_jet (z : Phase 3) :
    iteratedDeriv 2 (coeff I z) 0 / 2 =
      scale I * (iteratedDeriv 2 (projectedMean I z) 0 / 2) +
        SecularForm.avg (extra I z 0) := by
  have hf : ContDiffAt ℝ 2 (projectedMean I z) 0 :=
    (avg_smooth W (z := z) (f := planarKernel I z)
      fun _ hs t => (smooth_kernels W hI hs t).1).of_le (by norm_num)
  have hg : ContDiffAt ℝ 2 (fun s => SecularForm.avg (extra I z s)) 0 :=
    (avg_smooth W (z := z) (f := extra I z)
      fun _ hs t => (smooth_kernels W hI hs t).2).of_le (by norm_num)
  have hp : ContDiffAt ℝ 2 (fun s : ℝ => s^2) 0 := by fun_prop
  rw [(coeff_split W hI z).iteratedDeriv_eq 2,
    iteratedDeriv_fun_add (contDiffAt_const.mul hf) (hp.mul hg),
    iteratedDeriv_const_mul _ hf,iteratedDeriv_fun_mul hp hg]
  norm_num [Finset.sum_range_succ,Nat.descFactorial,Nat.choose]
  ring

end SpatialKAM.RPS.Ray
