module

public import SpatialKAM.AnalyticMean
public import SpatialKAM.VerticalLimit
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! A fixed projector, with signed pole length. Its second jet is an
ordinary quadratic form even at the zero pole. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS.Axial
open KAM.Planetary Real Set Filter
open scoped ContDiff Topology

abbrev W := Fast × Fast × ℝ
abbrev X := Fast × W

def pos (I : Fast) (w : W) (i : Fin 2) (φ : Fast) :=
  (poincare 1 1 (![φ i, w.2.1 i], ![I i, w.1 i])).1

def spin (I : Fast) (w : W) (i : Fin 2) := I i - action (w.2.1 i, w.1 i)

def weight (I : Fast) (w : W) (φ : Fast) :=
  relativeCoeff (spin I w 0) (spin I w 1) (w.2.2, 0) *
    (pos I w 0 φ 0 * pos I w 1 φ 0)

def kernel (I : Fast) (w : W) (φ : Fast) :=
  let b := planeSq (pos I w 0 φ - pos I w 1 φ)
  let U := weight I w φ
  let d := √b
  let D := √(b + 2 * w.2.2^2 * U)
  2 * U / (D * d * (D + d))

def mean (x : X) := SecularForm.avg (kernel x.1 x.2)

def separated (I : Fast) := 0 < I 0 ∧ I 0 < I 1

variable {I : Fast}

theorem positive (h : separated I) (i : Fin 2) : 0 < I i := by
  fin_cases i
  · exact h.1
  · exact h.1.trans h.2

theorem analytic (h : separated I) : AnalyticAt ℝ mean (I,0) := by
  refine analytic_mean (f := fun x : X × Fast => kernel x.1.1 x.1.2 x.2) fun φ _ => ?_
  let x₀ : X × Fast := ((I,0),φ)
  have hp (i : Fin 2) : ContDiffAt ℝ ω
      (fun x : X × Fast => pos x.1.1 x.1.2 i x.2) x₀ := by
    let g := fun x : X × Fast =>
      (![x.2 i, x.1.2.2.1 i], ![x.1.1 i, x.1.2.1 i])
    have hg : ContDiff ℝ ω g := by
      refine ContDiff.prodMk (contDiff_pi.mpr fun j => ?_) (contDiff_pi.mpr fun j => ?_)
      all_goals fin_cases j <;> simp <;> fun_prop
    have hdom : g x₀ ∈ poincareDom := by
      simp [poincareDom, g, x₀, poincareGamma, positive h i]
    exact ((analyticOnNhd_poincare (m := 1) (κ := 1) _ hdom).contDiffAt.comp
      x₀ hg.contDiffAt).fst
  have hw : ContDiffAt ℝ ω (fun x : X × Fast => weight x.1.1 x.1.2 x.2) x₀ := by
    refine ContDiffAt.mul ?_ (((contDiffAt_pi.mp (hp 0)) 0).mul ((contDiffAt_pi.mp (hp 1)) 0))
    unfold relativeCoeff
    refine ContDiffAt.div ?_ ?_ ?_
    · unfold spin action sq; fun_prop
    · unfold spin action sq; fun_prop
    · simp [x₀, spin, action, sq, (positive h 0).ne', (positive h 1).ne']
  let b := fun x : X × Fast => planeSq (pos x.1.1 x.1.2 0 x.2 - pos x.1.1 x.1.2 1 x.2)
  have hb : ContDiffAt ℝ ω b x₀ := by
    have hd := contDiffAt_pi.mp ((hp 0).sub (hp 1))
    simp only [b, KAM.Kepler.planeSq_fin2]
    exact ((hd 0).pow 2).add ((hd 1).pow 2)
  have hd : 0 < √(b x₀) := by
    have he (i : Fin 2) : pos I 0 i φ = I i ^ 2 • SecularForm.cvec (φ i) := by
      simp only [pos, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
        SecularForm.poincare_circle_fst one_pos one_pos (positive h i), one_pow, one_mul, div_one]
      rfl
    change 0 < planeLength (pos I 0 0 φ - pos I 0 1 φ)
    rw [he, he, SecularForm.planeLength_circ]
    exact sqrt_pos.mpr (SecularForm.sep2_pos (sq_pos_of_pos h.1)
      (pow_lt_pow_left₀ h.2 h.1.le (by decide)) _)
  let B := fun x : X × Fast => b x + 2 * x.1.2.2.2^2 * weight x.1.1 x.1.2 x.2
  have hB : ContDiffAt ℝ ω B x₀ :=
    hb.add ((contDiffAt_const.mul (by fun_prop)).mul hw)
  have hD : 0 < √(B x₀) := by simpa [B, x₀] using hd
  have h₁ := hb.sqrt (sqrt_pos.mp hd).ne'
  have h₂ := hB.sqrt (sqrt_pos.mp hD).ne'
  exact ((contDiffAt_const.mul hw).div ((h₂.mul h₁).mul (h₂.add h₁))
    (mul_pos (mul_pos hD hd) (add_pos hD hd)).ne').analyticAt

def H (I : Fast) := fderiv ℝ (fderiv ℝ mean) (I,0)

def jet (I : Fast) (w : W) := H I (0,w) (0,w) / 2

theorem jet_analytic (h : separated I) {v : Fast → W} (hv : AnalyticAt ℝ v I) :
    AnalyticAt ℝ (fun J => jet J (v J)) I := by
  have hH : AnalyticAt ℝ H I :=
    (analytic h).fderiv.fderiv.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hw : AnalyticAt ℝ (fun J => ((0 : Fast), v J)) I := analyticAt_const.prod hv
  have h' := hH.contDiffAt (n := ω)
  have hw' := hw.contDiffAt (n := ω)
  exact (((h'.clm_apply hw').clm_apply hw').div contDiffAt_const (by norm_num)).analyticAt

theorem second_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E × F → ℝ} {a : E}
    (h : AnalyticAt ℝ f (a,0)) (w : F) :
    iteratedDeriv 2 (fun s : ℝ => f (a, s • w)) 0 / 2 =
      fderiv ℝ (fderiv ℝ f) (a,0) (0,w) (0,w) / 2 := by
  let g := fun s : ℝ => (a, s • w)
  have hg (s : ℝ) : HasDerivAt g (0,w) s :=
    (hasDerivAt_const s a).prodMk ((hasDerivAt_id' s).smul_const w |>.congr_deriv (one_smul _ _))
  have h₀ : g 0 = (a,0) := by simp [g]
  have he : deriv (f ∘ g) =ᶠ[𝓝 0] fun s => fderiv ℝ f (g s) (0,w) := by
    have ha : AnalyticAt ℝ f (g 0) := h₀.symm ▸ h
    filter_upwards [(hg 0).continuousAt.eventually ha.eventually_analyticAt] with s hs
    exact (hs.differentiableAt.hasFDerivAt.comp_hasDerivAt s (hg s)).deriv
  have hh := h.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hg 0) h₀.symm
  have hh' := hh.clm_apply (hasDerivAt_const 0 ((0 : E), w))
  change iteratedDeriv 2 (f ∘ g) 0 / 2 = _
  rw [iteratedDeriv_succ, iteratedDeriv_one, he.deriv_eq]
  simpa [Function.comp_def] using congrArg (fun a : ℝ => a / 2) hh'.deriv

theorem line (h : separated I) (w : W) :
    iteratedDeriv 2 (fun s : ℝ => mean (I, s • w)) 0 / 2 = jet I w :=
  second_line (analytic h) w

end SpatialKAM.RPS.Axial
