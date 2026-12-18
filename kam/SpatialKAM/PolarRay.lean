module

public import SpatialKAM.Horizontal
public import SpatialKAM.Circle
public import SpatialKAM.Remainder
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rationalize the exact difference from the planar potential on a
slow ray. Its factor `s²` costs two orders of differentiation; the
remaining smooth quotient has a computable value on the central circles. -/

@[expose] public noncomputable section
namespace SpatialKAM.RPS.Ray
open KAM.Planetary Set Real SpatialKAM.RPS.Frame
open MeasureTheory (volume)
open scoped Topology ContDiff

def horizontal (z : Phase 3) : Phase 2 := (firstTwo z.2, firstTwo z.1)
def pole (z : Phase 3) : Node := (z.2 2, z.1 2)
def flat (z : Phase 3) : Phase 3 := (extend (firstTwo z.1) 0, extend (firstTwo z.2) 0)

def pos (I : Fast) (z : Phase 3) (i : Fin 2) (s : ℝ) (t : Fast) :=
  (ellipse I (s • z.1) (s • z.2) i (t i)).1

def projections (I : Fast) (z : Phase 3) (s : ℝ) (t : Fast) :=
  project (pole z) (pos I z 0 s t) * project (pole z) (pos I z 1 s t)

def weight (I : Fast) (z : Phase 3) (s : ℝ) (t : Fast) :=
  relativeCoeff (orbitalSpin I (s • z.1) (s • z.2) 0)
    (orbitalSpin I (s • z.1) (s • z.2) 1) (s • pole z) *
    projections I z s t

def base (I : Fast) (z : Phase 3) (s : ℝ) (t : Fast) :=
  planeSq (pos I z 0 s t - pos I z 1 s t)

def tilted (I : Fast) (z : Phase 3) (s : ℝ) (t : Fast) :=
  base I z s t + 2 * s^2 * weight I z s t

def quotient (I : Fast) (z : Phase 3) (s : ℝ) (t : Fast) :=
  let d := √(base I z s t)
  let D := √(tilted I z s t)
  2 * weight I z s t / (D * d * (D + d))

def coeff (I : Fast) (z : Phase 3) (s : ℝ) := SecularForm.avg (quotient I z s)

theorem radicands (I : Fast) (z : Phase 3) (s : ℝ) (t : Fast) :
    radicand I (s • z.1) (s • z.2) t = tilted I z s t ∧
    radicand I (s • (flat z).1) (s • (flat z).2) t = base I z s t := by
  constructor
  · unfold radicand distanceSq correction tilted base weight projections pos
    rw [show ((s • z.2) 2, (s • z.1) 2) = s • pole z from rfl]
    simp only [project, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · simp only [radicand, distanceSq, correction, project, Pi.smul_apply,
      show (flat z).1 2 = 0 from rfl, show (flat z).2 2 = 0 from rfl,
      smul_zero, zero_mul, add_zero, mul_zero]
    rfl

private theorem rationalize {d D L s : ℝ} (hd : 0 < d) (hD : 0 < D)
    (he : D = d + 2 * s^2 * L) :
    -1 / √D = -1 / √d + s^2 * (2 * L / (√D * √d * (√D + √d))) := by
  have hd' := sqrt_pos.mpr hd
  have hD' := sqrt_pos.mpr hD
  field_simp
  nlinarith [sq_sqrt hd.le, sq_sqrt hD.le]

variable {l u I : Fast} {R : ℝ} (W : Window l u R) (hI : I ∈ box l u)
include W hI

theorem positive {z : Phase 3} {s : ℝ} (hz : s • z ∈ discs R) (t : Fast) :
    0 < base I z s t ∧ 0 < tilted I z s t := by
  have hflat : s • flat z ∈ discs R := by
    intro j
    fin_cases j
    · exact hz 0
    · exact hz 1
    · change (s * 0)^2 + (s * 0)^2 < R^2
      simpa using pow_pos W.radius 2
  rw [← (radicands I z s t).1, ← (radicands I z s t).2]
  exact ⟨W.radicand_pos (subset_closure (assemble_mem_tube hI hflat t)),
    W.radicand_pos (subset_closure (assemble_mem_tube hI hz t))⟩

theorem inputs {z : Phase 3} {s : ℝ} (hz : s • z ∈ discs R) (t : Fast) :
    (∀ i, 0 < orbitalSpin I (s • z.1) (s • z.2) i) ∧
    ContDiffAt ℝ 4 (Function.uncurry (projections I z)) (s,t) ∧
    ContDiffAt ℝ 4 (Function.uncurry (weight I z)) (s,t) ∧
    ContDiffAt ℝ 4 (fun x : ℝ × Fast => √(base I z x.1 x.2)) (s,t) ∧
    ContDiffAt ℝ 4 (fun x : ℝ × Fast => √(tilted I z x.1 x.2)) (s,t) := by
  have hx (i : Fin 2) :
      ContDiffAt ℝ 4 (fun x : ℝ × Fast => pos I z i x.1 x.2) (s, t) := by
    let g := fun x : ℝ × Fast =>
      (![x.2 i, (x.1 • z.2) i.castSucc], ![I i, (x.1 • z.1) i.castSucc])
    have hg : ContDiff ℝ 4 g := by
      refine ContDiff.prodMk (contDiff_pi.mpr fun j => ?_) (contDiff_pi.mpr fun j => ?_)
      all_goals fin_cases j <;> simp <;> fun_prop
    have hdom : g (s, t) ∈ poincareDom := by
      have ha := (W.safe (subset_closure (assemble_mem_tube hI hz t))
        (v := 0) (by simpa [sq] using sq_nonneg R)).1
      fin_cases i
      · exact ha.1
      · exact ha.2.1
    exact (((analyticOnNhd_poincare (m := 1) (κ := 1) _ hdom).contDiffAt).comp
      (s,t) hg.contDiffAt).fst
  have hs (i : Fin 2) : 0 < orbitalSpin I (s • z.1) (s • z.2) i := by
    have hi : R^2 < I i := by
      have hi := (hI i trivial).1
      fin_cases i <;> simp at hi ⊢ <;> linarith [W.gap, W.small, W.width 0, W.positive 0]
    have hh : (s • z.1) i.castSucc ^ 2 + (s • z.2) i.castSucc ^ 2 < R^2 := hz i.castSucc
    unfold orbitalSpin action sq
    linarith [sq_nonneg R]
  have hp : ContDiffAt ℝ 4 (Function.uncurry (projections I z)) (s,t) := by
    have hproj (i : Fin 2) :
        ContDiffAt ℝ 4 (fun x : ℝ × Fast => project (pole z) (pos I z i x.1 x.2)) (s,t) :=
      (contDiffAt_const.mul ((contDiffAt_pi.mp (hx i)) 0)).add
        (contDiffAt_const.mul ((contDiffAt_pi.mp (hx i)) 1))
    exact (hproj 0).mul (hproj 1)
  have hc : ContDiffAt ℝ 4 (fun x : ℝ × Fast => weight I z x.1 x.2) (s,t) := by
    refine ContDiffAt.mul ?_ hp
    unfold relativeCoeff
    refine ContDiffAt.div ?_ ?_ (by exact (mul_pos (mul_pos (by norm_num) (hs 0)) (hs 1)).ne')
    all_goals unfold orbitalSpin action sq; fun_prop
  have hb : ContDiffAt ℝ 4 (fun x : ℝ × Fast => base I z x.1 x.2) (s,t) := by
    have hd := contDiffAt_pi.mp ((hx 0).sub (hx 1))
    simp only [base, KAM.Kepler.planeSq_fin2]
    exact ((hd 0).pow 2).add ((hd 1).pow 2)
  have ht : ContDiffAt ℝ 4 (fun x : ℝ × Fast => tilted I z x.1 x.2) (s,t) :=
    hb.add ((contDiffAt_const.mul (contDiffAt_fst.pow 2)).mul hc)
  obtain ⟨hd, hD⟩ := positive W hI hz t
  exact ⟨hs,hp,hc,hb.sqrt hd.ne',ht.sqrt hD.ne'⟩

private theorem smooth {z : Phase 3} {s : ℝ} (hz : s • z ∈ discs R) (t : Fast) :
    ContDiffAt ℝ 4 (Function.uncurry (quotient I z)) (s, t) := by
  obtain ⟨_,_,hc,hd',hD'⟩ := inputs W hI hz t
  obtain ⟨hd,hD⟩ := positive W hI hz t
  exact (contDiffAt_const.mul hc).div ((hD'.mul hd').mul (hD'.add hd'))
    (mul_pos (mul_pos (sqrt_pos.mpr hD) (sqrt_pos.mpr hd))
      (add_pos (sqrt_pos.mpr hD) (sqrt_pos.mpr hd))).ne'

omit hI in
theorem avg_smooth {z : Phase 3} {f : ℝ → Fast → ℝ}
    (hf : ∀ s, s • z ∈ discs R → ∀ t, ContDiffAt ℝ 4 (Function.uncurry f) (s,t)) :
    ContDiffAt ℝ 4 (fun s => SecularForm.avg (f s)) 0 := by
  let U := {s : ℝ | s • z ∈ discs R}
  have ho : IsOpen U := by
    change IsOpen {s : ℝ | ∀ j, (s • z.1) j ^ 2 + (s • z.2) j ^ 2 < R ^ 2}
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const
  have h0 : (0 : ℝ) ∈ U := by
    change (0 : ℝ) • z ∈ discs R
    rw [zero_smul]
    exact mem_of_mem_nhds (discs_nhds W.radius)
  have hc : ContDiffOn ℝ 4 (Function.uncurry f) (U ×ˢ SecularForm.cell 2) :=
    fun x hx => (hf x.1 hx.1 x.2).contDiffWithinAt
  have hi := ContDiffOn.parametric_integral (𝕜 := ℝ) (μ := volume) (f := f)
    (n := 4) ho SecularForm.isCompact_cell (Set.Subset.refl _) hc
    SecularForm.isCompact_cell.measure_lt_top.ne
  exact contDiffAt_const.mul (hi.contDiffAt (ho.mem_nhds h0))

theorem coeff_smooth (z : Phase 3) : ContDiffAt ℝ 4 (coeff I z) 0 :=
  avg_smooth W (z := z) (f := quotient I z) fun _ => smooth W hI

theorem split (z : Phase 3) :
    (fun s : ℝ => potentialMean I (s • z.1) (s • z.2)) =ᶠ[𝓝 0]
      fun s => p11cSecular (p11cHatFix unitPlanets) I (s • horizontal z) + s^2 * coeff I z s := by
  have ev : ∀ᶠ s : ℝ in 𝓝 0, s • z ∈ discs R :=
    (continuousAt_id.smul continuousAt_const).preimage_mem_nhds
      (by simpa using discs_nhds W.radius)
  filter_upwards [ev] with s hs
  let g := potential I (s • (flat z).1) (s • (flat z).2)
  have he : potential I (s • z.1) (s • z.2) = fun t => g t + s^2 * quotient I z s t := by
    funext t
    obtain ⟨hd, hD⟩ := positive W hI hs t
    unfold g potential
    rw [(radicands I z s t).1, (radicands I z s t).2]
    exact rationalize hd hD rfl
  have hq : Continuous (quotient I z s) := continuous_iff_continuousAt.mpr fun t =>
    (smooth W hI hs t).continuousAt.comp (f := fun t => (s,t))
      (continuousAt_const.prodMk continuousAt_id)
  have hfull := (W.average (fun t => subset_closure (assemble_mem_tube hI hs t))).1
  have hg : Continuous g := (hfull.sub (continuous_const.mul hq)).congr fun t => by
    change potential I (s • z.1) (s • z.2) t - s^2 * quotient I z s t = g t
    rw [he, add_sub_cancel_right]
  have hx (v : Fast) : s • extend v 0 = extend (s • v) 0 := by
    funext i
    fin_cases i <;> simp [extend]
  unfold potentialMean
  rw [he, SecularForm.avg_add (g := fun t => s^2 * quotient I z s t)
    (hg.continuousOn.integrableOn_compact SecularForm.isCompact_cell)
    (continuous_const.mul hq), SecularForm.avg_const_mul, ← mean_horizontal]
  simp only [g, flat, hx, potentialMean, coeff, horizontal, Prod.smul_fst, Prod.smul_snd]

theorem coeff_zero (z : Phase 3) : coeff I z 0 = frequencies I 2 * action (pole z) := by
  have hc : I ∈ Icc l u := ⟨fun i => (hI i trivial).1.le, fun i => (hI i trivial).2.le⟩
  have hi (i : Fin 2) := (W.positive i).trans_le (hc.1 i)
  have ha : unitPlanets.axes I ∈ p11cAxes := W.frame_domain hc
  have hab : 0 < I 0 ^ 2 ∧ I 0 ^ 2 < I 1 ^ 2 := by
    simpa [p11cAxes, PlanarData.axes, PlanarData.kappa, unitPlanets] using ha
  have hx (i : Fin 2) (t : Fast) : pos I z i 0 t = I i ^ 2 • SecularForm.cvec (t i) := by
    simp only [pos, ellipse, zero_smul, Pi.zero_apply, SecularForm.poincare_circle_fst
      one_pos one_pos (hi i), one_pow, one_mul, div_one]
    rfl
  have he : quotient I z 0 = fun t =>
      (relativeCoeff (I 0) (I 1) 0 * (I 0 ^ 2 * I 1 ^ 2)) *
        circleKernel (I 0^2) (I 1^2) (pole z) (t 0) (t 1) := by
    funext t
    have hd : √(base I z 0 t) = √(SecularForm.sep2 (I 0^2) (I 1^2) (t 0 - t 1)) := by
      unfold base
      rw [hx, hx]
      exact SecularForm.planeLength_circ _ _ _ _
    have hp := Real.sqrt_pos.mpr (SecularForm.sep2_pos hab.1 hab.2 (t 0 - t 1))
    have hspin (i : Fin 2) : orbitalSpin I 0 0 i = I i := by
      simp [orbitalSpin, action, sq]
    simp only [quotient, tilted, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul,
      add_zero, hd, weight, projections, hspin, hx, zero_smul, circleKernel, project,
      Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  unfold coeff
  rw [he, SecularForm.avg_const_mul, circle_average hab.1 hab.2, ← vertical_trace hi ha]
  ring

end SpatialKAM.RPS.Ray
