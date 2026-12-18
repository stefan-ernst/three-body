module

public import SpatialKAM.Secular
public import SpatialKAM.Recoil
public import SpatialKAM.Volume
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! TB-71. Suspension of the same reduced family over the passive pair.
All hypotheses about the change of coordinates are pointwise, before KAM. -/

@[expose] public noncomputable section
namespace SpatialKAM
open KAM.Planetary MeasureTheory Set

abbrev Passive := ℝ × ℝ
abbrev Full := Active × Passive

def deficit (z : Active) (b : Passive) : ℝ :=
  (∑ j : Fin 3, oscillatorAction (slow (a := 2) z.2) (slow (a := 2) z.1) j) +
    (b.1 ^ 2 + b.2 ^ 2) / 2

/-- One fixed inverse partial reduction. The differential identity is a
vector-field test everywhere in the chart. The axial identity is CP
(4.12), (5.3) in scaled canonical units. -/
structure Chart (d : Secular) where
  U : Set Passive
  opened : IsOpen U
  inhabited : U.Nonempty
  small : ∀ b ∈ U, (3 * d.R ^ 2 + b.1 ^ 2 + b.2 ^ 2) / 2 < d.l 0 + d.l 1
  φ : Full → Canonical
  analytic : AnalyticOnNhd ℝ φ (tube (box d.l d.u) d.R ×ˢ U)
  rank : ∀ x ∈ tube (box d.l d.u) d.R ×ˢ U, Function.Injective (fderiv ℝ φ x)
  period : ∀ z ∈ tube (box d.l d.u) d.R, ∀ b ∈ U, ∀ k, φ (z + shift k, b) = φ (z, b)
  fibers : ∀ x ∈ tube (box d.l d.u) d.R ×ˢ U, ∀ y ∈ tube (box d.l d.u) d.R ×ˢ U,
    φ x = φ y → x.2 = y.2 ∧ ∃ k, y.1 = x.1 + shift k
  apart : ∀ x ∈ tube (box d.l d.u) d.R ×ˢ U, ∀ i j : ThreeBody.Body, i ≠ j →
    0 < ThreeBody.separation (sunFrame (φ x 0) i) (sunFrame (φ x 0) j)
  spin : ∀ x ∈ tube (box d.l d.u) d.R ×ˢ U, scaledAxial (φ x) =
    fast (b := 3) x.1.2 0 + fast (b := 3) x.1.2 1 - deficit x.1 x.2
  push : ∀ μ ∈ Ioo (0 : ℝ) 1, ∀ x ∈ tube (box d.l d.u) d.R ×ˢ U,
    fderiv ℝ φ x (KAM.hamiltonianVectorField (d.H μ) x.1, 0) = canonicalField μ (φ x)

/-- Period-one analytic embedding (injective modulo periods and immersive)
with the R16d integer exponent, in the twelve relative coordinates. -/
structure Physical (μ : ℝ) (w : Angle) (K : Angle → Relative) : Prop where
  analytic : AnalyticOnNhd ℝ K univ
  period : ∀ θ (k : Fin 5 → ℤ), K (θ + fun i => (k i : ℝ)) = K θ
  fibers : ∀ θ θ', K θ = K θ' → ∃ k : Fin 5 → ℤ, θ' = θ + fun i => (k i : ℝ)
  rank : ∀ θ, Function.Injective (fderiv ℝ K θ)
  frequency : ∃ γ : ℝ, ∃ τ : ℕ, 0 < γ ∧ 4 ≤ τ ∧ KAM.IsDiophantine γ τ w
  spin : ∀ θ, 0 < axial μ (K θ)
  motion : ∀ θ, ThreeBody.Solves (masses μ) univ
    (fun t => centered μ (K (θ + t • w) 0)) (fun t => centered μ (K (θ + t • w) 1))

private theorem integer_exponent {w : Angle} {γ τ : ℝ} (hγ : 0 < γ) (hτ : 5 < τ)
    (hw : KAM.IsDiophantine γ τ w) :
    ∃ g : ℝ, ∃ n : ℕ, 0 < g ∧ 4 ≤ n ∧ KAM.IsDiophantine g n w := by
  obtain ⟨n, hn⟩ := exists_nat_gt τ
  refine ⟨γ, n, hγ, ?_, fun k hk => ?_⟩
  · exact_mod_cast (show (4 : ℝ) ≤ n by linarith)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have h1 : (1 : ℝ) ≤ ∑ j, |(k j : ℝ)| := by
    have hi' : 1 ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs (show k i ≠ 0 from hi)
    exact hi'.trans (Finset.single_le_sum (f := fun j => |(k j : ℝ)|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  exact (div_le_div_of_nonneg_left hγ.le
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le h1) τ)
    (Real.rpow_le_rpow_of_exponent_le h1 hn.le)).trans (hw k hk)

namespace Chart
variable {d : Secular} {μ : ℝ} (A : Chart d)

def readout (μ : ℝ) := recoil μ ∘ A.φ

theorem analytic_readout (μ : ℝ) :
    AnalyticOnNhd ℝ (A.readout μ) (tube (box d.l d.u) d.R ×ˢ A.U) :=
  fun x hx => ((recoil μ).analyticAt _).comp (A.analytic x hx)

theorem derivative {x : Full} (hx : x ∈ tube (box d.l d.u) d.R ×ˢ A.U) :
    fderiv ℝ (A.readout μ) x = (recoil μ).comp (fderiv ℝ A.φ x) :=
  ((recoil μ).hasFDerivAt.comp x (A.analytic x hx).differentiableAt.hasFDerivAt).fderiv

theorem rank_readout (hμ : 0 < μ) {x : Full} (hx : x ∈ tube (box d.l d.u) d.R ×ˢ A.U) :
    Function.Injective (fderiv ℝ (A.readout μ) x) := by
  rw [A.derivative hx]
  exact (recoil_injective hμ).comp (A.rank _ hx)

theorem spin_pos (hμ : 0 < μ) {x : Full} (hx : x ∈ tube (box d.l d.u) d.R ×ˢ A.U) :
    0 < axial μ (A.readout μ x) := by
  rw [readout, Function.comp_apply, recoil_axial hμ, A.spin x hx]
  apply mul_pos hμ
  simp only [deficit, Fin.sum_univ_three, oscillatorAction]
  linarith [(hx.1.1 0 trivial).1, (hx.1.1 1 trivial).1, hx.1.2 0, hx.1.2 1, hx.1.2 2,
    A.small _ hx.2]

theorem lift (hμ : μ ∈ Ioo (0 : ℝ) 1) {w : Angle} {K : Angle → Active} {D : Set Active}
    (hD : D ⊆ tube (box d.l d.u) d.R) (hK : IsCylinderTorus (a := 2) (b := 3) (d.H μ) D w K)
    (hw : ∃ γ τ : ℝ, 0 < γ ∧ ((2 + 3 : ℕ) : ℝ) < τ ∧ KAM.IsDiophantine γ τ w)
    {b : Passive} (hb : b ∈ A.U) : Physical μ w (fun θ => A.readout μ (K θ, b)) := by
  obtain ⟨ha, hd, hp, hi, hr, _, hf⟩ := hK
  have mem : ∀ θ, (K θ, b) ∈ tube (box d.l d.u) d.R ×ˢ A.U :=
    fun θ => ⟨hD (hd θ).1, hb⟩
  constructor
  · exact fun θ _ => (A.analytic_readout μ _ (mem θ)).comp₂ (ha θ trivial) analyticAt_const
  · intro θ k
    rw [hp]
    exact congrArg (recoil μ) (A.period _ (mem θ).1 b hb _)
  · intro θ θ' he
    obtain ⟨k, hk⟩ := (A.fibers _ (mem θ) _ (mem θ') (recoil_injective hμ.1 he)).2
    exact hi θ θ' k hk
  · intro θ
    have hk := (ha θ trivial).differentiableAt.hasFDerivAt.prodMk (hasFDerivAt_const b θ)
    have he := ((A.analytic_readout μ _ (mem θ)).differentiableAt.hasFDerivAt.comp θ hk).fderiv
    rw [show (fun u => A.readout μ (K u, b)) = A.readout μ ∘ (fun u => (K u, b)) from rfl, he]
    exact (A.rank_readout hμ.1 (mem θ)).comp fun _ _ heq => hr θ (congrArg Prod.fst heq)
  · obtain ⟨γ, τ, hγ, hτ, hw⟩ := hw
    exact integer_exponent hγ (by norm_num at hτ; exact hτ) hw
  · exact fun θ => A.spin_pos hμ.1 (mem θ)
  · intro θ
    apply reconstruct hμ.1
    · intro t i j hij
      rw [readout, Function.comp_apply, recoil_separation]
      exact A.apart _ (mem (θ + t • w)) i j hij
    intro t
    have ht := (hf θ t).prodMk (hasDerivAt_const t b)
    apply ((A.analytic_readout μ _ (mem (θ + t • w))).differentiableAt.hasFDerivAt.comp_hasDerivAt
      t ht).congr_deriv
    rw [A.derivative (mem _), ContinuousLinearMap.comp_apply, A.push μ hμ _ (mem _), recoil_field]
    rfl

private theorem unique_cell {V : Set Fast} {r : ℝ} {x y : Active}
    (hx : x ∈ cell V r) (hy : y ∈ cell V r) {k : Fin 2 → ℤ} (he : y = x + shift k) :
    x = y := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have hk : k = 0 := by
    funext i
    have hyi := hy.2 i
    rw [he] at hyi
    simp only [shift, fastShift, fast, Prod.fst_add, Pi.add_apply, Fin.append_left] at hyi
    have hxi := hx.2 i
    simp only [fast] at hxi
    have h : |(k i : ℝ)| < 1 := by
      rw [abs_lt]
      constructor
      · apply lt_of_mul_lt_mul_left _ hπ.le
        linarith [hxi.2, hyi.1]
      · apply lt_of_mul_lt_mul_left _ hπ.le
        linarith [hxi.1, hyi.2]
    by_contra hn
    exact h.not_ge (by exact_mod_cast Int.one_le_abs (show k i ≠ 0 from hn))
  have hz : shift 0 = 0 := by
    refine Prod.ext (funext fun j => ?_) rfl
    induction j using Fin.addCases <;> simp [shift, fastShift]
  rw [he, hk, hz, add_zero]

private theorem representative (z : Active) :
    ∃ k : Fin 2 → ℤ, ∀ i : Fin 2, fast (z + shift k).1 i ∈ Ico 0 (2 * Real.pi) := by
  have hp : 0 < 2 * Real.pi := by positivity
  refine ⟨fun i => -⌊fast (b := 3) z.1 i / (2 * Real.pi)⌋, fun i => ?_⟩
  have h₁ := Int.floor_le (fast (b := 3) z.1 i / (2 * Real.pi))
  have h₂ := Int.lt_floor_add_one (fast (b := 3) z.1 i / (2 * Real.pi))
  rw [le_div_iff₀ hp] at h₁
  rw [div_lt_iff₀ hp] at h₂
  simp only [shift, fastShift, fast, Prod.fst_add, Pi.add_apply, Fin.append_left, Int.cast_neg]
    at h₁ h₂ ⊢
  constructor <;> linarith

/-- Whole tori in a Borel positive-volume set. Only the measure calculation
uses a half-open cell. Its boundary is not an exit for the lifted dynamics. -/
theorem suspend (hμ : μ ∈ Ioo (0 : ℝ) 1) {r C : ℝ} (hr : 0 < r) (hrR : r < d.R)
    {S : Set Active} (hs : IsCylinderKolmogorovSet (d.H μ) (box d.l d.u) r μ C S)
    (hp : 0 < volume (S ∩ cell (box d.l d.u) r)) :
    MeasurableSet (A.readout μ '' (S ×ˢ A.U)) ∧ 0 < volume (A.readout μ '' (S ×ˢ A.U)) ∧
      ∀ x ∈ A.readout μ '' (S ×ˢ A.U), ∃ w K, Physical μ w K ∧ x ∈ range K ∧
        range K ⊆ A.readout μ '' (S ×ˢ A.U) := by
  let V := box d.l d.u
  let T := (S ∩ cell V r) ×ˢ A.U
  have hD : tube V r ⊆ tube V d.R := fun _ h =>
    ⟨h.1, fun i => (h.2 i).trans_le (pow_le_pow_left₀ hr.le hrR.le 2)⟩
  have hT : T ⊆ tube V d.R ×ˢ A.U := fun _ h => ⟨hD h.1.2.1, h.2⟩
  have hm : MeasurableSet T := by
    have he : S ∩ cell V r = S ∩ ⋂ i : Fin 2,
        (fun z : Active => fast z.1 i) ⁻¹' Ico 0 (2 * Real.pi) := by
      ext z
      simp only [mem_inter_iff, mem_iInter, mem_preimage]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hs.2.1 h.1, h.2⟩⟩
    unfold T
    rw [he]
    exact (hs.1.inter (MeasurableSet.iInter fun i =>
      measurableSet_Ico.preimage ((measurable_pi_apply (Fin.castAdd 3 i)).comp measurable_fst))).prod
        A.opened.measurableSet
  have hv : 0 < volume T := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_pos hp.ne' (A.opened.measure_pos volume A.inhabited).ne'
  have hi : InjOn (A.readout μ) T := by
    intro x hx y hy he
    obtain ⟨hb, k, hk⟩ := A.fibers _ (hT hx) _ (hT hy) (recoil_injective hμ.1 he)
    exact Prod.ext (unique_cell hx.1.2 hy.1.2 hk) hb
  have he : A.readout μ '' (S ×ˢ A.U) = A.readout μ '' T := by
    refine Subset.antisymm ?_ (image_mono fun _ h => ⟨h.1.1, h.2⟩)
    rintro _ ⟨⟨z, b⟩, ⟨hz, hb⟩, rfl⟩
    obtain ⟨k, hk⟩ := representative z
    obtain ⟨_, K, θ, hθ, hKS, hK, -⟩ := hs.2.2 z hz
    have hh := hK.2.2.1 θ (Fin.append k (0 : Fin 3 → ℤ))
    simp only [Fin.append_left, hθ] at hh
    have hz' : z + shift k ∈ S := hKS ⟨_, hh⟩
    exact ⟨(z + shift k, b), ⟨⟨hz', hs.2.1 hz', hk⟩, hb⟩,
      congrArg (recoil μ) (A.period z (hD (hs.2.1 hz)) b hb k)⟩
  have ha := A.analytic_readout μ
  refine ⟨he.symm ▸ hm.image_of_continuousOn_injOn (ha.continuousOn.mono hT) hi, ?_, ?_⟩
  · rw [he]
    have : (volume : Measure Active).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    have : (volume : Measure Passive).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    have : (volume : Measure Full).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    have : (volume : Measure Pair).IsAddHaarMeasure :=
      Measure.pi.isAddHaarMeasure (fun _ : Fin 2 => (volume : Measure (ThreeBody.Vec 3)))
    have : (volume : Measure Relative).IsAddHaarMeasure :=
      Measure.pi.isAddHaarMeasure (fun _ : Fin 2 => (volume : Measure Pair))
    refine chart_volume ?_ hm hv (fun x hx => (ha x (hT hx)).differentiableAt)
      (fun x hx => A.rank_readout hμ.1 (hT hx)) hi
    simp [Full, Active, Phase, Passive, Relative, Pair, ThreeBody.Vec, Module.finrank_prod,
      Module.finrank_pi_fintype]
  · rintro _ ⟨⟨z, b⟩, ⟨hz, hb⟩, rfl⟩
    obtain ⟨w, K, θ, hθ, hKS, hK, hw, -⟩ := hs.2.2 z hz
    refine ⟨w, _, A.lift hμ hD hK hw hb, ⟨θ, by simp only [hθ]⟩, ?_⟩
    rintro _ ⟨θ', rfl⟩
    exact ⟨(K θ', b), ⟨hKS (mem_range_self _), hb⟩, rfl⟩

end Chart

/-- Choose a rational scale *after* KAM fixes the allowed interval.
Only the inverse spatial chart and pre-KAM secular calculation are inputs. -/
theorem spatial_five_tori (d : Secular) (A : Chart d) {cap : ℝ} (hc : 0 < cap) :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) < cap ∧ ∃ S : Set Relative, MeasurableSet S ∧
      0 < volume S ∧ ∀ x ∈ S, ∃ w K, Physical q w K ∧ x ∈ range K ∧ range K ⊆ S := by
  obtain ⟨r, C, δ, hr, hrR, _, hδ, hδ1, hk⟩ := d.cylinders
  obtain ⟨q, hq, hu⟩ := exists_rat_btwn (lt_min hc hδ)
  obtain ⟨hcap, hsmall⟩ := lt_min_iff.mp hu
  obtain ⟨S, hs, hp⟩ := hk q ⟨hq, hsmall⟩
  exact ⟨q, by exact_mod_cast hq, hcap, _, A.suspend ⟨hq, hsmall.trans_le hδ1⟩ hr hrR hs hp⟩

end SpatialKAM
