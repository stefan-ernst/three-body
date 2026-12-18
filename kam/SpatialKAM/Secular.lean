module

public import LeanPool.FixedSunPlanetaryKAM.Frozen.Planetary.Theorems.ProperlyDegenerateKAM
public import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarAssembly.Boxes
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! CP (7.30) in a fixed Kepler chart. The only parameters of the family
are in the scalar multiplier of the perturbation. -/

@[expose] public noncomputable section
open MeasureTheory Set KAM.Planetary
namespace SpatialKAM

abbrev Fast := Fin 2 → ℝ
abbrev Slow := Fin 3 → ℝ
abbrev Active := Phase (2 + 3)
abbrev Angle := Fin (2 + 3) → ℝ
abbrev shift := fastShift (a := 2) (b := 3)
abbrev tube := cylinder (a := 2) (b := 3)
abbrev cell := cylinderCell (a := 2) (b := 3)

def box (l u : Fast) := Set.pi univ fun i => Ioo (l i) (u i)

def jet (c : ℝ) (ω : Slow) (β : Matrix (Fin 3) (Fin 3) ℝ) (p q : Slow) :=
  c + (∑ j, ω j * oscillatorAction p q j) +
    (1 / 2 : ℝ) * ∑ i, ∑ j, β i j * oscillatorAction p q i * oscillatorAction p q j

/-- Data before KAM. Nonvanishing is on a compact subbox. The
sixth-order estimate is pointwise in the fast actions. -/
structure Secular where
  l : Fast
  u : Fast
  R : ℝ
  hl : ∀ i, 0 < l i
  hlu : ∀ i, l i < u i
  hR : 0 < R
  P : Active → ℝ
  c : Fast → ℝ
  ω : Fast → Slow
  β : Fast → Matrix (Fin 3) (Fin 3) ℝ
  analytic : AnalyticOnNhd ℝ P (closure (tube (box l u) R))
  periodic : ∀ z ∈ tube (box l u) R, ∀ k, P (z + shift k) = P z
  symm : ∀ I ∈ box l u, (β I).IsSymm
  regular : ContinuousOn (fun I => (β I).det) (Icc l u)
  torsion : ∀ I ∈ Icc l u, (β I).det ≠ 0
  sixth : ∀ I ∈ box l u, ∃ C : ℝ, 0 < C ∧ ∀ p q : Slow,
    (∀ j, p j ^ 2 + q j ^ 2 < R ^ 2) →
    |secularAverage (fun _ => P) 0 I p q - jet (c I) (ω I) (β I) p q| ≤ C * ‖(p, q)‖ ^ 6

namespace Secular
variable (d : Secular)

def H := degenerateHamiltonian (a := 2) (b := 3)
  (PlanarAssembly.keplerH 1 (fun _ => 1)) (fun _ => d.P)

theorem averaged : HasSecularBirkhoffForm (fun _ => d.P) (box d.l d.u) d.R 1
    (fun _ => d.c) (fun _ => d.ω) (fun _ => d.β) := by
  intro μ _ I hI
  constructor
  · intro p q hpq
    have ha : Continuous fun φ : Fast => assemble I φ p q := by
      refine Continuous.prodMk (continuous_pi fun j => ?_) continuous_const
      induction j using Fin.addCases with
      | left i => simpa [Fin.append_left] using (continuous_apply i (A := fun _ => ℝ))
      | right j => simp [Fin.append_right, continuous_const]
    apply ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
    intro φ _
    have hm : assemble I φ p q ∈ tube (box d.l d.u) d.R := by
      have he : fast (b := 3) (Fin.append I p) = I := funext (Fin.append_left I p)
      simp [tube, cylinder, assemble, slow, he, Fin.append_right, hpq, hI]
    exact ((d.analytic _ (subset_closure hm)).continuousAt.comp
      (f := fun t => assemble I t p q) ha.continuousAt).continuousWithinAt
  · intro ε hε
    obtain ⟨C, hC, h⟩ := d.sixth I hI
    let δ := min d.R (Real.sqrt (ε / C))
    have hδ : 0 < δ := lt_min d.hR (Real.sqrt_pos.2 (div_pos hε hC))
    have hR : δ ≤ d.R := min_le_left _ _
    refine ⟨δ, hδ, hR, fun p q hpq => ?_⟩
    have hn : ‖(p, q)‖ ≤ δ := by
      rw [Prod.norm_def, max_le_iff]
      constructor <;> apply (pi_norm_le_iff_of_nonneg hδ.le).2 <;> intro j <;>
        rw [Real.norm_eq_abs, abs_le] <;> constructor <;>
        nlinarith [hpq j, sq_nonneg (p j), sq_nonneg (q j)]
    have he : C * ‖(p, q)‖ ^ 2 ≤ ε := by
      rw [mul_comm, ← le_div_iff₀ hC]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hn.trans (min_le_right _ _)) 2).trans_eq
        (Real.sq_sqrt (div_pos hε hC).le)
    refine (h p q fun j => (hpq j).trans_le (pow_le_pow_left₀ hδ.le hR 2)).trans ?_
    calc
      _ = C * ‖(p, q)‖ ^ 2 * ‖(p, q)‖ ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)

/-- A common radius and a whole interval of mass scales. The positive
measure is in one fundamental cell; the tori live on the full cover. -/
theorem cylinders :
    ∃ r C δ : ℝ, 0 < r ∧ r < d.R ∧ 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ μ ∈ Ioo 0 δ, ∃ S : Set Active,
        IsCylinderKolmogorovSet (d.H μ) (box d.l d.u) r μ C S ∧
        0 < volume (S ∩ cell (box d.l d.u) r) := by
  let V := box d.l d.u
  let W := box (fun i => d.l i / 2) (fun i => d.u i + 1)
  have ho : IsOpen V := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hc : IsConnected V := by
    refine ⟨⟨fun i => (d.l i + d.u i) / 2, fun i _ => ?_⟩,
      (convex_pi fun i _ => convex_Ioo (d.l i) (d.u i)).isPreconnected⟩
    constructor <;> linarith [d.hlu i]
  have hs : V ⊆ Icc d.l d.u := fun _ h =>
    ⟨fun i => (h i trivial).1.le, fun i => (h i trivial).2.le⟩
  have hw : IsOpen W := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hvw : closure V ⊆ W := by
    intro I hI i _
    have hh := closure_minimal hs isClosed_Icc hI
    constructor <;> linarith [hh.1 i, hh.2 i, d.hl i]
  obtain ⟨J, hJ, hmin⟩ := (isCompact_Icc (a := d.l) (b := d.u)).exists_isMinOn
    (hc.nonempty.mono hs) d.regular.abs
  have hf := PlanarAssembly.fast_diffeo 1 (fun _ => 1)
    (fun i => d.l i / 2) (fun i => d.u i + 1) one_pos (fun _ => one_pos)
    (fun i => half_pos (d.hl i)) (fun i => by linarith [d.hl i, d.hlu i])
  have hd : ∀ i, 0 < (d.u i - d.l i) / 2 := fun i => by linarith [d.hlu i]
  obtain ⟨s, C, c, h0, hsR, hs1, hC, _, hk⟩ := properlyDegenerateKAM
    (a := 2) (b := 3) (by decide) (by decide) V ho hc
    ((Metric.isBounded_Icc d.l d.u).subset hs) W hw hvw
    ⟨4 * ((d.u 0 - d.l 0) + (d.u 1 - d.l 1)),
      min ((d.u 0 - d.l 0) / 2) ((d.u 1 - d.l 1) / 2),
      by linarith [hd 0, hd 1], lt_min (hd 0) (hd 1),
      fun t ht htd => PlanarAssembly.collar _ _ d.hlu t ht (Fin.forall_fin_two.2
        ⟨htd.trans_le (min_le_left _ _), htd.trans_le (min_le_right _ _)⟩)⟩
    d.R 1 |(d.β J).det| d.hR one_pos (abs_pos.mpr (d.torsion J hJ))
    _ (fun _ => d.P) (fun _ => d.c) (fun _ => d.ω) (fun _ => d.β)
    (fun _ hz => (d.analytic _ hz.2).comp analyticAt_snd)
    (fun _ _ => d.periodic) hf d.averaged (fun _ _ _ h => hmin (hs h)) (fun _ _ => d.symm)
  let r := s / 2
  have hr : 0 < r := half_pos h0
  have hrs : r < s := half_lt_self h0
  have hlog := Real.log_pos ((one_lt_div hr).2 (hrs.trans hs1))
  refine ⟨r, C, min 1 (r ^ 6 / Real.log (1 / r) ^ c), hr, hrs.trans hsR, hC,
    lt_min one_pos (by positivity), min_le_left _ _, fun μ hμ => ?_⟩
  obtain ⟨S, hS, hp, -⟩ := hk r μ hr hrs hμ.1 (lt_min_iff.mp hμ.2).1 (lt_min_iff.mp hμ.2).2
  exact ⟨S, hS, hp⟩

end Secular
end SpatialKAM
